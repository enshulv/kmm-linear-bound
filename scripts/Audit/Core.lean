import Lean

/-!
# 形式化审计

两层检查，任何一层报问题，命令就以错误结束：

1. **公理依赖**：指定模块前缀下的每个常量，用 `Lean.collectAxioms` 列出它传递依赖的公理。
   只允许 Lean 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）和 `allowedLiteratureAxioms`
   里登记的文献定理。`sorry` 会以 `sorryAx` 出现；`native_decide` 在 Lean v4.36.0 会生成一条
   `…_native.native_decide.ax_…` 辅助公理（旧版是 `Lean.ofReduceBool`），两种都不在允许清单里。
   模块里自己声明的 `axiom` 不在登记表里，也算问题。
2. **源码扫描**：有些写法让声明绕过内核检查（`set_option debug.skipKernelTC`）或由编译后的代码代替
   （`implemented_by`、`extern`），第一层看不出来，所以另外扫源码。扫之前先去掉注释与字符串。

规则与理由见 `.agents/notes/implemented/方法/从Λ往外长分六个阶段.md`。
-/

open Lean Elab Command

namespace Audit

/-- Lean 的标准公理。Mathlib 的定理普遍依赖这三条。 -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- 已登记的文献定理公理。阶段 4 之前为空；登记时每条要对应 `docs/` 里的出处记录。 -/
def allowedLiteratureAxioms : List Name := []

/-- 源码里不准出现的记号。`axiom` 也在内：文献定理到阶段 4 才登记。 -/
def forbiddenTokens : List String :=
  ["sorry", "admit", "native_decide", "implemented_by", "extern", "skipKernelTC",
   "ofReduceBool", "trustCompiler", "unsafe", "axiom"]

/-- 模块名是否落在前缀之下（`LinearVolumeBound` 本身也算）。 -/
def underPrefix (pfx mod : Name) : Bool := pfx.isPrefixOf mod

/-- 前缀下所有模块里声明的常量。 -/
def constantsUnder (env : Environment) (pfx : Name) : Array Name :=
  env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx =>
      match env.allImportedModuleNames[idx.toNat]? with
      | some mod => if underPrefix pfx mod then acc.push n else acc
      | none => acc
    | none => acc

/-- 第一层：公理依赖。返回每条问题的描述。 -/
def axiomViolations (pfx : Name) : CommandElabM (Array String) := do
  let env ← getEnv
  let allowed := standardAxioms ++ allowedLiteratureAxioms
  let mut out := #[]
  for c in constantsUnder env pfx do
    if let some (.axiomInfo _) := env.find? c then
      unless allowedLiteratureAxioms.contains c do
        out := out.push s!"{c}：模块里声明了未登记的公理"
    let axs ← collectAxioms c
    let bad := axs.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      out := out.push s!"{c}：依赖 {bad.toList}"
  return out

/-- 去掉 Lean 源码里的注释（含嵌套的块注释）与字符串字面量，换成空格，保留换行。 -/
def stripCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  let mut depth := 0      -- 块注释的嵌套深度
  let mut inLine := false
  let mut inStr := false
  while i < cs.size do
    let c := cs[i]!
    let n := cs[i+1]?.getD ' '
    if inLine then
      if c == '\n' then inLine := false; out := out.push c else out := out.push ' '
      i := i + 1
    else if depth > 0 then
      if c == '/' && n == '-' then depth := depth + 1; out := out ++ #[' ', ' ']; i := i + 2
      else if c == '-' && n == '/' then depth := depth - 1; out := out ++ #[' ', ' ']; i := i + 2
      else out := out.push (if c == '\n' then c else ' '); i := i + 1
    else if inStr then
      if c == '\\' then out := out ++ #[' ', ' ']; i := i + 2
      else
        if c == '"' then inStr := false
        out := out.push (if c == '\n' then c else ' '); i := i + 1
    else if c == '-' && n == '-' then inLine := true; out := out ++ #[' ', ' ']; i := i + 2
    else if c == '/' && n == '-' then depth := 1; out := out ++ #[' ', ' ']; i := i + 2
    else if c == '"' then inStr := true; out := out.push ' '; i := i + 1
    else out := out.push c; i := i + 1
  return String.ofList out.toList

/-- 字符能否出现在标识符的一节里（粗略，足够做整词匹配）。`.` 不算：`debug.skipKernelTC` 里的
`skipKernelTC` 要认成整词。 -/
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- 在一行里找整词出现的记号。 -/
def containsWord (line word : String) : Bool := Id.run do
  let parts := line.splitOn word
  if parts.length < 2 then return false
  let mut i := 0
  while i + 1 < parts.length do
    let before := parts[i]!.toList.getLast?
    let after := parts[i+1]!.toList.head?
    let okBefore := before.all (fun c => !isIdentChar c)
    let okAfter := after.all (fun c => !isIdentChar c)
    if okBefore && okAfter then return true
    i := i + 1
  return false

/-- 第二层：扫一个源文件。 -/
def scanFile (path : System.FilePath) : IO (Array String) := do
  let src ← IO.FS.readFile path
  let lines := (stripCommentsAndStrings src).splitOn "\n"
  let mut out := #[]
  let mut ln := 1
  for line in lines do
    for tok in forbiddenTokens do
      if containsWord line tok then
        out := out.push s!"{path}:{ln}：出现 `{tok}`"
    ln := ln + 1
  return out

/-- 递归列出目录下的 `.lean` 文件，连同它的模块名（`mod` 是目录对应的模块名前缀）。 -/
partial def leanFiles (dir : System.FilePath) (mod : Name) :
    IO (Array (System.FilePath × Name)) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← leanFiles e.path (mod.str e.fileName))
    else if e.path.extension == some "lean" then
      match e.path.fileStem with
      | some stem => out := out.push (e.path, mod.str stem)
      | none => pure ()
  return out

/-- 前缀对应的源文件与模块名：`<根>/<前缀路径>.lean` 与 `<根>/<前缀路径>/` 下的全部文件。 -/
def sourceFiles (root : System.FilePath) (pfx : Name) :
    IO (Array (System.FilePath × Name)) := do
  let base := pfx.components.foldl (fun p c => p / c.toString) root
  let mut out := #[]
  let single := base.addExtension "lean"
  if ← single.pathExists then out := out.push (single, pfx)
  if ← base.isDir then out := out ++ (← leanFiles base pfx)
  return out

/-- 前缀下有没有源文件没被导入（没导入的文件不会被第一层查到）。 -/
def unimportedFiles (files : Array (System.FilePath × Name)) : CommandElabM (Array String) := do
  let mods := (← getEnv).allImportedModuleNames
  let mut out := #[]
  for (f, modName) in files do
    unless mods.contains modName do
      out := out.push s!"{f}（{modName}）：没有被审计入口导入，第一层查不到它"
  return out

/-- 跑完两层，返回全部问题。`root` 是源码根目录。 -/
def runAudit (root : System.FilePath) (pfx : Name) : CommandElabM (Array String) := do
  let a ← axiomViolations pfx
  let files ← liftIO (sourceFiles root pfx)
  let mut b := #[]
  for (f, _) in files do b := b ++ (← liftIO (scanFile f))
  let c ← unimportedFiles files
  if files.isEmpty then
    return #[s!"{pfx}：在 {root} 下找不到源文件，审计没有对象"] ++ a ++ b ++ c
  return a ++ b ++ c

/-- `#audit "根目录" 前缀`：有问题就报错，没有就报告查了多少常量与文件。 -/
elab "#audit " root:str pfx:ident : command => do
  let root : System.FilePath := root.getString
  let issues ← runAudit root pfx.getId
  if issues.isEmpty then
    let n := (constantsUnder (← getEnv) pfx.getId).size
    let files ← liftIO (sourceFiles root pfx.getId)
    logInfo m!"审计通过：{pfx.getId} 下 {n} 个常量、{files.size} 个源文件"
  else
    throwError m!"审计发现 {issues.size} 个问题：\n{"\n".intercalate issues.toList}"

/-- `#audit_expect_fail "根目录" 前缀 "片段"`：自测用。审计必须失败，且问题里要出现给定片段。 -/
elab "#audit_expect_fail " root:str pfx:ident needle:str : command => do
  let issues ← runAudit root.getString pfx.getId
  let joined := "\n".intercalate issues.toList
  if issues.isEmpty then
    throwError m!"自测失败：{pfx.getId} 应当被审计拦下，实际通过了"
  unless (joined.splitOn needle.getString).length > 1 do
    throwError m!"自测失败：{pfx.getId} 被拦下了，但问题里没有「{needle.getString}」：\n{joined}"
  logInfo m!"自测通过：{pfx.getId} 被拦下（{issues.size} 个问题）"

end Audit
