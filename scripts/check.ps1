# 完整检查：编译整个库，先确认审计自己能抓到作弊样本，再审计本项目。
# 任何一步失败就停下，退出码非 0。在项目根目录跑：pwsh scripts/check.ps1
$ErrorActionPreference = 'Stop'
Set-Location (Split-Path $PSScriptRoot -Parent)

$steps = @(
    @{ Name = '编译 LinearVolumeBound'; Cmd = { lake build } },
    @{ Name = '编译审计工具与样本';     Cmd = { lake build Audit } },
    @{ Name = '审计自测';               Cmd = { lake env lean scripts/AuditSelfTest.lean } },
    @{ Name = '审计本项目';             Cmd = { lake env lean scripts/RunAudit.lean } }
)

foreach ($s in $steps) {
    Write-Host "== $($s.Name)"
    & $s.Cmd
    if ($LASTEXITCODE -ne 0) {
        Write-Host "失败：$($s.Name)（退出码 $LASTEXITCODE）"
        exit $LASTEXITCODE
    }
}
Write-Host '全部通过'
