module

public import LinearVolumeBound.Section8Numeric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# 双曲面模型里的螺旋运动与半转（原稿第 601 至 610 行、第 656 行）

原稿第 607 行在双曲面模型 $\{x\in\mathbb R^{1,3}:\langle x,x\rangle=-1,\ x_0>0\}$ 里算 $Xx$、$Yx$ 的坐标，
第 656 行的附注算 $\cosh d(x,Xx)$ 的上界。这两处只用 $4\times4$ 矩阵与 Minkowski 内积，
不用流形的几何，所以本文件给出模型的具体定义，把两处写成要证的定理。

## 坐标约定

- 第 0 个坐标是时间坐标；第 1 个空间坐标沿公垂方向；第 2、3 个空间坐标合成复平面 $w=x_2+ix_3$。
- 公垂中点 $x$ 取作原点 `hypOrigin`。第一条轴过 $(\cosh r,\sinh r,0,0)$、方向为实轴；
  螺旋元 $X=T^{-1}ST$，$T$ 是沿公垂方向平移 $-r$，$S$ 是沿第 2 坐标轴平移 $n\ell$ 并在 $(e_1,e_3)$ 平面转 $n\theta$。
  这个取向使 $Xx$ 的空间坐标恰为原稿的 $(A,C+iB)$。
- `halfTurn p` 把 $(x_1,w)$ 映到 $(-x_1,e^{2ip}\bar w)$。$Y=\rho X\rho^{-1}$ 时 $Yx=\rho(Xx)$（`conj_helix_hypOrigin`），
  $Yx$ 的坐标见 `halfTurn_helixPt_eq`，两者都已机器验证。
  「它把第一条轴映到过 $(\cosh r,-\sinh r,0,0)$、方向为 $e^{2ip}$ 的第二条轴」与「它的转轴是过 $x$、方向为 $e^{ip}$ 的直线
  （两轴方向的角平分线），不是公垂线本身」这两句是手算，未机器验证。
  原稿第 607 行写「绕公垂半转」，与它给出的坐标 $(-A,e^{2ip}(C-iB))$ 不符；
  这是已登记的检验发现候选（`docs/证明分析/推断登记.md`〈三〉第 607 行），本文件照原稿给出的坐标陈述。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Matrix

/-- Minkowski 内积 $\langle u,v\rangle=-u_0v_0+u_1v_1+u_2v_2+u_3v_3$。 -/
def lorentzInner (u v : Fin 4 → ℝ) : ℝ := -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- 双曲面模型的原点 $(1,0,0,0)$，取作两轴的公垂中点 $x$。 -/
def hypOrigin : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- 沿第 1 个空间坐标（公垂方向）平移 $a$ 的 Lorentz 变换。 -/
noncomputable def boost1 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![cosh a, sinh a, 0, 0; sinh a, cosh a, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- 沿第 2 个空间坐标平移 $a$ 的 Lorentz 变换。 -/
noncomputable def boost2 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![cosh a, 0, sinh a, 0; 0, 1, 0, 0; sinh a, 0, cosh a, 0; 0, 0, 0, 1]

/-- 在 $(e_1,e_3)$ 平面里转角 $\varphi$：$x_1\mapsto x_1\cos\varphi+x_3\sin\varphi$，$x_3\mapsto -x_1\sin\varphi+x_3\cos\varphi$。 -/
noncomputable def rot13 (φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, cos φ, 0, sin φ; 0, 0, 1, 0; 0, -sin φ, 0, cos φ]

/-- 「经 Lorentz 平移、螺旋运动与逆平移」：第一条轴上平移 $n\ell$、转 $n\theta$ 的螺旋元 $X=T^{-1}ST$。 -/
noncomputable def helix (n : ℕ) (ℓ θ r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  boost1 r * (boost2 (n * ℓ) * rot13 (n * θ)) * boost1 (-r)

/-- 螺旋元的逆 $X^{-1}=T^{-1}S^{-1}T$。 -/
noncomputable def helixInv (n : ℕ) (ℓ θ r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  boost1 r * (rot13 (-(n * θ)) * boost2 (-(n * ℓ))) * boost1 (-r)

/-- 把第一条轴映到第二条轴的半转 $\rho:(x_1,w)\mapsto(-x_1,e^{2ip}\bar w)$。 -/
noncomputable def halfTurn (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, cos (2 * p), sin (2 * p); 0, 0, sin (2 * p), -cos (2 * p)]

/-- $Xx$：螺旋元作用在公垂中点上。 -/
noncomputable def helixPt (n : ℕ) (ℓ θ r : ℝ) : Fin 4 → ℝ := helix n ℓ θ r *ᵥ hypOrigin

/-- $X^{-1}x$。 -/
noncomputable def helixInvPt (n : ℕ) (ℓ θ r : ℝ) : Fin 4 → ℝ := helixInv n ℓ θ r *ᵥ hypOrigin

/-- $Xx$ 与 $X^{-1}x$ 共同的时间坐标 $\cosh(n\ell)+(\cosh(n\ell)-\cos(n\theta))\sinh^2r$（第 613 行恒等式方括号里的量）。 -/
noncomputable def helixTime (n : ℕ) (ℓ θ r : ℝ) : ℝ :=
  Real.cosh (n * ℓ) + (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2

/-! ### 辅助引理：基本矩阵的化简与作用公式 -/

private lemma s4a_boost2_zero : boost2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boost2]

private lemma s4a_rot13_zero : rot13 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot13]

private lemma s4a_boost1_mul_neg (a : ℝ) : boost1 a * boost1 (-a) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost1, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_neg, Real.sinh_neg] <;>
    first | ring1 | linear_combination Real.cosh_sq a

private lemma s4a_boost1_neg_mul (a : ℝ) : boost1 (-a) * boost1 a = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost1, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_neg, Real.sinh_neg] <;>
    first | ring1 | linear_combination Real.cosh_sq a

private lemma s4a_boost2_mul_neg (a : ℝ) : boost2 a * boost2 (-a) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost2, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_neg, Real.sinh_neg] <;>
    first | ring1 | linear_combination Real.cosh_sq a

private lemma s4a_rot13_mul_neg (φ : ℝ) : rot13 φ * rot13 (-φ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot13, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_neg, Real.sin_neg] <;>
    first | ring1 | linear_combination Real.cos_sq_add_sin_sq φ

private lemma s4a_boost1_apply (a : ℝ) (v : Fin 4 → ℝ) :
    boost1 a *ᵥ v =
      ![Real.cosh a * v 0 + Real.sinh a * v 1, Real.sinh a * v 0 + Real.cosh a * v 1, v 2, v 3] := by
  funext i; fin_cases i <;> simp [boost1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma s4a_boost2_apply (a : ℝ) (v : Fin 4 → ℝ) :
    boost2 a *ᵥ v =
      ![Real.cosh a * v 0 + Real.sinh a * v 2, v 1, Real.sinh a * v 0 + Real.cosh a * v 2, v 3] := by
  funext i; fin_cases i <;> simp [boost2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma s4a_rot13_apply (φ : ℝ) (v : Fin 4 → ℝ) :
    rot13 φ *ᵥ v =
      ![v 0, Real.cos φ * v 1 + Real.sin φ * v 3, v 2, -Real.sin φ * v 1 + Real.cos φ * v 3] := by
  funext i; fin_cases i <;> simp [rot13, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma s4a_halfTurn_apply_vec (p T A C B : ℝ) :
    halfTurn p *ᵥ ![T, A, C, B] =
      ![T, -A, Real.cos (2 * p) * C + Real.sin (2 * p) * B,
        Real.sin (2 * p) * C - Real.cos (2 * p) * B] := by
  funext i
  fin_cases i <;> simp [halfTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma s4a_lorentzInner_vec (T A C B T' A' C' B' : ℝ) :
    lorentzInner ![T, A, C, B] ![T', A', C', B'] = -(T * T') + A * A' + C * C' + B * B' := by
  simp [lorentzInner]

/-- 螺旋元作用在原点上的逐步分解：先 $T^{-1}$（`boost1 (-r)`），再转，再 `boost2`，最后 `boost1 r`。 -/
private lemma s4a_helixPt_chain (n : ℕ) (ℓ θ r : ℝ) :
    helixPt n ℓ θ r =
      boost1 r *ᵥ (boost2 (n * ℓ) *ᵥ (rot13 (n * θ) *ᵥ (boost1 (-r) *ᵥ hypOrigin))) := by
  unfold helixPt helix
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma s4a_helixInvPt_chain (n : ℕ) (ℓ θ r : ℝ) :
    helixInvPt n ℓ θ r =
      boost1 r *ᵥ (rot13 (-(n * θ)) *ᵥ (boost2 (-(n * ℓ)) *ᵥ (boost1 (-r) *ᵥ hypOrigin))) := by
  unfold helixInvPt helixInv
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ### 锚点 -/

/-- 锚点：原点在双曲面上，$\langle x,x\rangle=-1$。 -/
theorem lorentzInner_hypOrigin : lorentzInner hypOrigin hypOrigin = -1 := by
  simp [lorentzInner, hypOrigin]

/-- 锚点：$r=0$、$\theta=0$ 时 $Xx=(\cosh n\ell,0,\sinh n\ell,0)$。 -/
theorem helixPt_r_zero_theta_zero (n : ℕ) (ℓ : ℝ) :
    helixPt n ℓ 0 0 = ![Real.cosh (n * ℓ), 0, Real.sinh (n * ℓ), 0] := by
  rw [s4a_helixPt_chain]
  funext i
  fin_cases i <;> simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin]

/-- 锚点：$p=0$ 时半转把 $(1,2,3,4)$ 映到 $(1,-2,3,-4)$。 -/
theorem halfTurn_zero_mulVec : halfTurn 0 *ᵥ ![1, 2, 3, 4] = ![1, -2, 3, -4] := by
  funext i
  fin_cases i <;> norm_num [halfTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- 锚点：$\ell=\theta=0$ 时螺旋元是恒等变换。 -/
theorem helix_trivial (n : ℕ) (r : ℝ) : helix n 0 0 r = 1 := by
  unfold helix
  rw [mul_zero, s4a_boost2_zero, s4a_rot13_zero, mul_one, mul_one]
  exact s4a_boost1_mul_neg r

/-- 锚点：`boost1 a` 把原点移到 $(\cosh a,\sinh a,0,0)$。 -/
theorem boost1_hypOrigin (a : ℝ) : boost1 a *ᵥ hypOrigin = ![Real.cosh a, Real.sinh a, 0, 0] := by
  funext i
  fin_cases i <;> simp [boost1, hypOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- 锚点：`boost2 a` 把原点移到 $(\cosh a,0,\sinh a,0)$。 -/
theorem boost2_hypOrigin (a : ℝ) : boost2 a *ᵥ hypOrigin = ![Real.cosh a, 0, Real.sinh a, 0] := by
  funext i
  fin_cases i <;> simp [boost2, hypOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- 锚点：`rot13 φ` 把 $e_1$ 转到 $\cos\varphi\,e_1-\sin\varphi\,e_3$，把 $e_3$ 转到 $\sin\varphi\,e_1+\cos\varphi\,e_3$（定向）。 -/
theorem rot13_basis (φ : ℝ) :
    rot13 φ *ᵥ ![0, 1, 0, 0] = ![0, Real.cos φ, 0, -Real.sin φ] ∧
      rot13 φ *ᵥ ![0, 0, 0, 1] = ![0, Real.sin φ, 0, Real.cos φ] := by
  constructor
  · funext i; fin_cases i <;> simp [rot13, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · funext i; fin_cases i <;> simp [rot13, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- 锚点：$r=0$、$\theta=0$ 时 $X^{-1}x=(\cosh n\ell,0,-\sinh n\ell,0)$。 -/
theorem helixInvPt_r_zero_theta_zero (n : ℕ) (ℓ : ℝ) :
    helixInvPt n ℓ 0 0 = ![Real.cosh (n * ℓ), 0, -Real.sinh (n * ℓ), 0] := by
  rw [s4a_helixInvPt_chain]
  funext i
  fin_cases i <;> simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin,
    Real.cosh_neg, Real.sinh_neg]

/-- 锚点：`helixInv` 在 $\ell=\theta=0$ 时是恒等变换。 -/
theorem helixInv_trivial (n : ℕ) (r : ℝ) : helixInv n 0 0 r = 1 := by
  unfold helixInv
  simp only [mul_zero, neg_zero, s4a_rot13_zero, s4a_boost2_zero, mul_one]
  exact s4a_boost1_mul_neg r

/-- 锚点：$n=1$、$\ell=0$、$\theta=\pi$ 时时间坐标为 $1+2\sinh^2r$。 -/
theorem helixTime_anchor (r : ℝ) : helixTime 1 0 π r = 1 + 2 * Real.sinh r ^ 2 := by
  unfold helixTime
  simp only [Nat.cast_one, one_mul, Real.cosh_zero, Real.cos_pi]
  ring

/-- 锚点：$p=\pi/4$ 时半转把 $(1,2,3,4)$ 映到 $(1,-2,4,3)$（检验 $2p$）。 -/
theorem halfTurn_quarter_mulVec : halfTurn (π / 4) *ᵥ ![1, 2, 3, 4] = ![1, -2, 4, 3] := by
  have hc : Real.cos (2 * (π / 4)) = 0 := by
    rw [show 2 * (π / 4) = π / 2 by ring]
    exact Real.cos_pi_div_two
  have hs : Real.sin (2 * (π / 4)) = 1 := by
    rw [show 2 * (π / 4) = π / 2 by ring]
    exact Real.sin_pi_div_two
  funext i
  fin_cases i <;> simp [halfTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hc, hs]

/-! ### 第 607 行：$Xx$、$Yx$ 的坐标 -/

/-- 「经 Lorentz 平移、螺旋运动与逆平移，可得 $Xx$ 的空间坐标为 $(A,C+iB)$」（时间坐标为 `helixTime`）。 -/
theorem helixPt_eq (n : ℕ) (ℓ θ r : ℝ) :
    helixPt n ℓ θ r = ![helixTime n ℓ θ r, coordA n ℓ θ r, coordC n ℓ r, coordB n θ r] := by
  rw [s4a_helixPt_chain]
  funext i
  fin_cases i
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, helixTime,
      Real.cosh_neg, Real.sinh_neg]
    linear_combination (Real.cosh ((n : ℝ) * ℓ)) * Real.cosh_sq r
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, coordA,
      Real.cosh_neg, Real.sinh_neg]
    ring
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, coordC,
      Real.cosh_neg, Real.sinh_neg]
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, coordB,
      Real.cosh_neg, Real.sinh_neg]

/-- $Xx$ 在双曲面上：$\langle Xx,Xx\rangle=-1$。 -/
theorem lorentzInner_helixPt_self (n : ℕ) (ℓ θ r : ℝ) :
    lorentzInner (helixPt n ℓ θ r) (helixPt n ℓ θ r) = -1 := by
  have hT : helixTime n ℓ θ r =
      Real.cosh (n * ℓ) * Real.cosh r ^ 2 - Real.sinh r ^ 2 * Real.cos (n * θ) := by
    unfold helixTime
    linear_combination (-Real.cosh (n * ℓ)) * Real.cosh_sq r
  rw [helixPt_eq, hT, s4a_lorentzInner_vec]
  unfold coordA coordB coordC
  linear_combination
    (-(1 + Real.cosh r ^ 2 * Real.cosh ((n : ℝ) * ℓ) ^ 2
      - Real.cos ((n : ℝ) * θ) ^ 2 * Real.sinh r ^ 2)) * Real.cosh_sq r
    - Real.cosh r ^ 2 * Real.cosh_sq ((n : ℝ) * ℓ)
    + Real.sinh r ^ 2 * Real.cos_sq_add_sin_sq ((n : ℝ) * θ)

/-- 半转是对合：$\rho^2=1$。 -/
theorem halfTurn_mul_self (p : ℝ) : halfTurn p * halfTurn p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurn, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first
    | ring1
    | linear_combination Real.cos_sq_add_sin_sq (2 * p)

/-- 半转固定公垂中点：$\rho x=x$。 -/
theorem halfTurn_hypOrigin (p : ℝ) : halfTurn p *ᵥ hypOrigin = hypOrigin := by
  funext i
  fin_cases i <;> simp [halfTurn, hypOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- $Y=\rho X\rho^{-1}$ 时 $Yx=\rho(Xx)$。 -/
theorem conj_helix_hypOrigin (n : ℕ) (ℓ θ r p : ℝ) :
    (halfTurn p * helix n ℓ θ r * halfTurn p) *ᵥ hypOrigin = halfTurn p *ᵥ helixPt n ℓ θ r := by
  unfold helixPt
  rw [← Matrix.mulVec_mulVec, halfTurn_hypOrigin, ← Matrix.mulVec_mulVec]

/-- 「则得 $Yx$ 的空间坐标 $(-A,e^{2ip}(C-iB))$」：$e^{2ip}(C-iB)=(C\cos2p+B\sin2p)+i(C\sin2p-B\cos2p)$。
「二者时间坐标相等」。 -/
theorem halfTurn_helixPt_eq (n : ℕ) (ℓ θ r p : ℝ) :
    halfTurn p *ᵥ helixPt n ℓ θ r =
      ![helixTime n ℓ θ r, -coordA n ℓ θ r,
        coordC n ℓ r * Real.cos (2 * p) + coordB n θ r * Real.sin (2 * p),
        coordC n ℓ r * Real.sin (2 * p) - coordB n θ r * Real.cos (2 * p)] := by
  rw [helixPt_eq, s4a_halfTurn_apply_vec]
  funext i
  fin_cases i <;> simp <;> ring

/-- 半转保持 Minkowski 内积：$\rho$ 的空间部分在 $(x_2,x_3)$ 上是正交矩阵，$x_1$ 反号。 -/
private lemma s4f_halfTurn_lorentzInner (p : ℝ) (u v : Fin 4 → ℝ) :
    lorentzInner (halfTurn p *ᵥ u) (halfTurn p *ᵥ v) = lorentzInner u v := by
  simp [lorentzInner, halfTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  linear_combination (u 2 * v 2 + u 3 * v 3) * Real.sin_sq_add_cos_sq (2 * p)

/-- 半转不改时间坐标。 -/
private lemma s4f_halfTurn_zero (p : ℝ) (u : Fin 4 → ℝ) : (halfTurn p *ᵥ u) 0 = u 0 := by
  simp [halfTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- 「空间坐标差的欧氏范数即为 $2\sinh(d/2)$」：双曲面上两点时间坐标相等、$\cosh d=-\langle u,v\rangle$ 时，
空间坐标差的平方和等于 $4\sinh^2(d/2)$。 -/
theorem spatial_dist_sq_eq {u v : Fin 4 → ℝ} {d : ℝ} (hu : lorentzInner u u = -1)
    (hv : lorentzInner v v = -1) (h0 : u 0 = v 0) (hd : Real.cosh d = -lorentzInner u v) :
    (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 + (u 3 - v 3) ^ 2 = (2 * Real.sinh (d / 2)) ^ 2 := by
  have hc : Real.cosh d = 1 + 2 * Real.sinh (d / 2) ^ 2 := by
    have h := Real.cosh_two_mul (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h
    linear_combination h + Real.cosh_sq (d / 2)
  unfold lorentzInner at hu hv hd
  linear_combination hu + hv - 2 * hd + 2 * hc + (u 0 - v 0) * h0

/-- 双曲面上两点 $u,v$ 时间坐标相等时，$-\langle u,v\rangle=1+\tfrac12\sum_{i=1}^{3}(u_i-v_i)^2$。 -/
private lemma s4f_neg_inner_eq {u v : Fin 4 → ℝ} (hu : lorentzInner u u = -1)
    (hv : lorentzInner v v = -1) (h0 : u 0 = v 0) :
    -lorentzInner u v = 1 + ((u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 + (u 3 - v 3) ^ 2) / 2 := by
  unfold lorentzInner at hu hv ⊢
  linear_combination (-1 / 2 : ℝ) * hu + (-1 / 2 : ℝ) * hv + (-(u 0 - v 0) / 2) * h0

/-- 双曲面上两点 $u,v$ 时间坐标相等、空间坐标差的平方和为 $4S$ 时，$\tfrac12(-\langle u,v\rangle-1)=S$。 -/
private lemma s4f_sSq_of_inner {u v : Fin 4 → ℝ} {S : ℝ} (hu : lorentzInner u u = -1)
    (hv : lorentzInner v v = -1) (h0 : u 0 = v 0)
    (hS : (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 + (u 3 - v 3) ^ 2 = 4 * S) :
    (-lorentzInner u v - 1) / 2 = S := by
  have hsum := s4f_neg_inner_eq hu hv h0
  have hge : 1 ≤ -lorentzInner u v := by
    have : 0 ≤ (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 + (u 3 - v 3) ^ 2 := by positivity
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, Real.cosh d = -lorentzInner u v :=
    ⟨Real.arcosh _, Real.cosh_arcosh hge⟩
  have hsp := spatial_dist_sq_eq hu hv h0 hd
  have hc : Real.cosh d = 1 + 2 * Real.sinh (d / 2) ^ 2 := by
    have h := Real.cosh_two_mul (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h
    linear_combination h + Real.cosh_sq (d / 2)
  have h4 : (2 * Real.sinh (d / 2)) ^ 2 = 4 * Real.sinh (d / 2) ^ 2 := by ring
  have hsq : Real.sinh (d / 2) ^ 2 = S := by linarith
  linarith

/-- 式 (8.1) 的等式部分：$\tfrac12(-\langle Xx,\rho Xx\rangle-1)=A^2+(C\sin p-B\cos p)^2$。 -/
theorem helix_halfTurn_sSq (n : ℕ) (ℓ θ r p : ℝ) :
    (-lorentzInner (helixPt n ℓ θ r) (halfTurn p *ᵥ helixPt n ℓ θ r) - 1) / 2 = sSq n ℓ θ r p := by
  have hu := lorentzInner_helixPt_self n ℓ θ r
  have hv : lorentzInner (halfTurn p *ᵥ helixPt n ℓ θ r) (halfTurn p *ᵥ helixPt n ℓ θ r) = -1 := by
    rw [s4f_halfTurn_lorentzInner, hu]
  unfold sSq
  refine s4f_sSq_of_inner hu hv ?_ ?_
  · rw [s4f_halfTurn_zero]
  · rw [halfTurn_helixPt_eq, helixPt_eq, Real.cos_two_mul, Real.sin_two_mul]
    simp
    linear_combination
      (4 * (coordC n ℓ r * Real.sin p - coordB n θ r * Real.cos p) ^ 2
        - 8 * coordC n ℓ r * Real.sin p * (coordC n ℓ r * Real.sin p - coordB n θ r * Real.cos p)
        + 4 * coordC n ℓ r ^ 2 * (Real.sin p ^ 2 + Real.cos p ^ 2 - 1)) * Real.sin_sq_add_cos_sq p

/-- $X\cdot X^{-1}=1$。 -/
theorem helix_mul_helixInv (n : ℕ) (ℓ θ r : ℝ) : helix n ℓ θ r * helixInv n ℓ θ r = 1 := by
  have key : boost2 ((n : ℝ) * ℓ) * rot13 ((n : ℝ) * θ) *
      (rot13 (-((n : ℝ) * θ)) * boost2 (-((n : ℝ) * ℓ))) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rot13 ((n : ℝ) * θ)) (rot13 (-((n : ℝ) * θ))),
      s4a_rot13_mul_neg, Matrix.one_mul, s4a_boost2_mul_neg]
  unfold helix helixInv
  calc boost1 r * (boost2 ((n : ℝ) * ℓ) * rot13 ((n : ℝ) * θ)) * boost1 (-r) *
        (boost1 r * (rot13 (-((n : ℝ) * θ)) * boost2 (-((n : ℝ) * ℓ))) * boost1 (-r))
      = boost1 r * ((boost2 ((n : ℝ) * ℓ) * rot13 ((n : ℝ) * θ)) * (boost1 (-r) * boost1 r) *
          (rot13 (-((n : ℝ) * θ)) * boost2 (-((n : ℝ) * ℓ)))) * boost1 (-r) := by
        simp only [Matrix.mul_assoc]
    _ = boost1 r * ((boost2 ((n : ℝ) * ℓ) * rot13 ((n : ℝ) * θ)) *
          (rot13 (-((n : ℝ) * θ)) * boost2 (-((n : ℝ) * ℓ)))) * boost1 (-r) := by
        rw [s4a_boost1_neg_mul, Matrix.mul_one]
    _ = 1 := by
        rw [key, Matrix.mul_one, s4a_boost1_mul_neg]

/-- 「换用逆元时 $B,C$ 同号变反」：$X^{-1}x$ 的空间坐标为 $(A,-C-iB)$。 -/
theorem helixInvPt_eq (n : ℕ) (ℓ θ r : ℝ) :
    helixInvPt n ℓ θ r = ![helixTime n ℓ θ r, coordA n ℓ θ r, -coordC n ℓ r, -coordB n θ r] := by
  rw [s4a_helixInvPt_chain]
  funext i
  fin_cases i
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, helixTime,
      Real.cosh_neg, Real.sinh_neg, Real.cos_neg, Real.sin_neg]
    linear_combination (Real.cosh ((n : ℝ) * ℓ)) * Real.cosh_sq r
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, coordA,
      Real.cosh_neg, Real.sinh_neg, Real.cos_neg, Real.sin_neg]
    ring
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, coordC,
      Real.cosh_neg, Real.sinh_neg, Real.cos_neg, Real.sin_neg]
  · simp [s4a_boost1_apply, s4a_boost2_apply, s4a_rot13_apply, hypOrigin, coordB,
      Real.cosh_neg, Real.sinh_neg, Real.cos_neg, Real.sin_neg]

/-- 式 (8.1) 对逆元的等式部分（原稿「距离不变」）：$\tfrac12(-\langle X^{-1}x,\rho X^{-1}x\rangle-1)=A^2+(C\sin p-B\cos p)^2$。 -/
theorem helixInv_halfTurn_sSq (n : ℕ) (ℓ θ r p : ℝ) :
    (-lorentzInner (helixInvPt n ℓ θ r) (halfTurn p *ᵥ helixInvPt n ℓ θ r) - 1) / 2 = sSq n ℓ θ r p := by
  have hu : lorentzInner (helixInvPt n ℓ θ r) (helixInvPt n ℓ θ r) = -1 := by
    have h := lorentzInner_helixPt_self n ℓ θ r
    rw [helixPt_eq, s4a_lorentzInner_vec] at h
    rw [helixInvPt_eq, s4a_lorentzInner_vec]
    linear_combination h
  have hv : lorentzInner (halfTurn p *ᵥ helixInvPt n ℓ θ r) (halfTurn p *ᵥ helixInvPt n ℓ θ r) = -1 := by
    rw [s4f_halfTurn_lorentzInner, hu]
  unfold sSq
  refine s4f_sSq_of_inner hu hv ?_ ?_
  · rw [s4f_halfTurn_zero]
  · rw [helixInvPt_eq, s4a_halfTurn_apply_vec, Real.cos_two_mul, Real.sin_two_mul]
    simp
    linear_combination
      (4 * (coordC n ℓ r * Real.sin p - coordB n θ r * Real.cos p) ^ 2
        - 8 * coordC n ℓ r * Real.sin p * (coordC n ℓ r * Real.sin p - coordB n θ r * Real.cos p)
        + 4 * coordC n ℓ r ^ 2 * (Real.sin p ^ 2 + Real.cos p ^ 2 - 1)) * Real.sin_sq_add_cos_sq p

/-! ### 第 656 行附注的位移上界 -/

/-- 「$\cosh d(x,Xx)\le(1+\cosh\ell)\cosh^2r-1$」（$n=1$；$\cosh d(x,Xx)=-\langle x,Xx\rangle$）。 -/
theorem remark_displacement_le (ℓ θ r : ℝ) :
    -lorentzInner hypOrigin (helixPt 1 ℓ θ r) ≤ (1 + Real.cosh ℓ) * Real.cosh r ^ 2 - 1 := by
  rw [helixPt_eq]
  unfold hypOrigin
  rw [s4a_lorentzInner_vec]
  have key : (1 + Real.cosh ℓ) * Real.cosh r ^ 2 - 1 - helixTime 1 ℓ θ r =
      Real.sinh r ^ 2 * (1 + Real.cos θ) := by
    unfold helixTime
    simp only [Nat.cast_one, one_mul]
    linear_combination (1 + Real.cosh ℓ) * Real.cosh_sq r
  have hnn : 0 ≤ Real.sinh r ^ 2 * (1 + Real.cos θ) :=
    mul_nonneg (sq_nonneg _) (by linarith [Real.neg_one_le_cos θ])
  nlinarith [key, hnn]

end LinearVolumeBound
