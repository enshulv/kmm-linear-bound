module

public import LinearVolumeBound.UpperHalfSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Inversion.Basic

@[expose] public section

namespace LinearVolumeBound

open Real

def uhsEmb (p : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1.1, p.1.2, p.2]

def uhsRefl (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (p.1, -p.2)

theorem uhsEmb_dist (p q : (ℝ × ℝ) × ℝ) :
    dist (uhsEmb p) (uhsEmb q) =
      √((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [uhsEmb, Real.dist_eq, sq_abs]

theorem uhsCosh_comm (p q : (ℝ × ℝ) × ℝ) : uhsCosh p q = uhsCosh q p := by
  unfold uhsCosh
  congr 1
  ring

theorem uhsDist_comm (p q : (ℝ × ℝ) × ℝ) : uhsDist p q = uhsDist q p := by
  unfold uhsDist
  rw [uhsCosh_comm]

theorem uhsDist_nonneg {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) : 0 ≤ uhsDist p q :=
  Real.arcosh_nonneg (one_le_uhsCosh hp hq)

theorem sinh_half_sq (d : ℝ) : sinh (d / 2) ^ 2 = (cosh d - 1) / 2 := by
  have h := Real.cosh_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring, Real.cosh_sq'] at h
  linarith

theorem cosh_half_sq (d : ℝ) : cosh (d / 2) ^ 2 = (cosh d + 1) / 2 := by
  have h := Real.cosh_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring] at h
  have h2 := Real.cosh_sq (d / 2)
  linarith

theorem sinh_half_uhsDist {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    sinh (uhsDist p q / 2) = dist (uhsEmb p) (uhsEmb q) / (2 * √(p.2 * q.2)) := by
  have hL : 0 ≤ sinh (uhsDist p q / 2) :=
    Real.sinh_nonneg_iff.2 (by linarith [uhsDist_nonneg hp hq])
  have hR : 0 ≤ dist (uhsEmb p) (uhsEmb q) / (2 * √(p.2 * q.2)) := by positivity
  have hs : sinh (uhsDist p q / 2) ^ 2 = (uhsCosh p q - 1) / 2 := by
    rw [sinh_half_sq, cosh_uhsDist hp hq]
  have hp0 : p.2 ≠ 0 := hp.ne'
  have hq0 : q.2 ≠ 0 := hq.ne'
  have hsq : (dist (uhsEmb p) (uhsEmb q) / (2 * √(p.2 * q.2))) ^ 2 = (uhsCosh p q - 1) / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), uhsEmb_dist, Real.sq_sqrt (by positivity)]
    unfold uhsCosh
    field_simp
    ring
  exact (pow_left_inj₀ hL hR two_ne_zero).1 (by rw [hs, hsq])

theorem cosh_half_uhsDist {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    cosh (uhsDist p q / 2) = dist (uhsEmb p) (uhsEmb (uhsRefl q)) / (2 * √(p.2 * q.2)) := by
  have hL : 0 ≤ cosh (uhsDist p q / 2) := (Real.cosh_pos _).le
  have hR : 0 ≤ dist (uhsEmb p) (uhsEmb (uhsRefl q)) / (2 * √(p.2 * q.2)) := by positivity
  have hs : cosh (uhsDist p q / 2) ^ 2 = (uhsCosh p q + 1) / 2 := by
    rw [cosh_half_sq, cosh_uhsDist hp hq]
  have hp0 : p.2 ≠ 0 := hp.ne'
  have hq0 : q.2 ≠ 0 := hq.ne'
  have hsq : (dist (uhsEmb p) (uhsEmb (uhsRefl q)) / (2 * √(p.2 * q.2))) ^ 2
      = (uhsCosh p q + 1) / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), uhsEmb_dist, Real.sq_sqrt (by positivity)]
    unfold uhsCosh uhsRefl
    field_simp
    ring
  exact (pow_left_inj₀ hL hR two_ne_zero).1 (by rw [hs, hsq])

theorem uhsDist_self {p : (ℝ × ℝ) × ℝ} : uhsDist p p = 0 := by
  unfold uhsDist uhsCosh
  simp [Real.arcosh_zero]

theorem sqrt_mul_sqrt_eq {a b c : (ℝ × ℝ) × ℝ} (ha : 0 < a.2) (hb : 0 < b.2) :
    √(a.2 * b.2) * √(c.2 * b.2) = b.2 * √(a.2 * c.2) := by
  rw [← Real.sqrt_mul (mul_nonneg ha.le hb.le)]
  rw [show a.2 * b.2 * (c.2 * b.2) = b.2 ^ 2 * (a.2 * c.2) by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]

theorem dist_refl_self {b : (ℝ × ℝ) × ℝ} (hb : 0 < b.2) :
    dist (uhsEmb b) (uhsEmb (uhsRefl b)) = 2 * b.2 := by
  have h : (b.1.1 - (uhsRefl b).1.1) ^ 2 + (b.1.2 - (uhsRefl b).1.2) ^ 2
      + (b.2 - (uhsRefl b).2) ^ 2 = (2 * b.2) ^ 2 := by
    simp only [uhsRefl, sub_self]
    ring
  rw [uhsEmb_dist, h, Real.sqrt_sq (by linarith)]

theorem uhsDist_triangle {a b c : (ℝ × ℝ) × ℝ} (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2) :
    uhsDist a c ≤ uhsDist a b + uhsDist b c := by
  rw [uhsDist_comm b c]
  have key : sinh (uhsDist a c / 2) ≤ sinh ((uhsDist a b + uhsDist c b) / 2) := by
    rw [add_div, Real.sinh_add, sinh_half_uhsDist ha hc, sinh_half_uhsDist ha hb,
      cosh_half_uhsDist ha hb, cosh_half_uhsDist hc hb, sinh_half_uhsDist hc hb]
    have ptol := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
      (uhsEmb a) (uhsEmb b) (uhsEmb c) (uhsEmb (uhsRefl b))
    rw [dist_refl_self hb, dist_comm (uhsEmb b) (uhsEmb c)] at ptol
    have hst := sqrt_mul_sqrt_eq (c := c) ha hb
    have hu : 0 < √(a.2 * c.2) := Real.sqrt_pos.2 (mul_pos ha hc)
    have e : 2 * √(a.2 * b.2) * (2 * √(c.2 * b.2)) = 4 * (b.2 * √(a.2 * c.2)) := by
      rw [← hst]
      ring
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_le_div_iff₀ (by positivity) (by positivity), e]
    nlinarith [mul_le_mul_of_nonneg_left ptol hu.le]
  have h := Real.sinh_le_sinh.1 key
  linarith

structure UHS where
  pt : (ℝ × ℝ) × ℝ
  pos : 0 < pt.2

noncomputable instance : MetricSpace UHS where
  dist p q := uhsDist p.pt q.pt
  dist_self _ := uhsDist_self
  dist_comm p q := uhsDist_comm p.pt q.pt
  dist_triangle p q r := uhsDist_triangle p.pos q.pos r.pos
  eq_of_dist_eq_zero {p q} h := by
    have h0 : uhsDist p.pt q.pt = 0 := h
    have h1 := sinh_half_uhsDist p.pos q.pos
    rw [h0, zero_div, Real.sinh_zero] at h1
    have hden : 2 * √(p.pt.2 * q.pt.2) ≠ 0 :=
      (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos p.pos q.pos))).ne'
    have hd : dist (uhsEmb p.pt) (uhsEmb q.pt) = 0 := by
      rcases div_eq_zero_iff.1 h1.symm with h2 | h2
      · exact h2
      · exact absurd h2 hden
    rw [uhsEmb_dist, Real.sqrt_eq_zero'] at hd
    have hx : (p.pt.1.1 - q.pt.1.1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.pt.1.1 - q.pt.1.1), sq_nonneg (p.pt.1.2 - q.pt.1.2),
        sq_nonneg (p.pt.2 - q.pt.2)]
    have hy : (p.pt.1.2 - q.pt.1.2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.pt.1.1 - q.pt.1.1), sq_nonneg (p.pt.1.2 - q.pt.1.2),
        sq_nonneg (p.pt.2 - q.pt.2)]
    have hz : (p.pt.2 - q.pt.2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.pt.1.1 - q.pt.1.1), sq_nonneg (p.pt.1.2 - q.pt.1.2),
        sq_nonneg (p.pt.2 - q.pt.2)]
    have hpt : p.pt = q.pt :=
      Prod.ext (Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx))
        (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy)))
        (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz))
    cases p
    cases q
    simp_all

end LinearVolumeBound
