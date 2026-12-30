import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Phase-shifted cosine orthogonality on a reciprocal lattice rectangle. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A cosine at the reciprocal lattice mode `i` with phase `φ`. -/
def stationAngularPhase (h p : ℝ) (i : ℕ × ℕ) (φ x y : ℝ) :=
  Real.cos (h*(i.1:ℝ)*x + p*(i.2:ℝ)*y + φ)

private theorem integral_cos_lattice_period {q : ℝ} (hq : 0 < q)
    (n : ℤ) (θ u : ℝ) :
    (∫ x in u..(u+2*Real.pi/q), Real.cos (θ + q*(n:ℝ)*x)) =
      if n = 0 then (2*Real.pi/q) * Real.cos θ else 0 := by
  by_cases hn : n = 0
  · simp [hn, intervalIntegral.integral_const, smul_eq_mul]
  · have hSlope : q*(n:ℝ) ≠ 0 := mul_ne_zero hq.ne' (Int.cast_ne_zero.mpr hn)
    rw [ite_eq_right hn]
    simp only [add_comm θ]
    rw [intervalIntegral.integral_comp_mul_add Real.cos hSlope, integral_cos]
    have hEnd : q*(n:ℝ)*(u+2*Real.pi/q)+θ = (q*(n:ℝ)*u+θ) + (n:ℝ)*(2*Real.pi) := by
      field_simp [hq.ne']
      ring
    rw [hEnd, Real.sin_add_int_mul_two_pi, sub_self, smul_zero]

private theorem integral_cos_lattice_rectangle {h p : ℝ} (hh : 0 < h) (hp : 0 < p)
    (m n : ℤ) (θ u v : ℝ) :
    (∫ x in u..(u+2*Real.pi/h), ∫ y in v..(v+2*Real.pi/p),
      Real.cos (θ + h*(m:ℝ)*x + p*(n:ℝ)*y)) =
      if m = 0 ∧ n = 0 then (2*Real.pi/h) * (2*Real.pi/p) * Real.cos θ else 0 := by
  simp_rw [integral_cos_lattice_period hp n]
  by_cases hn : n = 0
  · simp only [hn, ite_true, and_true, intervalIntegral.integral_const_mul]
    rw [integral_cos_lattice_period hh m]
    split <;> ring
  · simp [hn]

/-- The cosine Gram integral over the rectangle with side lengths `2π/h` and `2π/p`.
Positive second indices ensure that the sum mode has zero integral. -/
theorem stationAngularPeriod {h p : ℝ} (hh : 0 < h) (hp : 0 < p)
    (i j : ℕ × ℕ) (hi : 0 < i.2) (hj : 0 < j.2) (φ ψ u v : ℝ) :
    (∫ x in u..(u+2*Real.pi/h), ∫ y in v..(v+2*Real.pi/p),
      stationAngularPhase h p i φ x y * stationAngularPhase h p j ψ x y) =
      if i = j then 2*Real.pi^2/(h*p) * Real.cos (φ-ψ) else 0 := by
  let m : ℤ := (i.1 : ℤ) - j.1
  let n : ℤ := (i.2 : ℤ) - j.2
  let a : ℤ := (i.1 : ℤ) + j.1
  let b : ℤ := (i.2 : ℤ) + j.2
  let f (x y : ℝ) := Real.cos (φ-ψ + h*(m:ℝ)*x + p*(n:ℝ)*y)
  let g (x y : ℝ) := Real.cos (φ+ψ + h*(a:ℝ)*x + p*(b:ℝ)*y)
  have hB : b ≠ 0 := by
    have hi' : (0 : ℤ) < i.2 := by exact_mod_cast hi
    have hj' : (0 : ℤ) < j.2 := by exact_mod_cast hj
    exact (add_pos hi' hj').ne'
  have hProduct (x y : ℝ) :
      stationAngularPhase h p i φ x y * stationAngularPhase h p j ψ x y =
        (1/2) * (f x y + g x y) := by
    dsimp only [stationAngularPhase, f, g, m, n, a, b]
    push_cast
    let s := h*(i.1:ℝ)*x + p*(i.2:ℝ)*y + φ
    let t := h*(j.1:ℝ)*x + p*(j.2:ℝ)*y + ψ
    have hSub : φ-ψ + h*((i.1:ℝ) - j.1)*x + p*((i.2:ℝ) - j.2)*y = s - t := by
      dsimp only [s, t]
      ring
    have hAdd : φ+ψ + h*((i.1:ℝ) + j.1)*x + p*((i.2:ℝ) + j.2)*y = s + t := by
      dsimp only [s, t]
      ring
    rw [hSub, hAdd]
    linarith only [Real.two_mul_cos_mul_cos s t]
  have hInner (x : ℝ) :
      (∫ y in v..(v+2*Real.pi/p), stationAngularPhase h p i φ x y *
        stationAngularPhase h p j ψ x y) = (1/2) * ∫ y in v..(v+2*Real.pi/p), f x y := by
    have hf : Continuous (f x) := by dsimp [f]; fun_prop
    have hg : Continuous (g x) := by dsimp [g]; fun_prop
    have hgIntegral : (∫ y in v..(v+2*Real.pi/p), g x y) = 0 := by
      dsimp only [g]
      rw [integral_cos_lattice_period hp b, ite_eq_right hB]
    simp_rw [hProduct x, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (hf.intervalIntegrable v _) (hg.intervalIntegrable v _),
      hgIntegral, add_zero]
  simp_rw [hInner, intervalIntegral.integral_const_mul]
  dsimp only [f]
  rw [integral_cos_lattice_rectangle hh hp m n]
  have hModes : (m = 0 ∧ n = 0) ↔ i = j := by
    constructor
    · rintro ⟨hm, hn⟩
      have hFirst : (i.1:ℤ) = j.1 := sub_eq_zero.mp hm
      have hSecond : (i.2:ℤ) = j.2 := sub_eq_zero.mp hn
      exact Prod.ext (by exact_mod_cast hFirst) (by exact_mod_cast hSecond)
    · rintro rfl
      simp [m, n]
  simp only [hModes]
  split
  · field_simp [hh.ne', hp.ne']
  · ring


end QG.Scalar.Measurements.Stations
