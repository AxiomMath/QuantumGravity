import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice

/-! The incident spectral cutoff in the physical entrance coordinates. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false

/-- A column supported below twice the incident radius enters the comoving
graph with a uniform price at every fixed order. -/
theorem response_comoving_entrance {c : Constants} {x : Realized c}
    (hJ : ComovingPrice x x.J.symm) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {L R : ℝ}, 1 ≤ R → R ≤ L → ∀ {v : x.H.E},
      (∀ᵐ r ∂x.F.energy.law v, r ≤ 2*R) →
      ComovingGraph x L R m (C * ‖v‖) (x.F.scaling L v) := by
  choose k hk D hD hPrice using hJ
  let K (j : ℕ) := D j * (3 : ℝ)^k j
  let orders := Finset.range (m+1)
  let C := max 1 (∑ j ∈ orders, K j)
  have hK (j : ℕ) : 0 ≤ K j :=
    mul_nonneg (zero_le_one.trans (hD j)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun {L R} hR hRL {v} hv => ?_⟩
  have hR₀ := zero_le_one.trans hR
  refine ⟨mul_nonneg (zero_le_one.trans hC) (norm_nonneg _), fun j hj => ?_⟩
  have hInput (i : ℕ) (hi : i ≤ k j) :
      x.F.energy.graphBound i v (R^i * ((3 : ℝ)^k j * ‖v‖)) := by
    rw [← mul_assoc]
    refine graphOfDomination (powerMeas i) bbOne.1 (graphOne x.F.energy v)
      (mul_nonneg (pow_nonneg hR₀ _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)) ?_
    filter_upwards [hv, positiveAE (QG.Boson.freeOrbit x.F c.quantum).positive v] with r hr hr₀
    have hr₁ : 0 ≤ 1 + r := by positivity
    simp only [powerSymbol, Real.rpow_natCast, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hr₁ _), Pi.one_apply, norm_one, mul_one]
    calc
      _ ≤ (3*R)^i := pow_le_pow_left₀ hr₁ (by linarith only [hr, hR]) i
      _ = R^i * (3 : ℝ)^i := by rw [mul_pow, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi)
        (pow_nonneg hR₀ _)
  have hBound := hPrice j hR hRL (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _) (norm_nonneg v)) hInput
  have hKC : K j ≤ C :=
    (Finset.single_le_sum (fun i _ => hK i) (show j ∈ orders from Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)
  rw [QG.Scalar.Dynamics.Einstein.cutEntry, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply]
  refine bound_enlarge hBound ?_
  calc
    _ = R^j * (K j * ‖v‖) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKC (norm_nonneg _))
      (pow_nonneg hR₀ _)

end QG.Scalar.Fields
