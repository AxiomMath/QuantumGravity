import QG.Scalar.Measurements.Area.Resolvent.OrbitalComparison
import QG.Scalar.Measurements.Area.Synthesis.ProjectionTail
import QG.Scalar.Measurements.Area.ParameterTail

/-! The physical tail beyond the same resolvent window. The order of
the occupation approximation can vary with the requested logarithmic
order. The exponent of the operator price is fixed first. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis
open ScalarModel ScalarModel.Null Canonical.Null Boson Recognition QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open QG.Scalar.Geometry.NativeCoherentAnalytic
open Cone Physical Resolvent

set_option maxHeartbeats 900000

private theorem tail_price {d C E : ℝ} (hd : 1 ≤ d) (hC : 0 < C) (hE : 0 < E) (j : ℕ) :
    let m : ℝ := j+2
    ∃ K ≥ (0 : ℝ), ∀ᶠ L in atTop,
      let Λ := 1 + Real.log L
      let p := 4 * Λ ^ d
      2 * (ENNReal.ofReal ((C * 4 ^ m) * (p ^ (1-m) / (m-1)) +
        2 * Real.exp (-(p / 2))) + ENNReal.ofReal (E * Λ^5 / L)) ≤
          ENNReal.ofReal (K * Λ ^ (-(j:ℤ))) := by
  intro m
  refine ⟨2*(C * 4^m + 2 + E),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),power_log_le zero_lt_one 5 j,
    power_log_le zero_lt_one 0 j] with L hL h₅ h₀
  intro Λ p
  let w := Λ ^ (-(j:ℤ))
  have hLp := zero_lt_one.trans_le hL
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hΛp := zero_lt_one.trans_le hΛ
  have hpow : Λ ≤ Λ ^ d := by
    simpa using Real.rpow_le_rpow_of_exponent_le hΛ hd
  have hp : Λ ≤ p := by unfold p; linarith
  have hp₀ := hΛp.trans_le hp
  have hm : 1 ≤ m-1 := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpay : p^(1-m) / (m-1) ≤ w := by
    calc
      _ ≤ p^(1-m) := div_le_self (by positivity) hm
      _ ≤ p^(-(j:ℝ)) := Real.rpow_le_rpow_of_exponent_le (hΛ.trans hp)
          (by unfold m; linarith)
      _ ≤ Λ^(-(j:ℝ)) := Real.rpow_le_rpow_of_nonpos hΛp hp (by simp)
      _ = w := Real.rpow_neg_natCast Λ j
  have hRate : Λ^5 / L ≤ w := by
    change L^(-(1:ℝ)) * Λ^(5:ℝ) ≤ Λ^(-(j:ℝ)) at h₅
    rw [Real.rpow_neg_one,Real.rpow_neg_natCast,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at h₅
    simpa only [div_eq_inv_mul] using h₅
  have hexp : Real.exp (-(p / 2)) ≤ w := by
    have hi : L⁻¹ ≤ w := by
      simpa only [Real.rpow_neg_one,Real.rpow_zero,mul_one,Real.rpow_neg_natCast] using h₀
    refine le_trans ?_ hi
    rw [← Real.exp_log hLp, ← Real.exp_neg,Real.exp_le_exp]
    have hΛ' : Λ = 1 + Real.log L := rfl
    unfold p
    linarith
  have h₁ : (C * 4^m) * (p^(1-m)/(m-1)) + 2 * Real.exp (-(p/2)) ≤
      (C * 4^m + 2) * w := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hpay (by positivity))
      (mul_le_mul_of_nonneg_left hexp (by norm_num))
  have h₂ : E * Λ^5 / L ≤ E*w := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hRate hE.le
  have hw : 0 ≤ w := by unfold w; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (ENNReal.ofReal_le_ofReal h₁) (ENNReal.ofReal_le_ofReal h₂)) (by simp)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),mul_assoc]

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {I : Band}

/-- Only powers of the single normalized white coordinate of the
joint projection of this admitted letter are required. -/
def WhiteApproximation (w : Field x) (B : FlatInverse e Barriers.modes I)
    (b : WhiteBasis) (S : Set Species) {Y : Profile} (hY : B.Admitted Y) : Prop :=
  ∃ D ≥ (1 : ℝ), ∃ U₀ : ℝ, ∀ L ≥ (1 : ℝ), ∀ U ≥ max U₀ (1 + Real.log L),
    ∀ T ≥ (2 : ℝ), T ≤ U → ∀ k : ℕ, (k : ℝ) ≤ T → ∃ A : Op x.H,
      A ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B S L) ∧
      ‖((sectors x.F).gaussian b).symm (sqRep Gaussian.law
        (fun y => whiteMonomialCoordinate b (projectedAmplitude c hY.1 T)
          (projectedAmplitude_valid c hY.1 T) (max 1 (normAmp (B.test Y))) y ^ k)) - A x.F.o‖ ≤
        Real.exp (-U^2) ∧ Real.log (1 + ‖A‖) ≤ U ^ D

theorem costs_of_whiteApproximation (w : Field x) (B : FlatInverse e Barriers.modes I)
    (B' : FlatInverse e Barriers.modes (enclosureBand I))
    (hB : B.inverse = (markedModeInverse c I).inverse) (a : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary (sectors x.F) b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    {S : Set Species} {Y : Profile} (hS : chosen S Y) (hY : B.Admitted Y)
    (h : WhiteApproximation w B b S hY) :
    MixedCostLower w B S Y ∧ GroundCostUpper w B S Y := by
  obtain ⟨D,hD,U₀,hMono⟩ := h
  let d := 2*D+2+2
  have hd : 1 ≤ d := by dsimp [d]; linarith
  refine markedOrbit_costs w B S a (sectors x.F) b hBoundary hAssigned hB hS hY.1
    (2*I.center) d hd ?_
  intro j
  let m : ℝ := j+2
  have hm : 1 < m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨T₀,_,C,hC,E,hE,hFar⟩ :=
    interval_farTail_of_projected_white_monomials w B B' hB a b hBoundary hAssigned
      S hS hY hD hm hMono
  obtain ⟨K,hK,hRate⟩ := tail_price hd hC hE j
  refine ⟨K,hK,?_⟩
  filter_upwards [hRate,eventually_ge_atTop (1 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop T₀]
    with L hprice hL ht
  intro σ ω hσ hω
  let Λ := 1+Real.log L
  have hΛ : max T₀ (1 + Real.log L) ≤ Λ := max_le (by unfold Λ; linarith) le_rfl
  have hu := hFar L hL Λ hΛ
  have ho : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hv : ‖intervalRead w B L Y x.o‖ = 1 := ((w.W (dilate L (B.test Y))).norm_map _).trans ho
  have hv' : ‖column w B L Y‖ = 1 := ((intervalTransport x L).symm.norm_map _).trans hv
  have hR : 0 < physicalWindowUpperCutoff d L := Real.exp_pos _
  refine (costDensity_tail hv ho hσ hω (intervalTransport x L) hR).trans ?_
  rw [intervalTransport_vacuum a (sectors x.F) b hBoundary hAssigned (zero_lt_one.trans_le hL),
    physicalWindowUpperCutoff,← Real.exp_neg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine hu.trans ?_
  simp only [hv',one_pow,mul_one]
  exact hprice

end QG.Scalar.Measurements.Area.Synthesis
