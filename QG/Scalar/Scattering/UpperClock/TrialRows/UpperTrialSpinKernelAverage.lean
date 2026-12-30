import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpinRelabel

/-! Finite coefficient averages on the original Cartesian row. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private spectatorIncoming spectatorIncoming_preserving spectatorIncomingLp
  spectatorOutgoing spectatorOutgoing_preserving spectatorPairTotal_measurable
  spectatorEnergy_measurable spectatorCoefficient_measurable spectatorCoefficient_bound
  spectatorPairTotal spectatorEnergy spectatorCoefficient from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private directColumn_integrable_rows directIntegrand from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

include hE hR hmK hC hK in
private theorem spatialTrialActiveSpinIntegrand_integrable (u : TrialActiveSpinL2 τ (n+2))
    (d : Spins (m+1)) (j : Spins (n+2)) :
    ∀ᵐ y : (S × Space3) × Shell m ∂(τ.prod (trialSpatialMeasure c)).prod volume,
      Integrable (fun z : Shell n × Space3 =>
        K d j (atSpatial c y.1.2 y.2, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) *
          u (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) j)
        ((volume : Measure (Shell n)).prod (volume : Measure Space3)) := by
  let co := trialSpinComponentEquiv (I := Spins (n+2)) (τ.prod (volume : Measure (Shell (n+2))))
  let w := spectatorIncomingLp c τ (co u j)
  have hi := directColumn_integrable_rows (τ.prod (trialSpatialMeasure c))
    (volume : Measure (Shell n)) (volume : Measure (Shell m)) (spectatorPairTotal_measurable c)
    (spectatorEnergy_measurable (n := n) hE) (spectatorCoefficient_measurable c (hmK d j))
    (spectatorCoefficient_bound c τ hR (hmK d j) (hC d j) (hK d j)) 0 w
  let he := spectatorIncoming_preserving c τ (n := n)
  have hw := (Lp.coeFn_compMeasurePreserving (co u j) he).trans
    (he.quasiMeasurePreserving.ae (trialSpinComponentEquiv_ae_eq _ u j))
  have hf := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae (ae_ae_of_ae_prod hw)
  filter_upwards [hi, hf] with y hy hyv
  apply hy.congr
  filter_upwards [hyv] with z hz
  change w (y.1,z) = u (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) j at hz
  simp only [directIntegrand, zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul,
    spectatorCoefficient, spatialTrialCoefficient, hz]

variable {A : Type*} [Fintype A]

/-- Uniform normalized average over the finite coefficient list. -/
def trialSpinKernelAverage {o i : ℕ}
    (L : A → Spins o → Spins i → Shell o × Shell i → ℂ) : Spins o → Spins i → Shell o × Shell i → ℂ :=
  fun d e z => (Fintype.card A : ℂ)⁻¹ * ∑ a, L a d e z

variable (L : A → Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ)
variable (hmL : ∀ a d e, Measurable (L a d e)) (hCL : ∀ a d e z, ‖L a d e z‖ ≤ C)
variable (hL : ∀ a d e {z}, L a d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

include hmL in
theorem trialSpinKernelAverage_measurable (d e) : Measurable (trialSpinKernelAverage L d e) :=
  (Finset.measurable_sum _ fun a _ => hmL a d e).const_mul _

include hCL in
theorem trialSpinKernelAverage_norm_le [Nonempty A] (d e z) : ‖trialSpinKernelAverage L d e z‖ ≤ C := by
  let a : ℝ := Fintype.card A
  have ha : 0 < a := by
    change 0 < (Fintype.card A : ℝ)
    exact_mod_cast Fintype.card_pos (α := A)
  change ‖((a : ℂ)⁻¹) * ∑ j, L j d e z‖ ≤ C
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ a⁻¹ * ∑ _ : A, C := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hCL j d e z)) (inv_nonneg.mpr ha.le)
    _ = C := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

include hL in
theorem trialSpinKernelAverage_support (d e) {z}
    (hz : trialSpinKernelAverage L d e z ≠ 0) : (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) := by
  classical
  by_contra h
  have hzero (a : A) : L a d e z = 0 := by
    by_contra ha
    exact h (hL a d e ha)
  exact hz (by simp [trialSpinKernelAverage, hzero])

/-- Averaging the literal kernel at zero time commutes with the measured
spin row, including the original fibre integral and finite spin sum. -/
theorem spatialTrialActiveSpinRow_kernelAverage [Nonempty A] (u : TrialActiveSpinL2 τ (n+2)) :
    spatialTrialActiveSpinRow c τ hE hR (trialSpinKernelAverage_measurable L hmL)
      (trialSpinKernelAverage_norm_le L hCL) (trialSpinKernelAverage_support L hL) 0 u =
      (Fintype.card A : ℂ)⁻¹ • ∑ a, spatialTrialActiveSpinRow c τ hE hR (hmL a) (hCL a) (hL a) 0 u := by
  let ρ := (τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))
  let μ := (volume : Measure (Shell n)).prod (volume : Measure Space3)
  let e := spectatorOutgoing c (S := S) (m := m)
  let a : ℂ := (Fintype.card A : ℂ)⁻¹
  let W (j : A) := spatialTrialActiveSpinRow c τ hE hR (hmL j) (hCL j) (hL j) 0 u
  let hmV := trialSpinKernelAverage_measurable L hmL
  let hCV := trialSpinKernelAverage_norm_le L hCL
  let hV := trialSpinKernelAverage_support L hL
  let V := spatialTrialActiveSpinRow c τ hE hR hmV hCV hV 0 u
  let f (b : A) (d : Spins (m+1)) (j : Spins (n+2)) (y : (S × Space3) × Shell m)
      (z : Shell n × Space3) := L b d j (atSpatial c y.1.2 y.2, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) *
        u (y.1.1,atSpatial c y.1.2 (Fin.snoc z.1 z.2)) j
  have he := spectatorOutgoing_preserving c τ (m := m)
  have hI : ∀ᵐ y ∂ρ, ∀ b d j, Integrable (f b d j y) μ :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun d => ae_all_iff.mpr fun j =>
      spatialTrialActiveSpinIntegrand_integrable c τ hE hR (hmL b) (hCL b) (hL b) u d j
  have hRows := ae_all_iff.mpr fun b => ae_all_iff.mpr
    (spatialTrialActiveSpinRow_ae_eq c τ hE hR (hmL b) (hCL b) (hL b) 0 u)
  have hAvg := ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmV hCV hV 0 u)
  have hSum := he.quasiMeasurePreserving.ae ((Lp.coeFn_smul a (∑ b, W b)).trans
    ((Lp.coeFn_fun_finsetSum Finset.univ W).mono fun _ h => congrArg (a • ·) h))
  have hEq : ∀ᵐ y ∂ρ, V (e y) = (a • ∑ b, W b) (e y) := by
    filter_upwards [hI, hRows, hAvg, hSum] with y hyI hyRows hyAvg hySum
    ext d
    rw [hySum]
    change V (e y) d = (EuclideanSpace.proj d) (a • ∑ b, W b (e y))
    rw [map_smul, _root_.map_sum]
    change V (y.1.1,atSpatial c y.1.2 y.2) d = a * ∑ b, W b (y.1.1,atSpatial c y.1.2 y.2) d
    rw [hyAvg d]
    simp_rw [W, hyRows, zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul]
    simp only [trialSpinKernelAverage, mul_assoc, Finset.sum_mul, integral_const_mul]
    change (∑ j, a * ∫ z, ∑ b, f b d j y z ∂μ) = a * ∑ b, ∑ j, ∫ z, f b d j y z ∂μ
    calc
      _ = a * ∑ j, ∑ b, ∫ z, f b d j y z ∂μ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => congrArg (a * ·)
          (integral_finsetSum _ fun b _ => hyI b d j)
      _ = _ := by rw [Finset.sum_comm]
  apply Lp.ext
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae hEq] with y hy
  simpa only [e.apply_symm_apply] using hy

end QG.Scalar.Scattering
