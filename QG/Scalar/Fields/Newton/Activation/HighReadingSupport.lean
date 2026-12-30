import QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
import QG.Scalar.Fields.Newton.Activation.HighExteriorRead

/-! Bounded support and free-energy splits for the physical readings. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay
open private trialOrderedSubtractionFilter from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements

open private trialEdge_bandScale trialUpperEdge_b_pos from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLowerEdgeProfiles

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000

private theorem norm_le_of_omega_le (c : Constants) {r C : ℝ} (hr : 0 < r)
    {k : Space3} (hk : omega c r k ≤ C) : ‖k‖ ≤ C / (r * c.length) := by
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  apply (le_div_iff₀ (mul_pos hr hLength)).mpr
  rw [mul_comm ‖k‖, mul_assoc]
  exact hk

/-- The selected and reserve filters both bound the momenta seen by
the ordered leg. -/
theorem high_ordered_support (c : Constants) (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    {q r h : ℝ} (hr : 0 < r) (hh : 0 < h) (i : Fin 5) :
    ∃ M : ℝ, ∀ k, newtonOrderedLeg c F j q r h i k ≠ 0 → ‖k‖ ≤ M := by
  let C := max (bandScale j^16) (3*h/4)
  refine ⟨C / (r * c.length), fun k hk => norm_le_of_omega_le c hr ?_⟩
  by_contra! hLarge
  have hTheta : trialThetaAtLowerEdge F j q (omega c r k) = 0 := by
    have hUpper := (le_max_left (bandScale j^16) (3*h/4)).trans_lt hLarge
    have hBand : 1 ≤ bandScale j^16 := one_le_pow₀ (trialEdge_bandScale hj).le
    have hLog := Real.log_le_log (zero_lt_one.trans_le hBand) hUpper.le
    rw [Real.log_pow] at hLog
    norm_num at hLog
    have hTurn : 1 ≤ (Real.log (omega c r k) - 8 * Real.log (bandScale j)) /
        (8 * Real.log (bandScale j)) :=
      (le_div_iff₀ (trialUpperEdge_b_pos hj)).mpr (by linarith)
    rw [trialThetaAtLowerEdge, trialUpperEdge, max_eq_right (hBand.trans hUpper.le),
      F.turnUpper _ hTurn, Real.cos_pi_div_two, mul_zero]
  have hReserve : trialOrderedSubtractionFilter h (omega c r k) = 0 := by
    have hUpper := (le_max_right (bandScale j^16) (3*h/4)).trans_lt hLarge
    have hArg : 3 - 4 * omega c r k / h ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ hh).mpr (by linarith only [hUpper]))
    rw [trialOrderedSubtractionFilter, Real.smoothTransition.zero_of_nonpos hArg, mul_zero]
  apply hk
  fin_cases i <;> simp [newtonOrderedLeg, hTheta, hReserve]

/-- Each activation coordinate in the exterior reading has bounded support
in the laboratory momentum. -/
theorem high_exterior_support {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ d.windows.stage (scale i)) (p : Fin 7) :
    ∃ M : ℝ, ∀ k, highExteriorReadLeg d F i p.succ k ≠ 0 → ‖k‖ ≤ M := by
  let r := scale i
  let j := d.windows.stage r
  let C := max (j:ℝ) (2 * bandScale j^16)
  have hr : 0 < r := by unfold r scale; positivity
  refine ⟨C / (r * c.length), fun k hk => norm_le_of_omega_le c hr ?_⟩
  by_contra! hLarge
  have hTheta : theta F j (omega c r k) = 0 := by
    by_contra hn
    have hUpper := (trialTheta_support F hj
      (subset_tsupport _ (Function.mem_support.mpr hn))).2
    have hBound : bandScale j^16 ≤ C := (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 2)).trans (le_max_right ..)
    exact hLarge.not_ge (hUpper.trans hBound)
  have hLambda : F.lambda j (omega c r k) = 0 := by
    by_contra hn
    exact hLarge.not_ge ((F.lambdaSupport j hj
      (subset_tsupport _ (Function.mem_support.mpr hn))).2.le.trans (le_max_left ..))
  have hPrime : trialOrderedExteriorTaper d.windows i (omega c r k) = 0 := by
    change trialPrimeTheta j (omega c r k) = 0
    by_contra hn
    exact hLarge.not_ge ((trialPrimeTheta_support j
      (subset_tsupport _ (Function.mem_support.mpr hn))).2.le.trans (le_max_right ..))
  apply hk
  change newtonActivationLeg c F j r (trialOrderedExteriorTaper d.windows i) p k = 0
  fin_cases p <;> simp [newtonActivationLeg, hTheta, hLambda, hPrime]

/-- Pulling a reading to the displaced coordinates multiplies its
upper support radius by the scale. -/
theorem high_pulled_support {L r : ℝ} (hL : 0 < L) (_hr : 0 < r)
    {w : Space3 → ℝ} (hw : ∃ M : ℝ, ∀ k, w k ≠ 0 → ‖k‖ ≤ M) :
    ∃ M : ℝ, ∀ k, newtonPulledWeight L r w k ≠ 0 → ‖k‖ ≤ M := by
  obtain ⟨M, hM⟩ := hw
  refine ⟨L*M, fun k hk => ?_⟩
  have hn : w (L⁻¹ • k) ≠ 0 := fun hz => hk (by simp [newtonPulledWeight, hz])
  have hBound := hM _ hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hBound
  calc
    ‖k‖ = L * (L⁻¹ * ‖k‖) := by rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound hL.le

/-- The first exterior coordinate is the pulled free-energy weight. The
seven activation coordinates have bounded support. -/
theorem high_exterior_split {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ d.windows.stage (scale i)) {L : ℝ} (hL : 0 < L) :
    let w := highExteriorReadLeg d F i
    ∃ ρ : Fin 8 → ℝ, ∀ j,
      (ρ j = 0 ∧ ∃ M : ℝ, ∀ k, newtonPulledWeight L (scale i) (w j) k ≠ 0 → ‖k‖ ≤ M) ∨
      (∀ k, newtonPulledWeight L (scale i) (w j) k = ρ j * (c.hbar * ‖k‖)) := by
  intro w
  have hr : 0 < scale i := by unfold scale; positivity
  refine ⟨Fin.cases (L / scale i) (fun _ => 0), fun j => Fin.cases ?_ (fun p => ?_) j⟩
  · right
    intro k
    change newtonPulledWeight L (scale i) (fun k => c.hbar * ‖k‖) k =
      L / scale i * (c.hbar * ‖k‖)
    rw [newtonPulledWeight, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    field_simp
  · exact Or.inl ⟨rfl, high_pulled_support hL hr (high_exterior_support d F i hj p)⟩

/-- All five ordered coordinates have bounded support after pulling, for
every lower-edge parameter. -/
theorem high_ordered_split (c : Constants) (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    (q : ℝ) {L r h : ℝ} (hL : 0 < L) (hr : 0 < r) (hh : 0 < h) :
    let w := newtonOrderedLeg c F j q r h
    ∃ ρ : Fin 5 → ℝ, ∀ i,
      (ρ i = 0 ∧ ∃ M : ℝ, ∀ k, newtonPulledWeight L r (w i) k ≠ 0 → ‖k‖ ≤ M) ∨
      (∀ k, newtonPulledWeight L r (w i) k = ρ i * (c.hbar * ‖k‖)) := by
  intro w
  exact ⟨fun _ => 0, fun i => Or.inl ⟨rfl, high_pulled_support hL hr
    (high_ordered_support c F hj hr hh i)⟩⟩

end QG.Scalar.Fields
