import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel

/-! Expansion of the commuting cubic into its original incoming and outgoing slots. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Fields
open ScalarModel Boson

private theorem commutingBranch_valid (o : Bool) {f : Amp} (hf : Amplitude f) :
    Amplitude (responseCalibrationCommutingBranch o f) := by
  cases o
  · exact amplitude_smul _ (rotate_valid hf)
  · exact amplitude_smul _ (mate_valid (rotate_valid hf))

/-- On the measured plane with two large annuli and one small annulus, the cubic on the
commuting projection is the sum of its eight polarizations. Each plane integral is
absolutely convergent. -/
theorem responseCalibration_cubicValue_commuting_expansion
    (c : Constants) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (j : ℕ) {ρ μ : ℝ → ℝ} (hρm : Measurable ρ) (hμm : Measurable μ)
    (hρ : ∀ x, |ρ x| ≤ 1) (hμ : ∀ x, |μ x| ≤ 1) (s : Fin 3 → ℝ)
    (h₀ : L ≤ s 0) (h₀H : 2 * s 0 ≤ H) (h₁ : L ≤ s 1) (h₁H : 2 * s 1 ≤ H)
    (h₂ : 0 < s 2) (h₂H : s 2 ≤ H) {f g h : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    responseCalibrationCubicValue c j ρ μ s (((Real.sqrt 2 : ℂ)⁻¹) • shiftAmp f)
      (((Real.sqrt 2 : ℂ)⁻¹) • shiftAmp g) (((Real.sqrt 2 : ℂ)⁻¹) • shiftAmp h) =
      ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, responseCalibrationCubicValue c j ρ μ s
        (responseCalibrationCommutingBranch u f) (responseCalibrationCommutingBranch v g)
        (responseCalibrationCommutingBranch w h) := by
  let F := responseCalibrationCommutingBranch
  let A := responseCalibrationAnnularCubic c j ρ μ s
  let G (a : Spins 3) (u v w : Bool) := spinTriple (a 0) (a 1) (a 2)
    (fun k => A k a) (F u f) (F v g) (F w h)
  obtain ⟨_, _, hbound⟩ := responseCalibration_cubicValue_bound c hL hH
  have hG (a : Spins 3) (u v w : Bool) : Integrable (G a u v w) volume :=
    (hbound j ρ μ hρm hμm hρ hμ s h₀ h₀H h₁ h₁H h₂ h₂H (F u f) (F v g) (F w h)
      (commutingBranch_valid u hf) (commutingBranch_valid v hg) (commutingBranch_valid w hh)).1 a
  have hPoint (a : Spins 3) (p : Space3 × Space3) :
      spinTriple (a 0) (a 1) (a 2) (fun k => A k a)
        (F false f + F true f) (F false g + F true g) (F false h + F true h) p =
        ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, G a u v w p := by
    simp only [Fintype.sum_bool, G, spinTriple, Pi.add_apply]
    ring
  have hIntegral (a : Spins 3) :
      (∫ p : Space3 × Space3, ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, G a u v w p) =
        ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, ∫ p, G a u v w p := by
    rw [integral_finsetSum _ (fun u _ =>
      integrable_finsetSum _ fun v _ => integrable_finsetSum _ fun w _ => hG a u v w)]
    simp_rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ fun w _ => hG a _ v w),
      integral_finsetSum _ (fun w _ => hG a _ _ w)]
  simp only [← responseCalibration_commutingBranch_sum, responseCalibrationCubicValue]
  change (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => A k a)
    (F false f + F true f) (F false g + F true g) (F false h + F true h) p) =
    ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, ∑ a : Spins 3, ∫ p, G a u v w p
  simp_rw [hPoint, hIntegral]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]

end QG.Scalar.Fields
