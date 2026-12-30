import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyClosure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Iteration of an exact first graph identity and its error prices on
one fixed physical spectrum. -/

noncomputable section

open Filter MeasureTheory QG.Boson QG.ScalarModel QG.Recognition QG.Spectral
open private cappedJointWeight_measurable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyClosure

namespace QG.Scalar.Laboratory

/-- If the first conjugation error loses one power at each successive
order, iterate its graph identity on the original maximal domains.
Every occurrence of the implementing unitary is the supplied `U`. -/
theorem oneDatePowerTransfer_of_firstGraph {H : Hilbert} {A : Spectrum H}
    (hA : A.nonnegative) (U : Unitary H H) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hFirst : ∀ (j : ℕ) (v a w : H.E), Graph (A.power 1) v a → Graph (A.power j) a w →
      ∃ e, Graph (A.power 1) (U v) (U (a+e)) ∧ A.graphBound j e (C j * ‖w‖)) :
    ∀ (m : ℕ) (v w : H.E), Graph (A.power m) v w →
      A.graphBound m (U v) ((∏ j ∈ Finset.range m, (1 + C j)) * ‖w‖) := by
  intro m
  induction m with
  | zero =>
    intro v w hw
    simp only [Nat.cast_zero] at hw ⊢
    have h := (powerZero A v w).mp hw
    subst w
    exact ⟨U v, (powerZero A _ _).mpr rfl, by simp only [Finset.range_zero,
      Finset.prod_empty, one_mul, U.norm_map, le_refl]⟩
  | succ m ih =>
    intro v w hw
    have hCast : (↑(m+1 : ℕ) : ℝ) = 1 + (m : ℝ) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
    rw [hCast] at hw
    obtain ⟨a, ha, haw⟩ := (powerAdd hA 1 (Nat.cast_nonneg m) v w).mp hw
    obtain ⟨e, hUa, w', hw', hW'⟩ := hFirst m v a w ha haw
    have hSum : Graph (A.power m) (a+e) (w+w') := graphMem.mpr
      ((A.power m).graph.add_mem (graphMem.mp haw) (graphMem.mp hw'))
    obtain ⟨z, hz, hZ⟩ := ih (a+e) (w+w') hSum
    refine ⟨z, ?_, ?_⟩
    · rw [hCast]
      exact (powerProduct hA hUa (m : ℝ) z).mp hz
    · have hNonneg : 0 ≤ ∏ j ∈ Finset.range m, (1 + C j) :=
        Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (hC j)
      have hPrice : ‖w+w'‖ ≤ (1 + C m) * ‖w‖ := by
        refine ((norm_add_le w w').trans (add_le_add_right hW' ‖w‖)).trans_eq ?_
        rw [add_mul, one_mul]
      rw [Finset.prod_range_succ, mul_assoc]
      exact hZ.trans (mul_le_mul_of_nonneg_left hPrice hNonneg)

private theorem cappedJointSpectrum_positive {H : Hilbert} (S : Sectors H) {h D : ℝ}
    (hh : 0 ≤ h) (hD : 1 ≤ D) : (oneDateCappedJointSpectrum S h D).nonnegative := by
  apply (positiveIff _).mpr
  intro v
  apply S.ext
  intro n
  let F := faceStepEnergyShell _ (cappedJointWeight_measurable h D)
  change S.wave n ((F.spectral S).bounded negativeTest v) =ᵐ[volume] S.wave n 0
  filter_upwards [F.spectral_bounded S negativeBB n v, QG.Scalar.Fields.wave_zero S n] with k hk hz
  have hNonneg : 0 ≤ F.value n k := by
    change 0 ≤ ∑ j : Fin n, min D (1 + h * ‖k j‖)
    exact Finset.sum_nonneg fun j _ => le_min (zero_le_one.trans hD) (by positivity)
  change S.wave n ((F.spectral S).bounded negativeTest v) k = S.wave n (0 : H.E) k
  rw [hk, hz, (negativeZero _).mpr hNonneg, zero_smul]
  rfl

/-- At an integer order the exact capped first graph identity and its
error estimates suffice for the uncapped graph. The finite product of
prices is independent of the cap. -/
theorem oneDateCappedJointSpectrum_transfer_of_firstGraph {H : Hilbert} (S : Sectors H)
    {h : ℝ} (hh : 0 ≤ h) (U : Unitary H H) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hFirst : ∀ D ≥ (1 : ℝ), let A := oneDateCappedJointSpectrum S h D
      ∀ (j : ℕ) (v a w : H.E), Graph (A.power 1) v a → Graph (A.power j) a w →
      ∃ e, Graph (A.power 1) (U v) (U (a+e)) ∧ A.graphBound j e (C j * ‖w‖))
    (m : ℕ) : let E := S.jointEnergy h 1
    ∀ v w, Graph (E.power m) v w → E.graphBound m (U v) ((∏ j ∈ Finset.range m, (1 + C j)) * ‖w‖) := by
  apply oneDateCappedJointSpectrum_transfer S hh U (Nat.cast_nonneg m) m
    (Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (hC j))
  intro D hD
  exact oneDatePowerTransfer_of_firstGraph (cappedJointSpectrum_positive S hh hD) U C hC
    (hFirst D hD) m


end QG.Scalar.Laboratory
