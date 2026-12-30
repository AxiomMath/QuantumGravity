import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockBlock

/-! Spatial charge conservation for the screened mixed collision. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private hardMomentumEvent hardMomentumEvent_measurable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation
open private hardSpectatorTransferMeasure hardSpectatorSignedDensity
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct
open private hardMixedTransfer hardMixedAverage_integrable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorMixedProduct

variable {B : Set Space3} (hB : MeasurableSet B)

private theorem hardMomentumCut_mixedTranslate {a l : ℕ} (I : Finset (Fin (a+1)))
    (hI : I.Nonempty) (h r : ℝ) (q : Shell l) (u : HardSpectatorL2 a l) :
    hardMomentumCut hB h ((a+1)+l) (hardMixedTranslate (hardMixedTransfer I r q) u) =
      hardMixedTranslate (hardMixedTransfer I r q) (hardMomentumCut hB h ((a+1)+l) u) := by
  let M := hardMomentumEvent_measurable hB h ((a+1)+l)
  let d := hardMixedTransfer I r q
  apply Lp.ext
  filter_upwards [hardModeCut_ae M (hardMixedTranslate d u), hardMixedTranslate_ae d u,
    hardMixedTranslate_ae d (hardModeCut M u),
    (hardMixedShift_preserving d).quasiMeasurePreserving.ae (hardModeCut_ae M u)]
    with p h₁ h₂ h₃ h₄
  change hardModeCut M (hardMixedTranslate d u) p = hardMixedTranslate d (hardModeCut M u) p
  rw [h₁, h₃, Function.comp_apply, h₄]
  have hmem : hardMixedShift d p ∈ hardMomentumEvent h ((a+1)+l) B ↔
      p ∈ hardMomentumEvent h ((a+1)+l) B := by
    change (freeTotal h (hardMixedShift d p).1).2 ∈ B ↔ (freeTotal h p.1).2 ∈ B
    rw [show (freeTotal h (hardMixedShift d p).1).2 = (freeTotal h p.1).2 from
      hardMixedShift_momentum h I hI _ p]
  by_cases hp : p ∈ hardMomentumEvent h ((a+1)+l) B
  · rw [indicator_of_mem hp, indicator_of_mem (hmem.mpr hp)]
    exact h₂
  · simp only [indicator_of_notMem hp, indicator_of_notMem (mt hmem.mp hp)]

/-- The mixed spectator cutoff preserves the full spatial-charge event,
with the compensating displacement borne exclusively by hard active legs. -/
theorem hardMomentumCut_mixedSeparatedProduct {a l : ℕ}
    (I : Finset (Fin (a+1))) (hI : I.Nonempty) (h r : ℝ) (u : HardSpectatorL2 a l) :
    hardMomentumCut hB h ((a+1)+l) (hardMixedSeparatedProduct I r u) =
      hardMixedSeparatedProduct I r (hardMomentumCut hB h ((a+1)+l) u) := by
  let P := hardMomentumCut hB h ((a+1)+l)
  rw [hardMixedSeparatedProduct_apply, hardMixedSeparatedProduct_apply,
    ← P.integral_comp_comm (hardMixedAverage_integrable I r u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change P ((∏ j, hardSpectatorSignedDensity r (q j)) •
      (hardMixedTranslate (hardMixedTransfer I r q) u)) =
        (∏ j, hardSpectatorSignedDensity r (q j)) • (hardMixedTranslate (hardMixedTransfer I r q) (P u))
    rw [map_smul, hardMomentumCut_mixedTranslate hB I hI]

include hB in
/-- The original Fock charge is conserved by the mixed compact
Cartesian block and both signed spectator averages. -/
theorem hardMixedCollisionBlock_momentum {m n l : ℕ} {R C : ℝ} {E : Modes l → ℝ}
    {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
    {H : Hilbert} (c : Constants) (F : Fock H c.hbar) (hE : Measurable E)
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (r : ℝ) (I : Finset (Fin (n+2))) (O : Finset (Fin (m+1)))
    (hI : I.Nonempty) (hO : O.Nonempty) :
    Commute (hardMixedCollisionBlock F r I O (hardSpectatorCartesianRow c hE hR hmK hC hK))
      (F.charge.P (Prod.snd ⁻¹' B)) := by
  let A := hardSpectatorCartesianRow c hE hR hmK hC hK
  let Q := (hardMixedSeparatedProduct O r).comp (A.comp (hardMixedSeparatedProduct I r))
  have hQ (u : HardSpectatorL2 (n+1) l) :
      Q (hardMomentumCut hB c.hbar ((n+2)+l) u) =
        hardMomentumCut hB c.hbar ((m+1)+l) (Q u) := by
    simp only [Q, ContinuousLinearMap.comp_apply]
    rw [← hardMomentumCut_mixedSeparatedProduct hB I hI, hardMomentumCut_cartesianRow,
      hardMomentumCut_mixedSeparatedProduct hB O hO]
  simp only [hardMixedCollisionBlock]
  exact (hardFockCollision_momentum F Q hB hQ).smul_left _

end QG.Scalar.Fields
