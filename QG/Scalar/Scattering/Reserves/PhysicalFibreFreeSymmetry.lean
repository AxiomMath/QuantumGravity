import QG.Scalar.Integration.SlowRows.RegisteredUpperFit
import QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry

/-! Equivariance of the actual free fitted count-cell decision. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering

open RadialDelay UpperClock CellRegion
open QG.Scalar.Integration (upperCountClass)
open QG.Scalar.Binding
open private smallLegCount countClass countClass_measurable countClass_perm
  from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fittedEnergy_rotate fittedLegEnergy_rotate shellSetProjection_rotations
  shellSetProjection_sign shellSetProjection_mate from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry

private theorem shellMask_spatiallyEquivariant {c : Constants} (x : Realized c)
    (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    (hR : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n (k : Shell n), R ∘ k ∈ S n ↔ k ∈ S n) :
    CellFrame.spatiallyEquivariant x (shellSetProjection x S hS hσ) :=
  ⟨fun _ h => shellSetProjection_charge x S hS hσ (measurable_snd h),
    fun L hL => shellSetProjection_rotations S hS hσ L hL
      (hR (vacancyLorentzRotation L hL).val.symm),
    shellSetProjection_sign S hS hσ,
    shellSetProjection_mate S hS hσ (hR (LinearIsometryEquiv.neg ℝ))⟩

/-- The number of small legs is invariant under a common spatial isometry. -/
theorem upperCountClass_spatiallyEquivariant {c : Constants} (x : Realized c) {M : UpperMesh}
    (C : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ) :
    CellFrame.spatiallyEquivariant x (upperCountClass x C j m) := by
  apply shellMask_spatiallyEquivariant
  intro R n k
  have hCount : smallLegCount c (C.d j) (R ∘ k) = smallLegCount c (C.d j) k := by
    simp only [smallLegCount, Function.comp_apply, fittedLegEnergy_rotate]
  cases m <;> simp only [countClass, mem_ofPred_eq, hCount]

/-- The unrounded energy cell acts by the shell indicator of its energy interval. -/
theorem cellProjection_spatiallyEquivariant {c : Constants} (x : Realized c) (M : UpperMesh)
    (j : ℕ) : CellFrame.spatiallyEquivariant x (cellProjection x M j) := by
  let S (n : ℕ) : Set (Shell n) := {k | energy c k ∈ M.cell j}
  have hS (n : ℕ) : MeasurableSet (S n) := energy_measurable c n measurableSet_Ico
  have hσ (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : k ∘ σ ∈ S n ↔ k ∈ S n := by
    change energy c (k ∘ σ) ∈ M.cell j ↔ energy c k ∈ M.cell j
    simp only [energy, Boson.freeTotal_time, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => c.hbar * ‖k i‖)]
  have hCell : cellProjection x M j = shellSetProjection x S hS hσ := by
    change x.F.energy.P (cellEvent c M j) = _
    rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.particles _ (measurable_fst (cellEvent_measurable c M j)) n v,
      shellSetProjection_wave x S hS hσ n v] with k hCharge hShell
    exact hCharge.trans hShell.symm
  rw [hCell]
  apply shellMask_spatiallyEquivariant
  intro R n k
  change energy c (R ∘ k) ∈ M.cell j ↔ energy c k ∈ M.cell j
  rw [fittedEnergy_rotate]

private theorem fittedSpatialEquivariance_mul {c : Constants} {x : Realized c} {S T : Op x.H}
    (hS : CellFrame.spatiallyEquivariant x S) (hT : CellFrame.spatiallyEquivariant x T) :
    CellFrame.spatiallyEquivariant x (S * T) :=
  ⟨fun B hB => (hS.1 B hB).mul_left (hT.1 B hB),
    fun L hL => (hS.2.1 L hL).mul_left (hT.2.1 L hL),
    hS.2.2.1.mul_left hT.2.2.1,
    fun v => (congrArg S (hT.2.2.2 v)).trans (hS.2.2.2 (T v))⟩

/-- The fitted carrier and the count class preserve the spatial symmetries
of the cell projection they cut. -/
theorem fittedCountCell_spatiallyEquivariant {c : Constants} {x : Realized c} {M : UpperMesh}
    {ϑ : LogMass.Cutoff} (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (j : ℕ) (m : Option ℕ) (U : Op x.H) (hU : CellFrame.spatiallyEquivariant x U) :
    CellFrame.spatiallyEquivariant x
      (fittedProjection d V A * upperCountClass x V.blocks j m * U) :=
  fittedSpatialEquivariance_mul
    (fittedSpatialEquivariance_mul (fittedProjection_equivariant d V A)
      (upperCountClass_spatiallyEquivariant x V.blocks j m)) hU

theorem fittedFreeCountCell_spatiallyEquivariant {c : Constants} {x : Realized c} {M : UpperMesh}
    {ϑ : LogMass.Cutoff} (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (j : ℕ) (m : Option ℕ) :
    CellFrame.spatiallyEquivariant x
      (fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j) :=
  fittedCountCell_spatiallyEquivariant d V A j m _ (cellProjection_spatiallyEquivariant x M j)

end QG.Scalar.Scattering
