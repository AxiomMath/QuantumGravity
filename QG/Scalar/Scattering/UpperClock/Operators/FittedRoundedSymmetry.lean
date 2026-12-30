import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetryCore
import QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry
import QG.Scalar.Scattering.Reserves.PhysicalAxialAction
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open CellRegion RadialDelay UpperClock
open private fittedEnergy_rotate fittedLegEnergy_rotate fittedWeightedEnergy_rotate
  fittedVectorV_rotate from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

variable {c : Constants} {x : Realized c}

private theorem chargeEvent_equivariant (B : Set Four) (hB : MeasurableSet B)
    (hR : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n (k : Shell n),
      freeTotal c.hbar (R ∘ k) ∈ B ↔ freeTotal c.hbar k ∈ B) :
    CellFrame.spatiallyEquivariant x (x.F.charge.P B) := by
  let S (n : ℕ) : Set (Shell n) := freeTotal c.hbar ⁻¹' B
  have hS (n : ℕ) : MeasurableSet (S n) := by
    apply hB.preimage
    unfold freeTotal
    fun_prop
  have hσ (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : k ∘ σ ∈ S n ↔ k ∈ S n := by
    change freeTotal c.hbar (k ∘ σ) ∈ B ↔ freeTotal c.hbar k ∈ B
    simp only [freeTotal, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun j => c.hbar • (‖k j‖, k j))]
  have hEq : x.F.charge.P B = shellSetProjection x S hS hσ := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.particles B hB n v, shellSetProjection_wave x S hS hσ n v]
      with k hFree hShell
    exact hFree.trans hShell.symm
  rw [hEq]
  exact shellMask_spatiallyEquivariant x S hS hσ hR

private theorem energyEvent_equivariant (U : Set ℝ) (hU : MeasurableSet U) :
    CellFrame.spatiallyEquivariant x (x.F.energy.P U) := by
  rw [x.F.totalEnergy U hU]
  apply chargeEvent_equivariant _ (measurable_fst hU)
  intro R n k
  change (freeTotal c.hbar (R ∘ k)).1 ∈ U ↔ (freeTotal c.hbar k).1 ∈ U
  simp only [Boson.freeTotal_time, Function.comp_apply, R.norm_map]

private theorem radialEvent_equivariant (p : ℝ) :
    CellFrame.spatiallyEquivariant x (coarseSpatialCut x p) := by
  unfold coarseSpatialCut
  apply chargeEvent_equivariant _ (measurableSet_lt measurable_snd.norm measurable_const)
  intro R n k
  change ‖(freeTotal c.hbar (R ∘ k)).2‖ < p ↔ ‖(freeTotal c.hbar k).2‖ < p
  have h : (freeTotal c.hbar (R ∘ k)).2 = R ((freeTotal c.hbar k).2) := by
    simp only [Boson.freeTotal_space, Function.comp_apply, map_sum, map_smul]
  rw [h, R.norm_map]

private theorem activeProjection_equivariant {M : RadialDelay.UpperMesh} (d : Design c M)
    {a : ℝ} {m : ℕ} (A : Data x d.windows a m) :
    CellFrame.spatiallyEquivariant x A.active := by
  let S := activeSet c d.windows A.profiles a A.carrierStart m
  let hS := A.measurable
  let hσ := fun n => activeSet_perm c d.windows A.profiles a A.carrierStart m (n := n)
  have hEq : A.active = shellSetProjection x S hS hσ := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [A.wave n v, shellSetProjection_wave x S hS hσ n v] with k hA hShell
    exact hA.trans hShell.symm
  rw [hEq]
  apply shellMask_spatiallyEquivariant
  intro R n k
  simp only [S, activeSet, mem_ofPred_eq, dyadRegion, windowSet, CellRegion.carrier, fastLegs,
    CellRegion.U, CellRegion.D, CellRegion.V, Function.comp_apply, fittedEnergy_rotate,
    fittedLegEnergy_rotate, fittedWeightedEnergy_rotate, fittedVectorV_rotate, R.norm_map]

private def realUnitary {H : Hilbert} (U : Unitary H H) : H.E ≃ₗᵢ[ℝ] H.E where
  toFun := U
  invFun := U.symm
  left_inv := U.symm_apply_apply
  right_inv := U.apply_symm_apply
  map_add' := U.map_add
  map_smul' r v := U.map_smul (r : ℂ) v
  norm_map' := U.norm_map

private def realMate {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F) :
    H.E ≃ₗᵢ[ℝ] H.E where
  toFun := T.mate
  invFun := T.mate
  left_inv := T.involutive
  right_inv := T.involutive
  map_add' := (RowMate.mateOp T).map_add
  map_smul' r v := by
    change (RowMate.mateOp T) ((r : ℂ) • v) = (r : ℂ) • (RowMate.mateOp T) v
    rw [map_smulₛₗ, show (starRingEnd ℂ) (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]
  norm_map' v := by
    change ‖T.mate v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := congrArg Complex.re (T.anti v v)
    simpa only [Complex.star_def, Complex.conj_re, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using h

private theorem realUnitary_commute {H : Hilbert} (T : Op H) (U : Unitary H H) :
    Function.Commute T (realUnitary U) ↔ Commute T (unitaryOp U) := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext h
  · intro h v
    exact DFunLike.congr_fun h.eq v

/-- Scalar parity, the returning mate, and each physical rotation preserve
the actual fitted cell whenever they preserve each of the Taylor rows.
The three conclusions have the types required by the physical reserve splice. -/
theorem fittedCell_physical_symmetries {M : RadialDelay.UpperMesh} (d : Design c M)
    {a : ℝ} {m : ℕ} (A : Data x d.windows a m) {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ) {r ζ : ℝ} {C : ℕ → Op x.H}
    (G : TrialShellBounds x.F.energy C r ζ) (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (hControls : TrialRoundedControls x d A V G F E)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hOutside : ∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (j : ℕ) (hInside : F.row (V.blocks.block j) * (fittedCell E M j * A.active) =
      fittedCell E M j * A.active)
    (hSign : ∀ k, Commute (C k) (unitaryOp x.θ.boundary.symmetry.sign))
    (hMate : ∀ k, Function.Commute (C k) x.θ.boundary.symmetry.mate)
    (hRot : ∀ k (g : VacancySO3),
      Commute (C k) (unitaryOp (x.F.boost (physicalRotationLorentz g)))) :
    (∀ g : VacancySO3,
      Commute (fittedCell E M j) (unitaryOp (x.F.boost (physicalRotationLorentz g)))) ∧
    Commute (fittedCell E M j) (unitaryOp x.θ.boundary.symmetry.sign) ∧
    Function.Commute (fittedCell E M j) x.θ.boundary.symmetry.mate := by
  have hA := activeProjection_equivariant d A
  have hE (U : Set ℝ) (hU : MeasurableSet U) := energyEvent_equivariant (x := x) U hU
  have hP (p : ℝ) := radialEvent_equivariant (x := x) p
  have hCell := fittedCell_commutes_real d A V G F E hControls hSpatial hOutside j hInside
  refine ⟨fun g => ?_, ?_, ?_⟩
  · let L := physicalRotationLorentz g
    let U := x.F.boost L
    have hRest := physicalRotationLorentz_rest g
    apply (realUnitary_commute _ U).mp
    exact hCell (realUnitary U)
      (fun k => (realUnitary_commute _ U).mpr (hRot k g))
      (fun B hB => (realUnitary_commute _ U).mpr ((hE B hB).2.1 L hRest))
      (fun p => (realUnitary_commute _ U).mpr ((hP p).2.1 L hRest))
      ((realUnitary_commute _ U).mpr (hA.2.1 L hRest))
  · let U := x.θ.boundary.symmetry.sign
    apply (realUnitary_commute _ U).mp
    exact hCell (realUnitary U)
      (fun k => (realUnitary_commute _ U).mpr (hSign k))
      (fun B hB => (realUnitary_commute _ U).mpr (hE B hB).2.2.1)
      (fun p => (realUnitary_commute _ U).mpr (hP p).2.2.1)
      ((realUnitary_commute _ U).mpr hA.2.2.1)
  · exact hCell (realMate x.θ.boundary.symmetry) hMate
      (fun B hB => (hE B hB).2.2.2) (fun p => (hP p).2.2.2) hA.2.2.2

end QG.Scalar.Scattering
