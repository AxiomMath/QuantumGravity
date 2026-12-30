import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionGate

/-! Reduce the installed energy supplier to the count range of the book's
position estimate. The auxiliary count compression leaves the actual
conversion and its three compressed generators identical. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionGate
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Scattering (number_energy_commute)
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private vacuum_left vac_region from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private number_project_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden

private theorem position_band_apply {c : Constants} {U : Set Space3}
    (hU : MeasurableSet U) (K : Op (bandSpace c U))
    {v : (base c).H.E} (hv : InRegion (base c) U v) :
    bandLift c hU K v = (K (right hU hv)).val := by
  let w := K (right hU hv)
  have hw : InRegion (base c) U w.val :=
    InRegion.mono (base c) (inRegion_of_offBand hU.compl w.property) (by simp)
  have he : w = right hU hw := Subtype.ext rfl
  let hVac := vac_region c Uᶜ
  let J := split (x := base c) hU
  have hApply : bandLift c hU K (join hU hVac hv) = J.pair (left hU hVac) w :=
    J.second K (left hU hVac) (right hU hv)
  have hJoin : J.pair (left hU hVac) w = join hU hVac hw :=
    congrArg (J.pair (left hU hVac)) he
  exact (congrArg (bandLift c hU K) (vacuum_left hU hv).symm).trans
    (hApply.trans (hJoin.trans (vacuum_left hU hw)))

private theorem position_exists_capped {c : Constants} {U : Set Space3}
    (hU : MeasurableSet U) (K : Op (bandSpace c U)) (hK : IsSelfAdjoint K) (N : ℕ) :
    let P := (base c).F.number.P (Iic (N : ℝ))
    ∃ C : Op (bandSpace c U), IsSelfAdjoint C ∧
      ∀ v : completedHilbert.E, InRegion (base c) U v →
        bandLift c hU C v = P (bandLift c hU K (P v)) := by
  intro P
  let S := sharpOffBand (housingSectors (base c)) Uᶜ
  let T : Op (bandSpace c U) := (S.orthogonalProjectionOnto.comp P).comp S.subtypeL
  have hRegion (z : (bandSpace c U).E) : InRegion (base c) U z.val :=
    InRegion.mono (base c) (inRegion_of_offBand hU.compl z.property) (by simp)
  have hT (z : (bandSpace c U).E) : (T z).val = P z.val := by
    have hz := inRegion_project (hRegion z) ShellObservable.number (measurableSet_Iic (a := (N : ℝ)))
    have hMem : P z.val ∈ S := (right hU hz).property
    exact S.starProjection_eq_self_iff.mpr hMem
  have hSelf : IsSelfAdjoint T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    change ⟪(T v).val, w.val⟫_ℂ = ⟪v.val, (T w).val⟫_ℂ
    rw [hT v, hT w]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      ((base c).F.number.symm _ measurableSet_Iic) _ _
  refine ⟨T * K * T, ?_, ?_⟩
  · simp only [IsSelfAdjoint, star_mul, hSelf.star_eq, hK.star_eq, mul_assoc]
  · intro v hv
    have hPv : InRegion (base c) U (P v) :=
      inRegion_project hv ShellObservable.number (measurableSet_Iic (a := (N : ℝ)))
    have he : T (right hU hv) = right hU hPv := Subtype.ext (hT _)
    have hRight : bandLift c hU K (P v) = (K (right hU hPv)).val := position_band_apply hU K hPv
    rw [position_band_apply hU _ hv, hRight]
    change (T (K (T (right hU hv)))).val = P (K (right hU hPv)).val
    rw [he, hT]

variable {c : Constants} {first : ℕ} {bPos : ℝ}

/-- Finite-count transfer for the registered position operator suffices to
construct a supplier with one width on the entire band. Both sides of the
original position sandwich agree after the literal registered count gate. -/
theorem sharp_position_capped_supplier
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) (hA : ∀ j, IsSelfAdjoint (A j))
    (hCount : ∀ j ≥ first, ∀ v : completedHilbert.E, InRegion (base c) (speciesBand c j) v →
      finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ v →
        finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ (speciesLift c A j v))
    (hEnergy : ∀ j ≥ first, ∀ t (v : completedHilbert.E), InRegion (base c) (speciesBand c j) v →
      finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ v →
      (base c).F.energy.P (Iic t) v = v →
        (base c).F.energy.P (Iic (t+bPos)) (speciesLift c A j v) = speciesLift c A j v) :
    ∃ C : ∀ j, Op (bandSpace c (speciesBand c j)), (∀ j, IsSelfAdjoint (C j)) ∧
      SharpSpeciesPositionEnergy C first bPos ∧
      ∀ j ≥ first, ∀ p : ℝ, speciesLift c A j * gate c (r j) p = speciesLift c C j * gate c (r j) p := by
  let N (j : ℕ) := ⌊(r j) ^ (4 : ℕ)⌋₊
  choose C hSelf hApply using fun j =>
    position_exists_capped (speciesBand_measurable c j) (A j) (hA j) (N j)
  refine ⟨C, hSelf, ?_, ?_⟩
  · intro j hj t v hv hE
    let P := (base c).F.number.P (Iic (N j : ℝ))
    have hReg := inRegion_project hv ShellObservable.number (measurableSet_Iic (a := (N j : ℝ)))
    have hN := number_project_finiteCount c (measurableSet_Iic (a := (N j : ℝ))) Subset.rfl v
    have hP : (base c).F.energy.P (Iic t) (P v) = P v := by
      have he := DFunLike.congr_fun (number_energy_commute (base c) (N j) t).eq v
      change P ((base c).F.energy.P (Iic t) v) = (base c).F.energy.P (Iic t) (P v) at he
      rw [hE] at he
      exact he.symm
    have hL := hEnergy j hj t (P v) hReg hN hP
    change (base c).F.energy.P (Iic (t+bPos)) (bandLift c (speciesBand_measurable c j) (C j) v) =
      bandLift c (speciesBand_measurable c j) (C j) v
    rw [hApply j v hv]
    have he := DFunLike.congr_fun (number_energy_commute (base c) (N j) (t+bPos)).eq
      (speciesLift c A j (P v))
    change P ((base c).F.energy.P (Iic (t+bPos)) (speciesLift c A j (P v))) = _ at he
    rw [hL] at he
    exact he.symm
  · intro j hj p
    apply sharp_position_gate_eq_of_species_count A C j p
    intro w hw hN
    have hOut := hCount j hj w hw hN
    exact ((hApply j w hw).trans ((congrArg ((base c).F.number.P (Iic (N j : ℝ)))
      (congrArg (speciesLift c A j) hN)).trans hOut)).symm

end QG.Scalar.Dynamics.Radiation
