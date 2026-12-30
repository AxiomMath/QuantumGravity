import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryInitial
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryPowers
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupport
import QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFittedCarrier
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance

/-! Assemble the fitted map from the physical classwise partial isometries
and the installed rounded spectral laws. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical RadialDelay UpperClock QG.Scalar.Integration
open QG.Scalar.Binding (FixedRowHilbertSum)
open private refinedCellProjection refinedCellProjection_resolution
  from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses
open private countProjection shellProjections_commute class_reduces_freeCell
  fitted_cell_projection from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fittedRegion_measurable fittedRegion_perm
  from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private event_mul_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private unitary_fixed_complement from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupport
open private fittedProjection_above_mesh from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupportCells
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private symmetryFockSectors symmetryFockMate_eq from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}

private theorem FittedUnitarySum.equivariant_of_summands {ι : Type*}
    {S Z L : ι → Op x.H} {U : Unitary x.H x.H} (h : FittedUnitarySum S Z L U)
    (hVac : U x.F.o = x.F.o) (hL : ∀ i, CellFrame.spatiallyEquivariant x (L i)) :
    x.θ.boundary.symmetry.equivariant U := by
  let T := x.θ.boundary.symmetry
  let C := (symmetryFockSectors x.F).mateEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hC (v : x.H.E) : C v = T.mate v := (symmetryFockMate_eq x.F T v).symm
  have hComm (D : Op x.H) (hD : ∀ i, Commute (L i) D) : Function.Commute U D :=
    (h.commute_semilinear D (fun i v => DFunLike.congr_fun (hD i).eq.symm v)).1.symm
  refine ⟨hVac, hComm _ (fun i => (hL i).2.2.1), ?_, ?_, ?_⟩
  · have hc := (h.commute_semilinear C (fun i v => by
      change C (L i v) = L i (C v)
      rw [hC, hC, (hL i).2.2.2])).1.symm
    intro v
    simpa only [hC] using hc v
  · exact QG.Scalar.Binding.BindingEquivariance.spatial_character_of_events x.F U
      (fun D hD => hComm _ (fun i => (hL i).1 D hD))
  · exact fun B hB => hComm _ (fun i => (hL i).2.1 B hB)

variable (d : Design c M) (V : CellReserve.Data x M ϑ)
variable (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)

/-- Exact transport of each frozen count class, including the inactive
identity, and a common free-energy band for the map and its inverse. -/
structure FittedClassMatch {d : Design c M} {V : CellReserve.Data x M ϑ}
    (F : Fit d V) : Prop where
  count : ∀ j m, Commute (upperCountClass x V.blocks j m) (fittedCell F.flat M j)
  transport : ∀ j m, unitaryOp F.map * (F.X * upperCountClass x V.blocks j m * fittedCell F.flat M j) =
    (F.X * upperCountClass x V.blocks j m * cellProjection x M j) * unitaryOp F.map
  inactive : ∀ j m, ¬V.blocks.active j →
    unitaryOp F.map * (F.X * upperCountClass x V.blocks j m * fittedCell F.flat M j) =
      F.X * upperCountClass x V.blocks j m * fittedCell F.flat M j
  energy : ∃ C ≥ (1 : ℝ), ∀ D ≥ (0 : ℝ), ∀ v, boundedEnergy x D v →
    boundedEnergy x (C * (1 + D)) (F.map v) ∧ boundedEnergy x (C * (1 + D)) (F.map.symm v)

section Assembly

variable (E : Spectral x.H Four) (rows : FixedRowHilbertSum x.H)
    (L : ℕ → Option ℕ → Op x.H)
    (hFloor : 1 ≤ V.blocks.Eres)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (hSpatial : ∀ D : Set Space3, MeasurableSet D →
      E.P (Prod.snd ⁻¹' D) = x.F.charge.P (Prod.snd ⁻¹' D))
    (hOutside : ∀ D, MeasurableSet D →
      E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hReduce : ∀ D, MeasurableSet D → Commute A.active (E.P D))
    (hInitial : E.P {p : Four | max p.1 ‖p.2‖ < c.mass * V.blocks.Eres} * A.active = 0)
    (hUpper : ∀ i, x.F.energy.P (Iio (2 * trialPhysicalCoarseEdge c V.blocks i)) * rows.row i = rows.row i)
    (hLower : ∀ i, rows.row (i+1) * x.F.energy.P (Iio (trialPhysicalCoarseEdge c V.blocks i / 2)) = 0)
    (hRow : ∀ j, rows.row (V.blocks.block j) * (fittedCell E M j * A.active) =
      fittedCell E M j * A.active)
    (hCount : ∀ j m, V.blocks.active j →
      m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
      Commute (upperCountClass x V.blocks j m) (fittedCell E M j))
    (hL : ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
      let X := fittedProjection d V A
      let Q := upperCountClass x V.blocks j m
      let S := X * Q * fittedCell E M j
      let Z := X * Q * cellProjection x M j
      (L j m).adjoint * L j m = S ∧ L j m * (L j m).adjoint = Z ∧
      CellFrame.spatiallyEquivariant x (L j m) ∧
      CellFrame.decaysOnFree x ((L j m).adjoint - Z))

include hFloor hSlow hSpatial hOutside hReduce hInitial hUpper hLower hRow hCount hL

/-- Assemble an actual upper fit of the supplied rounded spectrum. On every
active valid count class its map restricts to the supplied forward partial
isometry. The other summands act as the identity on their ranges. -/
theorem exists_fittedUnitaryFit_withClasses :
    ∃ F : Fit d V, F.region = A ∧ F.X = fittedProjection d V A ∧ F.flat = E ∧
      FittedClassMatch F ∧
      ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
        unitaryOp F.map *
          (fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell E M j) = L j m := by
  let X := fittedProjection d V A
  let Q := upperCountClass x V.blocks
  let P := fittedCell E M
  let G := cellProjection x M
  let f : Four → ℝ := fun p => max p.1 ‖p.2‖
  let D (j : ℕ) := f ⁻¹' cellEvent c M j
  have hD (j : ℕ) : MeasurableSet (D j) :=
    (measurable_fst.max measurable_snd.norm) (cellEvent_measurable c M j)
  let valid (j : ℕ) (m : Option ℕ) := m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ))
  have hX : CellFrame.IsProjection X := fittedProjection_projection d V A
  have hXE (B : Set Four) (hB : MeasurableSet B) : Commute X (E.P B) :=
    fittedProjection_commutes_trialEvent d V A E hB (hReduce B hB) (hOutside B hB)
  have hXP (j : ℕ) : Commute X (P j) := hXE (D j) (hD j)
  have hXG (j : ℕ) : Commute X (G j) :=
    fittedProjection_commutes_energy d V A (cellEvent_measurable c M j)
  have hXQ (j : ℕ) (m : Option ℕ) : Commute X (Q j m) :=
    shellProjections_commute x _ _ _ _ _ _
  have hQG (j : ℕ) (m : Option ℕ) : Commute (Q j m) (G j) :=
    class_reduces_freeCell x V.blocks j m
  have hInactive {j : ℕ} (hj : ¬V.blocks.active j) : P j = G j :=
    fittedCell_eq_free_of_inactive d V A E hOutside hInitial hj
  have hInvalid (j : ℕ) (m : Option ℕ) (hm : ¬valid j m) : Q j m = 0 :=
    upperCountClass_eq_zero_of_not_valid x V.blocks j m hm
  have hQP (j : ℕ) (m : Option ℕ) : Commute (Q j m) (P j) := by
    by_cases hj : V.blocks.active j
    · by_cases hm : valid j m
      · exact hCount j m hj hm
      · rw [hInvalid j m hm]
        exact Commute.zero_left _
    · rw [hInactive hj]
      exact hQG j m
  have hPApart (i j : ℕ) (hij : i ≠ j) : P i * P j = 0 :=
    event_mul_zero E (hD i) (hD j) ((cellEvent_pairwiseDisjoint c M hij).preimage f)
  have hGApart (i j : ℕ) (hij : i ≠ j) : G i * G j = 0 :=
    event_mul_zero x.F.energy (cellEvent_measurable c M i) (cellEvent_measurable c M j)
      (cellEvent_pairwiseDisjoint c M hij)
  have hQApart (j : ℕ) (m l : Option ℕ) (hml : m ≠ l) : Q j m * Q j l = 0 :=
    upperCountClass_mul_eq_zero x V.blocks j hml
  let S := refinedCellProjection X P Q
  let Z := refinedCellProjection X G Q
  obtain ⟨hS, hSApart, hSSum⟩ :=
    refinedCellProjection_resolution X P Q hX (fitted_cell_projection E) (countProjection x V.blocks)
      hXP hXQ hQP hPApart hQApart (fittedProjection_trialCell_hasSum d V A E hOutside hInitial)
      (upperCountClass_hasSum x V.blocks)
  obtain ⟨hZ, hZApart, hZSum⟩ :=
    refinedCellProjection_resolution X G Q hX
      (fun j => ⟨cellProjection_selfAdjoint x M j, cellProjection_idempotent x M j⟩)
      (countProjection x V.blocks) hXG hXQ hQG hGApart hQApart
      (fittedProjection_freeCell_hasSum d V A) (upperCountClass_hasSum x V.blocks)
  change (∀ i, IsStarProjection (S i)) at hS
  change (∀ i, IsStarProjection (Z i)) at hZ
  let L' : Option (ℕ × Option ℕ) → Op x.H
    | none => Z none
    | some i => if V.blocks.active i.1 ∧ valid i.1 i.2 then L i.1 i.2 else Z (some i)
  have hSwitch (j : ℕ) (m : Option ℕ) (hj : V.blocks.active j) (hm : valid j m) :
      L' (some (j, m)) = L j m := ite_eq_left ⟨hj, hm⟩
  have hKeep (i : ℕ × Option ℕ) (h : ¬(V.blocks.active i.1 ∧ valid i.1 i.2)) :
      S (some i) = Z (some i) := by
    change X * Q i.1 i.2 * P i.1 = X * Q i.1 i.2 * G i.1
    by_cases hj : V.blocks.active i.1
    · rw [hInvalid i.1 i.2 (fun hm => h ⟨hj, hm⟩), mul_zero, zero_mul, zero_mul]
    · rw [hInactive hj]
  have hId (i : Option (ℕ × Option ℕ)) :
      (Z i).adjoint * Z i = Z i ∧ Z i * (Z i).adjoint = Z i := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (hZ i).2.star_eq, (hZ i).1.eq]
    exact ⟨rfl, rfl⟩
  have hLaws (i : Option (ℕ × Option ℕ)) :
      (L' i).adjoint * L' i = S i ∧ L' i * (L' i).adjoint = Z i := by
    cases i with
    | none => exact hId none
    | some i =>
      by_cases hi : V.blocks.active i.1 ∧ valid i.1 i.2
      · rw [show L' (some i) = L i.1 i.2 from ite_eq_left hi]
        exact ⟨(hL i.1 i.2 hi.1 hi.2).1, (hL i.1 i.2 hi.1 hi.2).2.1⟩
      · simpa only [L', ite_eq_right hi, hKeep i hi] using hId (some i)
  obtain ⟨U, hU⟩ := exists_fittedUnitary_of_partialIsometries S Z L' hS hZ hSApart hZApart
    (fun i => (hLaws i).1) (fun i => (hLaws i).2) hSSum hZSum
  have hFix (v : x.H.E) : U ((1 - X) v) = (1 - X) v :=
    hU.fixes_summand (i := none) rfl v
  have hSupport (v : x.H.E) : U (v - X v) = v - X v :=
    by simpa only [sub_apply, one_apply_eq_self] using hFix v
  have hCompressed (j : ℕ) (v : x.H.E) :
      U ((X * P j) v) = (X * G j) (U v) := by
    have hSCell : HasSum (fun m => S (some (j, m)) v) ((X * P j) v) := by
      simpa only [S, refinedCellProjection, mul_assoc, mul_apply_eq_comp, Function.comp_apply] using
        (upperCountClass_hasSum x V.blocks j (P j v)).mapL X
    have hZCell : HasSum (fun m => Z (some (j, m)) (U v)) ((X * G j) (U v)) := by
      simpa only [Z, refinedCellProjection, mul_assoc, mul_apply_eq_comp, Function.comp_apply] using
        (upperCountClass_hasSum x V.blocks j (G j (U v))).mapL X
    exact ((hSCell.mapL (unitaryOp U)).congr_fun
      (fun m => (hU.intertwines (fun i => (hS i).2) (some (j, m)) v).symm)).unique hZCell
  have hAX : A.active * X = A.active := by
    simpa only [star_mul, (fittedProjection_projection d V A).1.star_eq, A.projection.1.star_eq] using
      congrArg star (fittedProjection_mul_active d V A)
  have hOff (j : ℕ) : P j * (1 - X) = G j * (1 - X) := by
    have hProd : (1 - A.active) * (1 - X) = 1 - X := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hAX, sub_self, sub_zero]
    have hOut : P j * (1 - A.active) = G j * (1 - A.active) := by
      change P j * (1 - A.active) = cellProjection x M j * (1 - A.active)
      rw [← free_fittedCell_eq x M j]
      exact hOutside (D j) (hD j)
    calc
      P j * (1 - X) = (P j * (1 - A.active)) * (1 - X) := by rw [mul_assoc, hProd]
      _ = G j * (1 - X) := by rw [hOut, mul_assoc, hProd]
  have hMatching (j : ℕ) (v : x.H.E) : U (P j v) = G j (U v) := by
    have hSplit (v : x.H.E) : X v + (1 - X) v = v := by
      rw [sub_apply, one_apply_eq_self]
      abel
    have hP (v : x.H.E) : P j v = (X * P j) v + (1 - X) (P j v) := (hSplit _).symm
    have hG (v : x.H.E) : G j v = (X * G j) v + (1 - X) (G j v) := (hSplit _).symm
    have hGP := DFunLike.congr_fun ((Commute.one_right (P j)).sub_right (hXP j).symm).eq v
    have hGG := ((Commute.one_right (G j)).sub_right (hXG j).symm).eq
    rw [hP v, map_add, hFix, hCompressed, hG (U v)]
    congr 1
    calc
      (1 - X) (P j v) = (P j * (1 - X)) v := hGP.symm
      _ = G j ((1 - X) v) := DFunLike.congr_fun (hOff j) v
      _ = G j ((1 - X) (U v)) := congrArg (G j) (unitary_fixed_complement U hX.1 hFix v).symm
      _ = (1 - X) (G j (U v)) := DFunLike.congr_fun hGG (U v)
  have hXSym := fittedProjection_equivariant d V A
  have hLSym (i : Option (ℕ × Option ℕ)) : CellFrame.spatiallyEquivariant x (L' i) := by
    cases i with
    | none =>
      change CellFrame.spatiallyEquivariant x (1 - X)
      exact ⟨fun B hB => (Commute.one_left _).sub_left (hXSym.1 B hB),
        fun B hB => (Commute.one_left _).sub_left (hXSym.2.1 B hB),
        (Commute.one_left _).sub_left hXSym.2.2.1, fun v => by
          rw [sub_apply, sub_apply, one_apply_eq_self, one_apply_eq_self, hXSym.2.2.2]
          rw [symmetryFockMate_eq x.F _ (v - X v), symmetryFockMate_eq x.F _ v,
            symmetryFockMate_eq x.F _ (X v)]
          exact ((symmetryFockSectors x.F).mateEquiv.map_sub v (X v)).symm⟩
    | some i =>
      by_cases hi : V.blocks.active i.1 ∧ valid i.1 i.2
      · simpa only [L', ite_eq_left hi] using (hL i.1 i.2 hi.1 hi.2).2.2.1
      · rw [show L' (some i) = Z (some i) from ite_eq_right hi]
        exact fittedFreeCountCell_spatiallyEquivariant d V A i.1 i.2
  have hVac : X x.F.o = 0 := by
    let W := x.F.energy.P (Ici (c.mass * M.B))
    have hWX : W * X = X := fittedProjection_above_mesh d V A
    have hXW : X * W = X := by
      rw [(fittedProjection_commutes_energy d V A measurableSet_Ici).eq, hWX]
    have hW0 : W * x.F.energy.P {0} = 0 :=
      event_mul_zero x.F.energy measurableSet_Ici (measurableSet_singleton _)
        (disjoint_left.mpr fun e he hz => by
          have he0 : e = 0 := mem_singleton_iff.mp hz
          exact (mul_pos (upperMass_pos c) M.low).not_ge (he0 ▸ he))
    have ho := projectGround _ _ (Boson.vacuum_energy x.F)
    have hWo : W x.F.o = 0 := by
      rw [← ho]
      exact DFunLike.congr_fun hW0 x.F.o
    calc
      X x.F.o = (X * W) x.F.o := DFunLike.congr_fun hXW.symm x.F.o
      _ = 0 := by change X (W x.F.o) = 0; rw [hWo, map_zero]
  have hUVac : U x.F.o = x.F.o := by
    simpa only [hVac, sub_zero] using hSupport x.F.o
  have hZComm (i : Option (ℕ × Option ℕ)) (t : ℝ) : Commute (Z i) (x.F.free t) := by
    have hFreeX : Commute X (x.F.free t) :=
      QG.Scalar.Fields.bounded_commutes_of_events x.F.energy X
        (fun _ h => fittedProjection_commutes_energy d V A h) (forwardBB _ _)
    cases i with
    | none => exact (Commute.one_left _).sub_left hFreeX
    | some i =>
      have hFreeQ : Commute (Q i.1 i.2) (x.F.free t) :=
        QG.Scalar.Fields.bounded_commutes_of_events x.F.energy (Q i.1 i.2) (fun B hB => by
          rw [x.F.totalEnergy B hB]
          exact CellRegion.shellSetProjection_charge x _ _ _ (measurable_fst hB)) (forwardBB _ _)
      have hFreeG : Commute (G i.1) (x.F.free t) :=
        ContinuousLinearMap.ext
          (delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M i.1) t)
      exact (hFreeX.mul_left hFreeQ).mul_left hFreeG
  have hLDecay (i : Option (ℕ × Option ℕ)) :
      CellFrame.decaysOnFree x ((L' i).adjoint - Z i) := by
    have hZero (i : Option (ℕ × Option ℕ)) (hi : L' i = Z i) :
        CellFrame.decaysOnFree x ((L' i).adjoint - Z i) := by
      rw [hi, ← ContinuousLinearMap.star_eq_adjoint, (hZ i).2.star_eq, sub_self]
      intro out v
      simpa only [zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : x.H.E)) _ (𝓝 0))
    cases i with
    | none => exact hZero none rfl
    | some i =>
      by_cases hi : V.blocks.active i.1 ∧ valid i.1 i.2
      · rw [show L' (some i) = L i.1 i.2 from ite_eq_left hi]
        exact (hL i.1 i.2 hi.1 hi.2).2.2.2
      · exact hZero (some i) (ite_eq_right hi)
  obtain ⟨C, hC, hEnergy⟩ := fittedUnitary_boundedEnergy d V A E rows U
    hOutside hUpper hLower hRow hSupport (fun j => ContinuousLinearMap.ext (hCompressed j))
  have hEnds := hU.trivialEnds_of_boundedEnergy hZSum hZComm hLDecay hC hC
    (fun D hD v hv => (hEnergy D hD v hv).1) (fun D hD v hv => (hEnergy D hD v hv).2)
  let F : Fit d V :=
    { region := A
      X := X
      projection := hX
      union := fittedProjection_wave d V A
      excludes := fittedProjection_excludes d V A hFloor hSlow
      reserve := fittedProjection_reserve d V A
      flat := E
      spatial := hSpatial
      outside := hOutside
      reduces := hXE
      map := U
      realMap := hU.equivariant_of_summands hUVac hLSym
      support := hSupport
      matching := hMatching
      ends := hEnds }
  have hInactiveFix (j : ℕ) (m : Option ℕ) (hj : ¬V.blocks.active j) :
      U.toLinearIsometry.toContinuousLinearMap * S (some (j,m)) = S (some (j,m)) := by
    have hi : ¬(V.blocks.active j ∧ valid j m) := fun h => hj h.1
    have he : L' (some (j,m)) = S (some (j,m)) :=
      (ite_eq_right hi).trans (hKeep (j,m) hi).symm
    exact ContinuousLinearMap.ext (hU.fixes_summand he)
  refine ⟨F, rfl, rfl, rfl, ⟨hQP, fun j m => ?_, hInactiveFix, C, hC, hEnergy⟩, fun j m hj hm => ?_⟩
  · exact ContinuousLinearMap.ext (hU.intertwines (fun i => (hS i).2) (some (j,m)))
  · exact (ContinuousLinearMap.ext (hU.source (some (j, m)))).trans (hSwitch j m hj hm)

/-- Forget the number and energy bounds while retaining the active maps. -/
theorem exists_fittedUnitaryFit :
    ∃ F : Fit d V, F.region = A ∧ F.X = fittedProjection d V A ∧ F.flat = E ∧
      ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
        unitaryOp F.map *
          (fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell E M j) = L j m := by
  obtain ⟨F,hA,hX,hE,_,hAct⟩ := exists_fittedUnitaryFit_withClasses d V A E rows L
    hFloor hSlow hSpatial hOutside hReduce hInitial hUpper hLower hRow hCount hL
  exact ⟨F,hA,hX,hE,hAct⟩

end Assembly

end QG.Scalar.Scattering
