import QG.Scalar.BlackHoles.Microscopic.Emission.RadialPhysicalChains
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.DefectCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
import QG.Witness.Orders

/-! The emission factor on the original boundary. The output levels
are the actual fixed-profile 16r bank, and the defect levels are the
same fixed-profile 8r bank. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding QG.Witness
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.RadialEmissionBank

open private adjoint_intertwines_of_inner adjoint_intertwines_of_selfAdjoint
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
open private sourceSum coordinate_eq from QG.Scalar.BlackHoles.Binding.Vacancies.Shift
open private level_annihilates_lowNumber from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

variable {c : Constants} {x : Realized c} {S : PhysicalSources x}

/-- The admitted enclosure occupies the `true` side of the source chain
and the physical defect bank occupies the `false` side. The supplied head
transfer acts on the entire enclosure with the named target bank. -/
structure FactorInputs (S : PhysicalSources x) where
  source : ShiftLevels x.H (ℕ × Bool)
  sourceActions : source.PhysicalIntertwining
  defectLevel : ∀ d j, source.level d (j, false) = (physicalLevels S false).level d j
  enclosure : Op x.H
  enclosureProjection : IsStarProjection enclosure
  head : Op x.H
  headNorm : ∀ v, ‖head v‖ = ‖enclosure v‖
  sourceSum : ∀ v, HasSum
    (fun j => source.level 0 (j, true) v + source.level 0 (j, false) v) (enclosure v)
  targetSum : ∀ v, HasSum (fun j => (physicalLevels S true).level 0 j v) ((head * head.adjoint) v)
  headActions : BindingEquivariance.HeadActions (x := x) head

variable (A : FactorInputs S)

private theorem full_source_sum (v : x.H.E) :
    HasSum (fun q : ℕ × Bool => A.source.level 0 q v) (A.enclosure v) := by
  have hS : Summable (fun q : ℕ × Bool => A.source.level 0 q v) := by
    have h := (sourceSum A.source v).summable.comp_injective
      (i := fun q : ℕ × Bool => some (0, q))
      (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2)
    exact h.congr (fun q => coordinate_eq A.source v (0, q))
  have hs : ∀ j : ℕ, HasSum (fun side : Bool => A.source.level 0 (j, side) v)
      (A.source.level 0 (j, true) v + A.source.level 0 (j, false) v) := by
    intro j
    rw [← Fintype.sum_bool (fun side => A.source.level 0 (j, side) v)]
    exact hasSum_fintype _
  convert hS.hasSum using 1
  exact (A.sourceSum v).unique (hS.hasSum.prod_fiberwise hs)

/-- Completion of the specified head transfer by the actual source and
output unilateral shifts, on the whole Fock Hilbert space. -/
def completion : BindingCompletion.Data x.H :=
  EmissionCompletion.data A.enclosure A.head A.enclosureProjection A.headNorm
    A.source (physicalLevels S true) (full_source_sum A) A.targetSum

abbrev factorUnitary : Unitary x.H x.H := BindingCompletion.unitary (completion A)

theorem factorUnitary_fixes_complement (v : x.H.E)
    (hS : ∀ d i, A.source.level d i v = 0)
    (hT : ∀ d j, (physicalLevels S true).level d j v = 0) :
    factorUnitary A v = v ∧ (factorUnitary A).symm v = v :=
  EmissionCompletion.fixes_complement A.enclosure A.head A.enclosureProjection A.headNorm
    A.source (physicalLevels S true) (full_source_sum A) A.targetSum v hS hT

/-- Both directions fix the low-number sector once the admitted enclosure
and its successors annihilate that sector. The radial bank cuts follow
from their actual five- and six-particle reads. -/
theorem factorUnitary_fixes_lowNumber
    (admitted : ∀ d j v, BindingChainAssembly.lowNumber x (A.source.level d (j, true) v) = 0)
    (v : x.H.E) :
    factorUnitary A (BindingChainAssembly.lowNumber x v) = BindingChainAssembly.lowNumber x v ∧
      (factorUnitary A).symm (BindingChainAssembly.lowNumber x v) =
        BindingChainAssembly.lowNumber x v := by
  apply factorUnitary_fixes_complement A
  · rintro d ⟨j, side⟩
    cases side
    · rw [A.defectLevel]
      exact level_annihilates_lowNumber ((physicalLevels S false).projection d j)
        (fun w => BindingChainAssembly.vacancy_lowNumber_zero _ (physicalLevel_reads S false d j w)) v
    · exact level_annihilates_lowNumber (A.source.projection d (j, true)) (admitted d j) v
  · intro d j
    exact level_annihilates_lowNumber ((physicalLevels S true).projection d j)
      (fun w => BindingChainAssembly.vacancy_lowNumber_zero _ (physicalLevel_reads S true d j w)) v

/-- The head and its inverse transport the complete defect-corrected column.
The two support identities are for its admitted and reserve terms on the
same enclosure. -/
theorem factorUnitary_transports_second (D : DefectData x.H)
    (admitted : A.enclosure * D.admitted = D.admitted)
    (reserve : A.enclosure * D.reserve = D.reserve) (v : x.H.E) :
    factorUnitary A (D.second v) = A.head (D.second v) ∧
      (factorUnitary A).symm (A.head (D.second v)) = D.second v :=
  EmissionCompletion.transported_second (completion A) D (D.enclosure_second _ admitted reserve) v

private theorem factor_momentum (U : Set Space3) (hU : MeasurableSet U) :
    Function.Commute (factorUnitary A) (x.F.charge.P (Prod.snd ⁻¹' U)) := by
  let P := x.F.charge.P (Prod.snd ⁻¹' U)
  let T := P.toLinearMap.toAddMonoidHom
  have hP : IsSelfAdjoint P := x.F.charge.symm _ (measurable_snd hU)
  exact BindingCompletion.unitary_intertwines (completion A) T (A.headActions.momentum U hU)
    (adjoint_intertwines_of_selfAdjoint A.source.shift.toContinuousLinearMap P hP
      (A.source.shift_intertwines T P.continuous (A.sourceActions.momentum U hU)))
    ((physicalLevels S true).shift_intertwines T P.continuous
      ((physicalIntertwining S true).momentum U hU))

private theorem factor_isometric_action (T : x.H.E →+ x.H.E) (hT : Continuous T) (φ : ℂ → ℂ)
    (onto : Function.Surjective T) (inner : ∀ v w, ⟪T v, T w⟫_ℂ = φ ⟪v, w⟫_ℂ)
    (head : Function.Commute A.head T)
    (initial : A.source.LocalIntertwining T)
    (target : (physicalLevels S true).LocalIntertwining T) :
    Function.Commute (factorUnitary A) T :=
  BindingCompletion.unitary_intertwines (completion A) T head
    (adjoint_intertwines_of_inner A.source.shift.toContinuousLinearMap T φ onto inner
      (A.source.shift_intertwines T hT initial))
    ((physicalLevels S true).shift_intertwines T hT target)

/-- The completed emission factor satisfies the canonical physical
equivariance laws on all vectors. -/
theorem factorUnitary_equivariant : x.θ.boundary.symmetry.equivariant (factorUnitary A) := by
  let M := x.θ.boundary.symmetry
  let out := physicalIntertwining S true
  refine ⟨(factorUnitary_fixes_complement A x.F.o A.sourceActions.vacuum out.vacuum).1,
    ?_, ?_, BindingEquivariance.spatial_character_of_events x.F (factorUnitary A) (factor_momentum A),
    ?_⟩
  · exact factor_isometric_action A M.sign.toLinearEquiv.toLinearMap.toAddMonoidHom
      M.sign.continuous id M.sign.surjective M.sign.inner_map_map A.headActions.sign
      A.sourceActions.sign out.sign
  · let T := RowMate.mateOp M
    exact factor_isometric_action A T.toLinearMap.toAddMonoidHom T.continuous conj
      M.involutive.surjective M.anti A.headActions.mate A.sourceActions.mate out.mate
  · intro R hR
    let P := x.F.boost R
    exact factor_isometric_action A P.toLinearEquiv.toLinearMap.toAddMonoidHom
      P.continuous id P.surjective P.inner_map_map (A.headActions.rotation R hR)
      (A.sourceActions.rotation R hR) (out.rotation R hR)

/-- The fixed, old and late head tests on the complete physical radial
levels suffice for the earlier binding and occupied factors. -/
theorem physicalLevel_earlier_fixed {b : Radius} {p : Body.Calibration b}
    {f : Factors x} {M : Body.Assignment f p} {Q : ℕ → Op x.H} {O : LateRanges.OldImage M Q}
    {D₀ second : ℕ → Op x.H} {L : LaterVacancies f D₀ second}
    (D : Binding M) (E : Moving O) (B : Compatible D E L)
    (hL : ∀ out j, L.patch out j = EmissionBanks.patch x (out, j))
    (out : Bool) (d j : ℕ) (v : x.H.E)
    (hFixed : M.fixed ((physicalLevels S out).level d j v) = 0)
    (hOld : ∀ l, pullOp f.occupied (Q l) ((physicalLevels S out).level d j v) = 0)
    (hLate : ∀ l, Q l ((physicalLevels S out).level d j v) = 0) :
    f.binding ((physicalLevels S out).level d j v) = (physicalLevels S out).level d j v ∧
      f.occupied ((physicalLevels S out).level d j v) = (physicalLevels S out).level d j v := by
  have hRead := EmissionBanks.patch_reads_of_depth x (out, j) d (physicalLevel_reads S out d j v)
  exact earlier_fixed_of_reads D E B ((hL out j).symm ▸ hRead) hFixed hOld hLate

/-- Feed the exact same completed emission unitary to the interface. The forward and
backward estimates are on its original Fock energy and on this unitary, with no changed
graph norm. -/
def factorMap (b : ElementaryBoundary c)
    (same : (⟨b.H, b.boundary⟩ : Sigma (BoundaryData c)) = ⟨x.H, x.θ.boundary⟩)
    (forward : GraphControl x.F.energy (factorUnitary A))
    (backward : GraphControl x.F.energy (factorUnitary A).symm) : FactorMap b := by
  rcases b with ⟨H, B, free, laws, inequivalent⟩
  have hH : H = x.H := congrArg Sigma.fst same
  subst H
  have hB : B = x.θ.boundary := by
    have he := Sigma.mk.inj_iff.mp same
    exact eq_of_heq he.2
  subst B
  exact ⟨factorUnitary A, factorUnitary_equivariant A, forward, backward⟩

end QG.Scalar.Microscopic.RadialEmissionBank
