import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions

/-! The literal admitted contraction and the physical 8r defect reserve
form the complete source for the dyadwise 16r head. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalSecondColumns

open RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalEmbed physicalLevel_reads)
open OpeningOccupiedRestrictions (AdmittedEnclosure BindingSupport RowVacancySeparation)
open private range_projection_eq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

variable {c : Constants} {x : Realized c} {S : PhysicalSources x}

private def sourceRead (Q : Op x.H) (i : EmissionBanks.Key)
    (range : (S.source i).space = Q.range) : x.H.E →L[ℂ] (S.source i).space :=
  Q.codRestrict _ fun v => range.symm ▸ ⟨v, rfl⟩

/-- The 8r reserve embeds the full late source into the existing depth-zero
physical shape bank. -/
def reserve (Q : Op x.H) (j : ℕ) (range : (S.source (false, j)).space = Q.range) :
    Op x.H :=
  (physicalEmbed S false 0 j).toContinuousLinearMap.comp (sourceRead Q (false, j) range)

theorem reserve_norm (Q : Op x.H) (j : ℕ) (range : (S.source (false, j)).space = Q.range)
    (v : x.H.E) : ‖reserve Q j range v‖ = ‖Q v‖ :=
  (physicalEmbed S false 0 j).norm_map _

theorem reserve_initial (Q : Op x.H) (hQ : IsStarProjection Q) (j : ℕ)
    (range : (S.source (false, j)).space = Q.range) :
    (reserve Q j range).adjoint * reserve Q j range = Q :=
  (BindingCompletion.head_laws Q _ hQ (reserve_norm Q j range)).2

theorem reserve_fixed (Q : Op x.H) (j : ℕ) (range : (S.source (false, j)).space = Q.range)
    (v : x.H.E) :
    (physicalLevels S false).level 0 j (reserve Q j range v) = reserve Q j range v :=
  BindingCopyShift.rangeProjection_apply (physicalEmbed S false) 0 j (sourceRead Q _ range v)

theorem reserve_reads (Q : Op x.H) (j : ℕ) (range : (S.source (false, j)).space = Q.range)
    (v : x.H.E) : (EmissionBanks.depthPatch x (false, j) 0).reads (reserve Q j range v) := by
  rw [← reserve_fixed Q j range v]
  exact physicalLevel_reads S false 0 j _

/-- The first reservoir projection is exactly the range projection of
the actual full-source embedding. -/
theorem reserve_head (Q : Op x.H) (hQ : IsStarProjection Q) (j : ℕ)
    (range : (S.source (false, j)).space = Q.range) :
    (physicalLevels S false).level 0 j = reserve Q j range * (reserve Q j range).adjoint := by
  let U := reserve Q j range
  let P := (physicalLevels S false).level 0 j
  have hU := BindingCompletion.head_laws Q U hQ (reserve_norm Q j range)
  have hproj : IsStarProjection (U * U.adjoint) := by
    refine ⟨?_, ?_⟩
    · change (U * U.adjoint) * (U * U.adjoint) = U * U.adjoint
      rw [mul_assoc, ← mul_assoc U.adjoint, hU.2, ← mul_assoc, hU.1]
    · simp only [IsSelfAdjoint, ← star_eq_adjoint, star_mul, star_star]
  apply range_projection_eq ⟨((physicalLevels S false).projection 0 j).2,
    ((physicalLevels S false).projection 0 j).1⟩ hproj
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    have hv : P v ∈ ((physicalLevels S false).level 0 j).range := ⟨v, rfl⟩
    change P v ∈ (BindingCopyShift.rangeProjection (physicalEmbed S false) 0 j).toLinearMap.range at hv
    rw [BindingCopyShift.rangeProjection_range] at hv
    obtain ⟨z, hz⟩ := hv
    have hzr : z.val ∈ Q.range := range ▸ z.property
    obtain ⟨w, hw⟩ := hzr
    have he : U w = P v := by
      change physicalEmbed S false 0 j (sourceRead Q _ range w) = P v
      rw [show sourceRead Q (false, j) range w = z from Subtype.ext hw]
      exact hz
    refine ⟨U w, ?_⟩
    change U (U.adjoint (U w)) = P v
    rw [show U.adjoint (U w) = Q w from DFunLike.congr_fun hU.2 w,
      show U (Q w) = U w from DFunLike.congr_fun hU.1 w, he]
  · rintro ⟨v, rfl⟩
    exact ⟨U (U.adjoint v), reserve_fixed Q j range _⟩

variable {E : FactorInputs S}

/-- Exact inputs for the supplied physical read on the full signed clock.
Confinement uses the original generators of its own key and depth zero. -/
structure AdmittedRead (Q : ℕ → Op x.H) (A : AdmittedEnclosure E) where
  column : ℕ → Op x.H
  supported : ∀ j, column j * Q j = column j
  contraction : ∀ j, ‖column j‖ ≤ 1
  read : ∀ j v, column j v ∈ closure (Submodule.span ℂ (A.generators 0 j) : Set x.H.E)

variable {Q : ℕ → Op x.H} {A : AdmittedEnclosure E} (R : AdmittedRead Q A)

theorem clockHead (j : ℕ) : E.source.level 0 (j, true) * R.column j = R.column j :=
  ContinuousLinearMap.ext fun v => (A.enclosure 0 j _).mpr (R.read j v)

private theorem level_pairing_zero {a b : ℕ × Bool} (hne : a ≠ b)
    {u v : x.H.E} (hu : E.source.level 0 a u = u) (hv : E.source.level 0 b v = v) :
    ⟪u, v⟫_ℂ = 0 := by
  rw [← hu, ← (E.source.level 0 a).adjoint_inner_right,
    (E.source.projection 0 a).1.adjoint_eq]
  have h : E.source.level 0 a (E.source.level 0 b v) = 0 :=
    DFunLike.congr_fun (E.source.apart (i := (0, a)) (j := (0, b))
      (fun e => hne (congrArg Prod.snd e))) v
  rw [hv] at h
  rw [h, inner_zero_right]

private theorem reserve_source_fixed (ranges : ∀ j, (S.source (false, j)).space = (Q j).range)
    (j : ℕ) (v : x.H.E) :
    E.source.level 0 (j, false) (reserve (Q j) j (ranges j) v) =
      reserve (Q j) j (ranges j) v := by
  rw [E.defectLevel]
  exact reserve_fixed _ _ _ _

private theorem read_reserve_apart
    (ranges : ∀ j, (S.source (false, j)).space = (Q j).range) (i j : ℕ) :
    (R.column i).adjoint * reserve (Q j) j (ranges j) = 0 := by
  ext v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, (R.column i).adjoint (reserve (Q j) j (ranges j) v)⟫_ℂ = ⟪u, 0⟫_ℂ
  rw [(R.column i).adjoint_inner_right, inner_zero_right]
  exact level_pairing_zero (E := E) (fun h => Bool.noConfusion (congrArg Prod.snd h) : (i, true) ≠ (j, false))
    (DFunLike.congr_fun (clockHead R i) u) (reserve_source_fixed ranges j v)

/-- Complete the exact physical contraction with the original 8r bank.
The orthogonal root correction is inherited from `DefectData`. -/
def defect (projection : ∀ j, IsStarProjection (Q j))
    (ranges : ∀ j, (S.source (false, j)).space = (Q j).range) (j : ℕ) : DefectData x.H where
  source := Q j
  sourceProjection := projection j
  admitted := R.column j
  supported := R.supported j
  contraction := R.contraction j
  reserve := reserve (Q j) j (ranges j)
  reserveSource := reserve_initial (Q j) (projection j) j (ranges j)
  apart := read_reserve_apart R ranges j j

variable (projection : ∀ j, IsStarProjection (Q j))
  (ranges : ∀ j, (S.source (false, j)).space = (Q j).range)

/-- Each complete column lies in the orthogonal union of its own
admitted head and the full depth-zero defect reserve. -/
def dyadLevel (A : ShiftLevels x.H (ℕ × Bool)) (d j : ℕ) : Op x.H :=
  A.level d (j, true) + A.level d (j, false)

abbrev dyad (E : FactorInputs S) (j : ℕ) : Op x.H := dyadLevel E.source 0 j

private theorem fixed_at_other {a b : ℕ × Bool} (hne : a ≠ b) {v : x.H.E}
    (hv : E.source.level 0 b v = v) : E.source.level 0 a v = 0 := by
  have h : E.source.level 0 a (E.source.level 0 b v) = 0 :=
    DFunLike.congr_fun (E.source.apart (i := (0, a)) (j := (0, b))
      (fun e => hne (congrArg Prod.snd e))) v
  rwa [hv] at h

theorem second_fixed (j : ℕ) (v : x.H.E) :
    dyad E j ((defect R projection ranges j).second v) =
      (defect R projection ranges j).second v := by
  let D := defect R projection ranges j
  let a := R.column j v
  let b := reserve (Q j) j (ranges j) (D.root v)
  have ha : E.source.level 0 (j, true) a = a := DFunLike.congr_fun (clockHead R j) v
  have hb : E.source.level 0 (j, false) b = b := reserve_source_fixed ranges j _
  change E.source.level 0 (j, true) (a + b) + E.source.level 0 (j, false) (a + b) = a + b
  rw [map_add, map_add, ha, hb, fixed_at_other (fun h => Bool.noConfusion (congrArg Prod.snd h) : (j, true) ≠ (j, false)) hb,
    fixed_at_other (fun h => Bool.noConfusion (congrArg Prod.snd h) : (j, false) ≠ (j, true)) ha, add_zero, zero_add]

private theorem dyad_isSelfAdjoint (j : ℕ) : IsSelfAdjoint (dyad E j) := by
  exact (E.source.projection 0 (j, true)).1.add (E.source.projection 0 (j, false)).1

private theorem dyad_apart : Pairwise (fun i j => dyad E i * dyad E j = 0) := by
  intro i j hij
  have h (s t : Bool) : E.source.level 0 (i, s) * E.source.level 0 (j, t) = 0 :=
    E.source.apart (i := (0, (i, s))) (j := (0, (j, t)))
      (fun e => hij (congrArg (Prod.fst ∘ Prod.snd) e))
  simp only [dyadLevel, add_mul, mul_add, h, add_zero]

theorem secondApart :
    Pairwise (fun i j => (defect R projection ranges i).second.adjoint *
      (defect R projection ranges j).second = 0) := by
  intro i j hij
  ext v
  apply ext_inner_left ℂ
  intro u
  let a := (defect R projection ranges i).second u
  let b := (defect R projection ranges j).second v
  change ⟪u, (defect R projection ranges i).second.adjoint b⟫_ℂ = ⟪u, 0⟫_ℂ
  rw [adjoint_inner_right, inner_zero_right]
  change ⟪a, b⟫_ℂ = 0
  have hb : dyad E i b = 0 := by
    have h := DFunLike.congr_fun (dyad_apart (E := E) hij) b
    change dyad E i (dyad E j b) = 0 at h
    rwa [second_fixed R projection ranges j v] at h
  have ha : dyad E i a = a := second_fixed R projection ranges i u
  rw [← ha, ← (dyad E i).adjoint_inner_right,
    (dyad_isSelfAdjoint (E := E) i).adjoint_eq, hb, inner_zero_right]

theorem enclosed (j : ℕ) :
    E.enclosure * (defect R projection ranges j).second = (defect R projection ranges j).second := by
  ext v
  let b := (defect R projection ranges j).second v
  change E.enclosure b = b
  apply (E.sourceSum b).unique
  have hs := hasSum_single (f := fun i => dyad E i b) j (fun i hij => by
    have h := DFunLike.congr_fun (dyad_apart (E := E) hij) b
    change dyad E i (dyad E j b) = 0 at h
    rwa [second_fixed R projection ranges j v] at h)
  rwa [second_fixed R projection ranges j v] at hs

/-- A head built dyadwise sends the entire completed column into its
own 16r head. -/
theorem targetHead (headOnDyad :
    ∀ j, (physicalLevels S true).level 0 j * E.head = E.head * dyad E j)
    (j : ℕ) (v : x.H.E) :
    (physicalLevels S true).level 0 j (E.head ((defect R projection ranges j).second v)) =
      E.head ((defect R projection ranges j).second v) := by
  have h := DFunLike.congr_fun (headOnDyad j) ((defect R projection ranges j).second v)
  change _ = E.head (dyad E j ((defect R projection ranges j).second v)) at h
  rwa [second_fixed R projection ranges j v] at h

theorem output_reads (headOnDyad :
    ∀ j, (physicalLevels S true).level 0 j * E.head = E.head * dyad E j)
    (j : ℕ) (v : x.H.E) :
    (EmissionBanks.depthPatch x (true, j) 0).reads
      (RadialEmissionBank.factorUnitary E ((defect R projection ranges j).second v)) := by
  rw [(EmissionCompletion.transported_second (RadialEmissionBank.completion E) _
    (enclosed R projection ranges j) v).1]
  change (EmissionBanks.depthPatch x (true, j) 0).reads
    (E.head ((defect R projection ranges j).second v))
  rw [← targetHead R projection ranges headOnDyad j v]
  exact physicalLevel_reads S true 0 j _

/-- Combine the second geometry with the previously sealed occupied
restrictions on the same source and physical radial chains. -/
def columnInputs {b : Radius} {p : Body.Calibration b} {f : Factors x} {J : ℝ}
    {D : QG.Canonical.BH.HighClock x f J} {M : Body.Assignment f p}
    (O : QG.Canonical.LateRanges.OldImage M (lateProjection D))
    (B : Binding M) (K : Moving O)
    {D₀ second : ℕ → Op x.H} {L : LaterVacancies f D₀ second}
    (compat : Compatible B K L) (patch : ∀ out i, L.patch out i = EmissionBanks.patch x (out, i))
    (rows : RowVacancySeparation x p M.first) (support : BindingSupport D M)
    (A : AdmittedEnclosure E) (R : AdmittedRead (lateProjection D) A)
    (ranges : ∀ j, (S.source (false, j)).space = (lateProjection D j).range)
    (headOnDyad : ∀ j, (physicalLevels S true).level 0 j * E.head = E.head * dyad E j) :
    PhysicalClockFactor.ColumnInputs E f :=
  let proj j := (show IsStarProjection (lateProjection D j) from
    ⟨(lateProjection_project D j).2, (lateProjection_project D j).1⟩)
  OpeningOccupiedRestrictions.columnInputs O B K compat patch rows support A
    (defect R proj ranges) (fun _ => rfl) (secondApart R proj ranges) (enclosed R proj ranges)
    (targetHead R proj ranges headOnDyad)

end QG.Scalar.Microscopic.PhysicalSecondColumns
