import QG.Canonical.BlackHoles.BindingRanges
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The unilateral shifts of Volume V, in `sp:V:Ushift` and `sp:V:orbitlaw`. -/

noncomputable section

open scoped Classical InnerProductSpace
open QG.ScalarModel

namespace QG.Scalar.Binding

/-- The projections and isometric equivalences between successive physical copies. -/
structure ShiftLevels (H : Hilbert) (ι : Type) where
  level : ℕ → ι → Op H
  projection : ∀ j i, BH.Body.project (level j i)
  apart : Pairwise (fun p q : ℕ × ι => level p.1 p.2 * level q.1 q.2 = 0)
  successor : ∀ j i, LinearMap.range (level j i).toLinearMap ≃ₗᵢ[ℂ]
    LinearMap.range (level (j + 1) i).toLinearMap

namespace ShiftLevels

variable {H : Hilbert} {ι : Type} (A : ShiftLevels H ι)

private def space (p : ℕ × ι) : Submodule ℂ H.E := (A.level p.1 p.2).toLinearMap.range

private theorem level_id (p : ℕ × ι) {v : H.E} (hv : v ∈ A.space p) :
    A.level p.1 p.2 v = v := by
  rcases hv with ⟨w, rfl⟩
  exact congrArg (fun f : Op H => f w) (A.projection p.1 p.2).2

private theorem space_closed (p : ℕ × ι) : IsClosed (A.space p : Set H.E) := by
  convert isClosed_eq (A.level p.1 p.2).continuous continuous_id using 1
  ext v
  exact ⟨A.level_id p, fun hv => ⟨v, hv⟩⟩

private instance space_complete (p : ℕ × ι) : CompleteSpace (A.space p) := by
  let : IsClosed (A.space p : Set H.E) := A.space_closed p
  exact IsClosed.completeSpace_coe

private theorem level_starProjection (p : ℕ × ι) :
    A.level p.1 p.2 = (A.space p).starProjection := by
  obtain ⟨_, he⟩ := isStarProjection_iff_eq_starProjection_range.mp
    (show IsStarProjection (A.level p.1 p.2) from ⟨(A.projection p.1 p.2).2, (A.projection p.1 p.2).1⟩)
  exact he

private theorem level_apply_ne {p q : ℕ × ι} (h : p ≠ q) (v : A.space q) :
    A.level p.1 p.2 v = 0 := by
  rcases v with ⟨v, w, rfl⟩
  exact congrArg (fun f : Op H => f w) (A.apart h)

private theorem space_orthogonal {p q : ℕ × ι} (h : p ≠ q) : A.space p ⟂ A.space q := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro v ⟨w, rfl⟩ z hz
  have he := (A.level p.1 p.2).adjoint_inner_right w z
  rw [show (A.level p.1 p.2).adjoint = A.level p.1 p.2 from (A.projection p.1 p.2).1.star_eq,
    A.level_apply_ne h ⟨z, hz⟩, inner_zero_right] at he
  exact he.symm

private def total : Submodule ℂ H.E := (⨆ p : ℕ × ι, A.space p).topologicalClosure

private theorem space_le_total (p : ℕ × ι) : A.space p ≤ A.total :=
  (le_iSup A.space p).trans (Submodule.le_topologicalClosure _)

private instance total_complete : CompleteSpace A.total := by
  let : IsClosed (A.total : Set H.E) := Submodule.isClosed_topologicalClosure _
  exact IsClosed.completeSpace_coe

private theorem mem_complement_iff (v : H.E) : v ∈ A.totalᗮ ↔ ∀ j i, A.level j i v = 0 := by
  rw [total, Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  constructor
  · intro h j i
    rw [A.level_starProjection (j, i), Submodule.starProjection_apply_eq_zero_iff]
    exact h (j, i)
  · intro h p
    rw [← Submodule.starProjection_apply_eq_zero_iff, ← A.level_starProjection]
    exact h _ _

-- The none summand is the orthogonal complement. The other summands keep their
-- actual projection ranges throughout the construction.
private def component : Option (ℕ × ι) → Submodule ℂ H.E
  | none => A.totalᗮ
  | some p => A.space p

private instance component_complete (p : Option (ℕ × ι)) : CompleteSpace (A.component p) := by
  cases p with
  | none =>
    change CompleteSpace A.totalᗮ
    let : IsClosed (A.totalᗮ : Set H.E) := Submodule.isClosed_orthogonal _
    exact IsClosed.completeSpace_coe
  | some p => exact A.space_complete p

private theorem component_orthogonal {p q : Option (ℕ × ι)} (h : p ≠ q) :
    A.component p ⟂ A.component q := by
  cases p with
  | none =>
    cases q with
    | none => exact (h rfl).elim
    | some q =>
      apply Submodule.isOrtho_comm.mp
      apply Submodule.isOrtho_iff_le.mpr
      exact (A.space_le_total q).trans (Submodule.le_orthogonal_orthogonal _)
  | some p =>
    cases q with
    | none =>
      apply Submodule.isOrtho_iff_le.mpr
      exact (A.space_le_total p).trans (Submodule.le_orthogonal_orthogonal _)
    | some q =>
      exact A.space_orthogonal (fun hpq => h (congrArg some hpq))

private theorem sourceOrthogonal :
    OrthogonalFamily ℂ (fun p => A.component p) (fun p => (A.component p).subtypeₗᵢ) :=
  OrthogonalFamily.of_pairwise fun _ _ => A.component_orthogonal

private theorem sourceTotal : IsHilbertSum ℂ (fun p => A.component p)
    (fun p => (A.component p).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal (𝕜 := ℂ) A.component A.sourceOrthogonal ?_
  rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := A.total)]
  apply sup_le
  · apply Submodule.topologicalClosure_mono
    apply iSup_le
    intro p
    exact le_iSup A.component (some p)
  · exact (le_iSup A.component none).trans (Submodule.le_topologicalClosure _)

private def advance : Option (ℕ × ι) → Option (ℕ × ι)
  | none => none
  | some (j, i) => some (j + 1, i)

private theorem advance_injective : Function.Injective (advance (ι := ι)) := by
  rintro (_ | ⟨j,i⟩) (_ | ⟨k,l⟩) h
  all_goals simp_all [advance]

private def transition (p : Option (ℕ × ι)) : A.component p ≃ₗᵢ[ℂ] A.component (advance p) :=
  match p with
  | none => LinearIsometryEquiv.refl ℂ _
  | some (j, i) => A.successor j i

private def targetInclusion (p : Option (ℕ × ι)) : A.component p →ₗᵢ[ℂ] H.E :=
  (A.component (advance p)).subtypeₗᵢ.comp (A.transition p).toLinearIsometry

private theorem targetOrthogonal :
    OrthogonalFamily ℂ (fun p => A.component p) A.targetInclusion := by
  intro p q h v w
  exact Submodule.isOrtho_iff_inner_eq.mp (A.component_orthogonal (advance_injective.ne h))
    ((A.transition p v : A.component (advance p)) : H.E) (A.transition p v).property
    ((A.transition q w : A.component (advance q)) : H.E) (A.transition q w).property

/-- Assemble the successor maps by the Hilbert sum and keep the perpendicular
complement fixed. The construction also works on arbitrary index types. -/
def shift : Iso H H :=
  A.targetOrthogonal.linearIsometry.comp A.sourceTotal.linearIsometryEquiv.toLinearIsometry

private theorem shift_on (p : Option (ℕ × ι)) (v : A.component p) :
    A.shift (v : H.E) = A.targetInclusion p v := by
  change A.targetOrthogonal.linearIsometry
    (A.sourceTotal.linearIsometryEquiv ((A.component p).subtypeₗᵢ v)) = _
  rw [← A.sourceTotal.linearIsometryEquiv_symm_apply_single v, LinearIsometryEquiv.apply_symm_apply]
  exact A.targetOrthogonal.linearIsometry_apply_single v

/-- The shift applies the supplied successor equivalence on each full level. -/
theorem shift_successor (j : ℕ) (i : ι) (v : (A.level j i).toLinearMap.range) :
    A.shift (v : H.E) = (A.successor j i v : H.E) :=
  A.shift_on (some (j, i)) v

/-- The shift fixes every vector orthogonal to all the levels. -/
theorem shift_identityOutside (v : H.E) (hv : ∀ j i, A.level j i v = 0) :
    A.shift v = v :=
  A.shift_on none ⟨v, (A.mem_complement_iff v).mpr hv⟩

/-- The adjoint shifts any successor vector back by its exact inverse equivalence. -/
theorem adjoint_successor (j : ℕ) (i : ι) (v : (A.level (j + 1) i).toLinearMap.range) :
    A.shift.toContinuousLinearMap.adjoint (v : H.E) = ((A.successor j i).symm v : H.E) := by
  let w := (A.successor j i).symm v
  have hw : A.shift (w : H.E) = (v : H.E) := by rw [A.shift_successor, LinearIsometryEquiv.apply_symm_apply]
  rw [← hw]
  exact congrArg (fun P : Op H => P (w : H.E)) A.shift.adjoint_comp_self

/-- The adjoint also fixes the orthogonal complement. -/
theorem adjoint_identityOutside (v : H.E) (hv : ∀ j i, A.level j i v = 0) :
    A.shift.toContinuousLinearMap.adjoint v = v := by
  have h := congrArg (fun P : Op H => P v) A.shift.adjoint_comp_self
  change A.shift.toContinuousLinearMap.adjoint (A.shift v) = v at h
  simpa only [A.shift_identityOutside v hv] using h

private def coordinates (v : H.E) : lp (fun p => A.component p) 2 :=
  A.sourceTotal.linearIsometryEquiv v

private theorem sourceSum (v : H.E) :
    HasSum (fun p => (A.coordinates v p : H.E)) v := by
  have h := A.sourceTotal.hasSum_linearIsometryEquiv_symm (A.coordinates v)
  change HasSum (fun p => (A.coordinates v p : H.E))
    (A.sourceTotal.linearIsometryEquiv.symm (A.sourceTotal.linearIsometryEquiv v)) at h
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

private theorem targetSum (v : H.E) :
    HasSum (fun p => A.targetInclusion p (A.coordinates v p)) (A.shift v) :=
  A.targetOrthogonal.hasSum_linearIsometry (A.coordinates v)

private theorem componentSum_coord {v : H.E} {f : ∀ p, A.component p}
    (h : HasSum (fun p => (f p : H.E)) v) (p : Option (ℕ × ι)) :
    (f p : H.E) = (A.component p).starProjection v := by
  apply HasSum.unique _ (h.mapL (A.component p).starProjection)
  have he : (A.component p).starProjection (f p) = (f p : H.E) :=
    Submodule.starProjection_eq_self_iff.mpr (f p).property
  rw [← he]
  apply hasSum_single p
  intro q hq
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (Submodule.isOrtho_iff_le.mp (A.component_orthogonal hq) (f q).property)

private theorem coordinate_eq (v : H.E) (p : ℕ × ι) :
    (A.coordinates v (some p) : H.E) = A.level p.1 p.2 v := by
  rw [A.componentSum_coord (A.sourceSum v), A.level_starProjection p]
  rfl

/-- The partial map which selects a level and applies its successor equivalence. -/
def move (j : ℕ) (i : ι) : Op H :=
  (((A.level (j + 1) i).toLinearMap.range.subtypeₗᵢ).comp
    (A.successor j i).toLinearIsometry).toContinuousLinearMap.comp
      ((A.level j i).codRestrict _ fun v => ⟨v, rfl⟩)

private theorem move_apply (j : ℕ) (i : ι) (v : H.E) :
    A.move j i v = (A.successor j i ⟨A.level j i v, ⟨v, rfl⟩⟩ : H.E) := rfl

private theorem targetInclusion_coord (v : H.E) (j : ℕ) (i : ι) :
    A.targetInclusion (some (j, i)) (A.coordinates v (some (j, i))) = A.move j i v := by
  have he : A.coordinates v (some (j, i)) = ⟨A.level j i v, ⟨v, rfl⟩⟩ :=
    Subtype.ext (A.coordinate_eq v (j, i))
  rw [he]
  rfl

/-- The output projection of a successor selects exactly the transported source level. -/
theorem projection_shift (j : ℕ) (i : ι) (v : H.E) :
    A.level (j + 1) i (A.shift v) = A.shift (A.level j i v) := by
  have hi (p : Option (ℕ × ι)) :
      A.targetInclusion p (A.coordinates v p) ∈ A.component (advance p) :=
    (A.transition p (A.coordinates v p)).property
  have he : A.level (j + 1) i (A.targetInclusion (some (j,i)) (A.coordinates v (some (j,i)))) =
      A.shift (A.level j i v) := by
    rw [A.level_id (j + 1, i) (hi (some (j,i))), ← A.coordinate_eq v (j,i), A.shift_on]
  rw [← he]
  refine ((A.targetSum v).mapL (A.level (j + 1) i)).unique (hasSum_single (some (j,i)) ?_)
  intro q hq
  cases q with
  | none => exact ((A.mem_complement_iff _).mp (hi none)) _ _
  | some q =>
    exact A.level_apply_ne (fun h => hq (advance_injective ((congrArg some h).symm)))
      ⟨_, hi (some q)⟩

/-- Conjugating a level by the assembled unilateral isometry gives its successor. -/
theorem conjugates_level (j : ℕ) (i : ι) :
    A.shift.toContinuousLinearMap * A.level j i * A.shift.toContinuousLinearMap.adjoint =
      A.level (j + 1) i := by
  let S := A.shift.toContinuousLinearMap
  let P := A.level (j + 1) i
  have hp : S * S.adjoint * P = P := by
    ext w
    let v : P.toLinearMap.range := ⟨P w, ⟨w, rfl⟩⟩
    change A.shift (A.shift.toContinuousLinearMap.adjoint (v : H.E)) = (v : H.E)
    rw [A.adjoint_successor j i v, A.shift_successor, LinearIsometryEquiv.apply_symm_apply]
  have hp' : P * (S * S.adjoint) = P := by
    change S * star S * P = P at hp
    change P * (S * star S) = P
    simpa only [star_mul, star_star, show star P = P from (A.projection (j + 1) i).1.star_eq]
      using congrArg star hp
  have hi : S * A.level j i = P * S := by
    ext v
    exact (A.projection_shift j i v).symm
  change S * A.level j i * S.adjoint = P
  rw [hi, mul_assoc, hp']

/-- Both directions fix a supplied projection into the excluded region, such as
the sectors of particle count at most two. -/
theorem fixes_excluded (L : Op H) (hL : ∀ j i, A.level j i * L = 0) :
    A.shift.toContinuousLinearMap * L = L ∧ A.shift.toContinuousLinearMap.adjoint * L = L := by
  have h (v : H.E) (j : ℕ) (i : ι) : A.level j i (L v) = 0 :=
    congrArg (fun P : Op H => P v) (hL j i)
  exact ⟨ContinuousLinearMap.ext fun v => A.shift_identityOutside (L v) (h v),
    ContinuousLinearMap.ext fun v => A.adjoint_identityOutside (L v) (h v)⟩

/-- The adjoint kills every vector in a head range. -/
theorem adjoint_head (i : ι) (v : (A.level 0 i).toLinearMap.range) :
    A.shift.toContinuousLinearMap.adjoint (v : H.E) = 0 := by
  have hz (w : H.E) : A.level 0 i (A.shift w) = 0 := by
    apply ((A.targetSum w).mapL (A.level 0 i)).unique
    have hterm (p : Option (ℕ × ι)) : A.level 0 i (A.targetInclusion p (A.coordinates w p)) = 0 := by
      cases p with
      | none => exact ((A.mem_complement_iff _).mp (A.coordinates w none).property) _ _
      | some p =>
        exact A.level_apply_ne (p := (0, i)) (q := (p.1 + 1, p.2)) (by simp)
          (A.transition (some p) (A.coordinates w (some p)))
    simp only [hterm]
    exact hasSum_zero
  apply ext_inner_left ℂ
  intro w
  rw [A.shift.toContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  rw [← A.level_id (0,i) v.property, ← (A.level 0 i).adjoint_inner_left,
    show (A.level 0 i).adjoint = A.level 0 i from (A.projection 0 i).1.star_eq]
  change ⟪A.level 0 i (A.shift w), (v : H.E)⟫_ℂ = 0
  rw [hz, inner_zero_left]

set_option maxHeartbeats 500000 in
/-- The range projector of the unilateral shift is the complement of its
entire head. The hypothesis uses the strong sum of the actual head projections. -/
theorem projector_shift (P : Op H)
    (hP : ∀ v, HasSum (fun i => A.level 0 i v) (P v)) :
    projector A.shift = 1 - P := by
  have hzero (w : H.E) (hw : ∀ i, A.level 0 i w = 0) : P w = 0 := by
    apply (hP w).unique
    simpa only [hw] using (hasSum_zero : HasSum (fun _ : ι => (0 : H.E)) 0)
  apply ContinuousLinearMap.ext
  intro v
  let Q : Op H := projector A.shift
  have h₁ := (A.sourceSum v).mapL Q
  have h₂ := (A.sourceSum v).mapL (1 - P)
  apply h₁.unique
  apply h₂.congr_fun
  intro k
  cases k with
  | none =>
    let w := (A.coordinates v none : H.E)
    have hw : ∀ j i, A.level j i w = 0 :=
      (A.mem_complement_iff w).mp (A.coordinates v none).property
    change A.shift (A.shift.toContinuousLinearMap.adjoint w) = (1 - P) w
    rw [A.adjoint_identityOutside w hw, A.shift_identityOutside w hw,
      sub_apply, one_apply_eq_self, hzero w (hw 0), sub_zero]
  | some k =>
    obtain ⟨j, i⟩ := k
    cases j with
    | zero =>
      let w : (A.level 0 i).toLinearMap.range := A.coordinates v (some (0, i))
      have hfixed : P w.val = w.val := by
        have hs : HasSum (fun k => A.level 0 k w.val) (A.level 0 i w.val) :=
          hasSum_single i fun k hk => A.level_apply_ne (p := (0, k)) (q := (0, i))
            (fun h => hk (congrArg Prod.snd h)) w
        exact ((hP w.val).unique hs).trans (A.level_id (0, i) w.property)
      change A.shift (A.shift.toContinuousLinearMap.adjoint w.val) = (1 - P) w.val
      rw [A.adjoint_head i w, map_zero, sub_apply, one_apply_eq_self, hfixed, sub_self]
    | succ j =>
      let w : (A.level (j + 1) i).toLinearMap.range := A.coordinates v (some (j + 1, i))
      have he : P w.val = 0 :=
        hzero w.val fun k => A.level_apply_ne (p := (0, k)) (q := (j+1, i)) (by simp) w
      change A.shift (A.shift.toContinuousLinearMap.adjoint w.val) = (1 - P) w.val
      rw [A.adjoint_successor j i w, A.shift_successor, LinearIsometryEquiv.apply_symm_apply,
        sub_apply, one_apply_eq_self, he, sub_zero]

/-- An action on the ambient space intertwines the chain locally when it commutes
with each source projection and with each projected successor map. -/
def LocalIntertwining (T : H.E → H.E) : Prop :=
  ∀ j i v, A.level j i (T v) = T (A.level j i v) ∧
    A.move j i (T v) = T (A.move j i v)

/-- Local intertwining passes to the entire shift for continuous additive maps,
including conjugate-linear symmetries. -/
theorem shift_intertwines (T : H.E →+ H.E) (hT : Continuous T) (hl : A.LocalIntertwining T)
    (v : H.E) : A.shift (T v) = T (A.shift v) := by
  have hd (p : Option (ℕ × ι)) : T (A.coordinates v p : H.E) ∈ A.component p := by
    cases p with
    | none =>
      apply (A.mem_complement_iff _).mpr
      intro j i
      rw [(hl j i _).1, (A.mem_complement_iff _).mp (A.coordinates v none).property j i, map_zero]
    | some p =>
      have horig := A.level_id p (A.coordinates v (some p)).property
      have hfix := (hl p.1 p.2 (A.coordinates v (some p))).1.trans (congrArg T horig)
      exact ⟨_, hfix⟩
  let d (p : Option (ℕ × ι)) : A.component p := ⟨T (A.coordinates v p : H.E), hd p⟩
  have hdsum : HasSum (fun p => (d p : H.E)) (T v) := (A.sourceSum v).map T hT
  have dcoord (p : Option (ℕ × ι)) : (A.coordinates (T v) p : H.E) = (d p : H.E) :=
    (A.componentSum_coord (A.sourceSum (T v)) p).trans (A.componentSum_coord hdsum p).symm
  apply (A.targetSum (T v)).unique
  convert (A.targetSum v).map T hT using 1
  funext p
  cases p with
  | none => exact dcoord none
  | some p =>
    change A.targetInclusion (some (p.1, p.2)) (A.coordinates (T v) (some (p.1, p.2))) = _
    rw [A.targetInclusion_coord]
    change A.move p.1 p.2 (T v) = T (A.targetInclusion (some (p.1, p.2)) (A.coordinates v (some (p.1, p.2))))
    rw [A.targetInclusion_coord]
    exact (hl p.1 p.2 v).2

/-- The projection and successor intertwinings may be checked as operator equalities. -/
theorem shift_commutes (T : Op H) (hl : ∀ j i, Commute (A.level j i) T ∧ Commute (A.move j i) T) :
    Commute A.shift.toContinuousLinearMap T := by
  show A.shift.toContinuousLinearMap * T = T * A.shift.toContinuousLinearMap
  refine ContinuousLinearMap.ext (A.shift_intertwines T.toLinearMap.toAddMonoidHom T.continuous ?_)
  intro j i v
  exact ⟨congrArg (fun P : Op H => P v) (hl j i).1.eq, congrArg (fun P : Op H => P v) (hl j i).2.eq⟩

/-- The projection onto the region excluded from all chain levels. -/
def complementProjection : Op H := A.totalᗮ.starProjection

private theorem target_none (v : H.E) :
    A.targetInclusion none (A.coordinates v none) = A.complementProjection v :=
  A.componentSum_coord (A.sourceSum v) none

/-- The forward block decomposition converges strongly on every ambient vector. -/
theorem hasSum_shift (v : H.E) :
    HasSum (fun p : Option (ℕ × ι) =>
      match p with
      | none => A.complementProjection v
      | some (j, i) => A.move j i v) (A.shift v) := by
  convert A.targetSum v using 1
  funext p
  cases p with
  | none => exact (A.target_none v).symm
  | some p => exact (A.targetInclusion_coord v p.1 p.2).symm

private theorem graph_sum {G : PartialOp H} (hG : IsClosed {p : H.E × H.E | Graph G p.1 p.2})
    {I : Type} {a b : I → H.E} {v w : H.E} (hv : HasSum a v) (hw : HasSum b w)
    (h : ∀ i, Graph G (a i) (b i)) : Graph G v w := by
  have hs : HasSum (fun i => (a i, b i)) (v, w) := hv.prodMk hw
  apply hG.mem_of_tendsto hs
  refine Filter.Eventually.of_forall fun s => ?_
  have hfin : ∀ s : Finset I, Graph G (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sum_empty, Finset.sum_empty]
      exact ⟨G.domain.zero_mem, G.map_zero⟩
    · intro i s hi hs
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      obtain ⟨ha, he⟩ := h i
      obtain ⟨hb, hb'⟩ := hs
      refine ⟨G.domain.add_mem ha hb, ?_⟩
      change G ((⟨a i, ha⟩ : G.domain) + ⟨∑ j ∈ s, a j, hb⟩) = _
      rw [G.map_add, he, hb']
  simpa only [Set.mem_ofPred_eq, Prod.fst_sum, Prod.snd_sum] using hfin s

/-- The graph on the assembled shift follows from the complementary graph and
the projected successor graphs. Closedness is needed for the infinite sum. -/
theorem shift_graph {G K : PartialOp H} (hK : IsClosed {p : H.E × H.E | Graph K p.1 p.2})
    (hperp : ∀ v w, Graph G v w → Graph K (A.complementProjection v) (A.complementProjection w))
    (hlocal : ∀ j i v w, Graph G v w → Graph K (A.move j i v) (A.move j i w))
    {v w : H.E} (h : Graph G v w) : Graph K (A.shift v) (A.shift w) := by
  apply graph_sum hK (A.hasSum_shift v) (A.hasSum_shift w)
  intro p
  cases p with
  | none => exact hperp v w h
  | some p => exact hlocal p.1 p.2 v w h

private theorem successorProjection_eq_move (j : ℕ) (i : ι) :
    A.level (j + 1) i * A.shift.toContinuousLinearMap = A.move j i := by
  ext v
  change A.level (j + 1) i (A.shift v) = A.move j i v
  rw [A.projection_shift, A.move_apply]
  exact A.shift_successor j i ⟨A.level j i v, ⟨v, rfl⟩⟩

/-- The adjoint of a projected successor is the reverse partial map on its
successor range, extended by zero on the other ranges. -/
theorem adjoint_move (j : ℕ) (i : ι) :
    (A.move j i).adjoint = A.shift.toContinuousLinearMap.adjoint * A.level (j + 1) i := by
  change star (A.move j i) = star A.shift.toContinuousLinearMap * A.level (j + 1) i
  rw [← A.successorProjection_eq_move, star_mul, (A.projection (j + 1) i).1.star_eq]

/-- The reverse block decomposition converges strongly. The head contributes zero. -/
theorem hasSum_adjoint (v : H.E) :
    HasSum (fun p : Option (ℕ × ι) =>
      match p with
      | none => A.complementProjection v
      | some (0, _) => 0
      | some (j + 1, i) => (A.move j i).adjoint v) (A.shift.toContinuousLinearMap.adjoint v) := by
  convert (A.sourceSum v).mapL A.shift.toContinuousLinearMap.adjoint using 1
  funext p
  cases p with
  | none =>
    have hi := A.adjoint_identityOutside (A.coordinates v none : H.E)
      ((A.mem_complement_iff _).mp (A.coordinates v none).property)
    exact (hi.trans (A.componentSum_coord (A.sourceSum v) none)).symm
  | some p =>
    rcases p with ⟨j, i⟩
    cases j with
    | zero => exact (A.adjoint_head i (A.coordinates v (some (0, i)))).symm
    | succ j =>
      change (A.move j i).adjoint v =
        A.shift.toContinuousLinearMap.adjoint (A.coordinates v (some (j + 1, i)) : H.E)
      rw [A.adjoint_move]
      change A.shift.toContinuousLinearMap.adjoint (A.level (j + 1) i v) =
        A.shift.toContinuousLinearMap.adjoint (A.coordinates v (some (j + 1, i)) : H.E)
      rw [A.coordinate_eq v (j + 1, i)]

/-- The reverse graph assembles from the adjoint partial maps on successors.
Head components contribute zero and the complementary graph is retained. -/
theorem adjoint_graph {G K : PartialOp H} (hK : IsClosed {p : H.E × H.E | Graph K p.1 p.2})
    (hperp : ∀ v w, Graph G v w → Graph K (A.complementProjection v) (A.complementProjection w))
    (hlocal : ∀ j i v w, Graph G v w → Graph K ((A.move j i).adjoint v) ((A.move j i).adjoint w))
    {v w : H.E} (h : Graph G v w) :
    Graph K (A.shift.toContinuousLinearMap.adjoint v) (A.shift.toContinuousLinearMap.adjoint w) := by
  apply graph_sum hK (A.hasSum_adjoint v) (A.hasSum_adjoint w)
  intro p
  cases p with
  | none => exact hperp v w h
  | some p =>
    rcases p with ⟨_ | j, i⟩
    · exact ⟨K.domain.zero_mem, K.map_zero⟩
    · exact hlocal j i v w h

private def mateAddHom {hbar : ℝ} {F : Fock H hbar} (M : Symmetries F) : H.E →+ H.E :=
  AddMonoidHom.mk' M.mate fun v w => by
    apply ext_inner_left ℂ
    intro z
    obtain ⟨u, rfl⟩ := M.involutive.surjective z
    rw [inner_add_right, M.anti, M.anti, M.anti, inner_add_right, map_add]

private theorem mate_continuous {hbar : ℝ} {F : Fock H hbar} (M : Symmetries F) :
    Continuous (mateAddHom M) := by
  have hn (v : H.E) : ‖mateAddHom M v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖M.mate v‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), M.anti]
    exact Complex.conj_re _
  refine (Isometry.of_dist_eq (f := mateAddHom M) fun v w => ?_).continuous
  rw [dist_eq_norm, ← map_sub, hn, ← dist_eq_norm]

variable {c : Constants} {x : Realized c}

/-- What the physical ranges and transitions must supply before assembling a
canonical chain. The vacuum lies in the excluded region and each action
intertwines the projected successor maps. -/
structure PhysicalIntertwining (A : ShiftLevels x.H ι) : Prop where
  vacuum : ∀ j i, A.level j i x.F.o = 0
  momentum : ∀ U : Set Space3, MeasurableSet U → A.LocalIntertwining (x.F.charge.P (Prod.snd ⁻¹' U))
  sign : A.LocalIntertwining x.θ.boundary.symmetry.sign
  mate : A.LocalIntertwining x.θ.boundary.symmetry.mate
  rotation : ∀ L : Lorentz, L.L (1, 0) = (1, 0) → A.LocalIntertwining (x.F.boost L)

/-- Package the actual direct-sum isometry as the canonical unilateral chain. -/
def chain (A : ShiftLevels x.H ι) (h : A.PhysicalIntertwining) :
    QG.Canonical.BindingRanges.Chain x ι A.shift where
  level := A.level
  projection := A.projection
  apart := A.apart
  step := A.conjugates_level
  identityOutside := A.shift_identityOutside
  momentum U hU := by
    show A.shift.toContinuousLinearMap * _ = _ * A.shift.toContinuousLinearMap
    exact ContinuousLinearMap.ext (A.shift_intertwines
      (x.F.charge.P (Prod.snd ⁻¹' U)).toLinearMap.toAddMonoidHom
      (x.F.charge.P (Prod.snd ⁻¹' U)).continuous (h.momentum U hU))
  symmetry := by
    refine ⟨A.shift_identityOutside _ h.vacuum, ?_, ?_, ?_⟩
    · exact A.shift_intertwines x.θ.boundary.symmetry.sign.toLinearEquiv.toLinearMap.toAddMonoidHom
        x.θ.boundary.symmetry.sign.continuous h.sign
    · exact A.shift_intertwines (mateAddHom x.θ.boundary.symmetry)
        (mate_continuous x.θ.boundary.symmetry) h.mate
    · intro L hL
      exact A.shift_intertwines (x.F.boost L).toLinearEquiv.toLinearMap.toAddMonoidHom
        (x.F.boost L).continuous (h.rotation L hL)

end ShiftLevels
end QG.Scalar.Binding
