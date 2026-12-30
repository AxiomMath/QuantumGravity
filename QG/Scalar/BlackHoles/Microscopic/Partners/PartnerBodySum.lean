import QG.Canonical.BlackHoles.PartnerWalk
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitHilbert

/-! The physical body sum with the partner present exactly above its
grid threshold. Each retained body axis carries the full original Fock
space. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition QG.Witness
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Microscopic

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting} (d : Mesh s)
variable {μ : Measure Mat3} (D : PartnerFrame.Data s μ)

/-- Above threshold one copy for each partner row, and below threshold
exactly one copy with the partner absent. -/
abbrev PartnerBodyIndex := Σ m : ℕ, Fin (dimension d m) ×
  {a : Option D.Index // PartnerWalk.legal s m a}

abbrev partnerBodyHilbert : Hilbert := joint x.H (PartnerBodyIndex d D)

private def partnerBodyColumn (i : PartnerBodyIndex d D) : Iso x.H (partnerBodyHilbert x d D) where
  toLinearMap := lp.lsingle (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 i
  norm_map' := lp.norm_single (E := fun _ : PartnerBodyIndex d D => x.H.E)
    (by norm_num : 0 < (2 : ENNReal)) i

/-- The canonical body map on legal addresses. Illegal addresses give
the zero operator, including a present partner at the ground level. -/
def partnerBody : PartnerWalk.Body x (partnerBodyHilbert x d D) d D :=
  fun m j a => if h : PartnerWalk.legal s m a then
    (partnerBodyColumn x d D ⟨m,j,⟨a,h⟩⟩).toContinuousLinearMap else 0

private theorem ground_legal : PartnerWalk.legal s 0 (none : Option D.Index) := by
  change IdleLaw.mass s 0 ≤ threshold s
  rw [show IdleLaw.mass s 0 = 0 by simp [IdleLaw.mass]]
  unfold threshold r
  positivity

/-- The unique ground leg used for extracting the real emitted field. -/
def partnerEmpty : Iso x.H (partnerBodyHilbert x d D) :=
  partnerBodyColumn x d D ⟨0,⟨0, by simp [visit_dimension_zero]⟩,⟨none,ground_legal D⟩⟩

theorem partnerBody_ground (j : Fin (dimension d 0)) :
    partnerBody x d D 0 j none = (partnerEmpty x d D).toContinuousLinearMap := by
  rw [partnerBody, dite_eq_left (ground_legal D), partnerEmpty]
  have h : j.val < 1 := j.isLt.trans_eq (visit_dimension_zero d)
  have he : j = ⟨0, by simp [visit_dimension_zero]⟩ := Fin.ext (by change j.val = 0; omega)
  subst j
  rfl

theorem partnerBody_invalid (m : ℕ) (j : Fin (dimension d m)) (a : Option D.Index)
    (h : ¬PartnerWalk.legal s m a) : partnerBody x d D m j a = 0 := by
  rw [partnerBody, dite_eq_right h]

theorem partnerBody_norm (m : ℕ) (j : Fin (dimension d m)) (a : Option D.Index)
    (h : PartnerWalk.legal s m a) (v : x.H.E) :
    ‖partnerBody x d D m j a v‖ = ‖v‖ := by
  rw [partnerBody, dite_eq_left h]
  exact (partnerBodyColumn x d D ⟨m,j,⟨a,h⟩⟩).norm_map v

theorem partnerBody_separate (m n : ℕ) (j : Fin (dimension d m)) (k : Fin (dimension d n))
    (a b : Option D.Index) (h : (m,j.val,a) ≠ (n,k.val,b)) (v u : x.H.E) :
    ⟪partnerBody x d D m j a v, partnerBody x d D n k b u⟫_ℂ = 0 := by
  by_cases ha : PartnerWalk.legal s m a
  · by_cases hb : PartnerWalk.legal s n b
    · rw [partnerBody, dite_eq_left ha, partnerBody, dite_eq_left hb]
      let i : PartnerBodyIndex d D := ⟨m,j,⟨a,ha⟩⟩
      let l : PartnerBodyIndex d D := ⟨n,k,⟨b,hb⟩⟩
      have hne : i ≠ l := fun he => h (congrArg (fun q : PartnerBodyIndex d D =>
        (q.1,q.2.1.val,q.2.2.val)) he)
      change ⟪lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 i v, lp.single 2 l u⟫_ℂ = 0
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hne, inner_zero_right]
    · rw [partnerBody_invalid x d D n k b hb, zero_apply, inner_zero_right]
  · rw [partnerBody_invalid x d D m j a ha, zero_apply, inner_zero_left]

theorem partnerBody_dense :
    Dense (Submodule.span ℂ (⋃ m, ⋃ j, ⋃ a, Set.range (partnerBody x d D m j a)) :
      Set (partnerBodyHilbert x d D).E) := by
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
    (Filter.Eventually.of_forall fun f => Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_)
  refine Set.mem_iUnion.mpr ⟨i.1, Set.mem_iUnion.mpr ⟨i.2.1, Set.mem_iUnion.mpr
    ⟨i.2.2.val, v i, ?_⟩⟩⟩
  rw [partnerBody, dite_eq_left i.2.2.property]
  obtain ⟨m, j, a, ha⟩ := i
  rfl

/-- Between contacts the same free field operator acts independently
on every body level and carried partner label. -/
def partnerBodyFree (S : Unitary x.H x.H) :
    Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D) where
  toLinearEquiv :=
    { (amplify (PartnerBodyIndex d D) (unitaryOp S)).toLinearMap with
      invFun := amplify (PartnerBodyIndex d D) (unitaryOp S.symm)
      left_inv := fun v => lp.ext (funext fun i => S.symm_apply_apply (v i))
      right_inv := fun v => lp.ext (funext fun i => S.apply_symm_apply (v i)) }
  norm_map' := amplifyUnit S

theorem partnerBodyFree_column (S : Unitary x.H x.H) (m : ℕ) (j : Fin (dimension d m))
    (a : Option D.Index) (v : x.H.E) :
    partnerBodyFree x d D S (partnerBody x d D m j a v) =
      partnerBody x d D m j a (S v) := by
  by_cases ha : PartnerWalk.legal s m a
  · simp only [partnerBody, dite_eq_left ha]
    let l : PartnerBodyIndex d D := ⟨m,j,⟨a,ha⟩⟩
    apply lp.ext
    funext i
    change S (lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 l v i) =
      lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 l (S v) i
    by_cases h : i = l
    · subst i
      simp
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]
  · rw [partnerBody_invalid x d D m j a ha]
    simp

end QG.Scalar.Microscopic
