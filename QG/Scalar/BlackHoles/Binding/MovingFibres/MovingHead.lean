import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion

/-! Take the orthogonal norm sum of the prescribed transfers between full
old and late block ranges. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Binding.MovingHead

open private space space_orthogonal level_id level_apply_ne from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

variable {H : Hilbert} (A B : ShiftLevels H ℕ)

abbrev source (j : ℕ) := space A (0, j)

/-- The transfer must be onto the full corresponding late block. -/
abbrev Transfer := ∀ j, source A j ≃ₗᵢ[ℂ] source B j

private def embed (L : Transfer A B) (j : ℕ) : source A j →ₗᵢ[ℂ] H.E :=
  (source B j).subtypeₗᵢ.comp (L j).toLinearIsometry

private theorem target_orthogonal (L : Transfer A B) :
    OrthogonalFamily ℂ (fun j => ↥(source A j)) (embed A B L) := by
  intro i j hij u v
  exact Submodule.isOrtho_iff_inner_eq.mp
    ((space_orthogonal B (show ((0, i) : ℕ × ℕ) ≠ (0, j) from fun h => hij (congrArg Prod.snd h))))
    (L i u).val (L i u).property (L j v).val (L j v).property

private def synth (L : Transfer A B) : lp (fun j => ↥(source A j)) 2 →ₗᵢ[ℂ] H.E :=
  (target_orthogonal A B L).linearIsometry

private abbrev input : Transfer A A := fun _ => LinearIsometryEquiv.refl ℂ _

private theorem synthesis_project (L : Transfer A B) (v : H.E) (j : ℕ) :
    embed A B L j ((synth A B L).toContinuousLinearMap.adjoint v j) =
      B.level 0 j v := by
  let P := B.level 0 j
  let E := embed A B L j
  let T := (synth A B L).toContinuousLinearMap
  let z := T.adjoint v j
  have hv : P v ∈ source B j := ⟨v, rfl⟩
  let y := (L j).symm ⟨P v, hv⟩
  have hy : E y = P v := congrArg Subtype.val ((L j).apply_symm_apply ⟨P v, hv⟩)
  have he : z = y := by
    apply ext_inner_left ℂ
    intro u
    calc
      ⟪u, z⟫_ℂ = ⟪lp.single 2 j u, T.adjoint v⟫_ℂ :=
        (lp.inner_single_left (𝕜 := ℂ) (G := fun j => ↥(source A j)) j u (T.adjoint v)).symm
      _ = ⟪E u, v⟫_ℂ := by
        rw [T.adjoint_inner_right]
        rw [show T (lp.single 2 j u) = E u from
          (target_orthogonal A B L).linearIsometry_apply_single u]
      _ = ⟪E u, P v⟫_ℂ := by
        have hP : P (E u) = E u :=
          level_id B (0, j) (L j u).property
        have h := P.adjoint_inner_left v (E u)
        rwa [show P.adjoint = P from (B.projection 0 j).1.star_eq, hP] at h
      _ = ⟪u, y⟫_ℂ := by rw [← hy, E.inner_map_map]
  change E z = P v
  rw [he, hy]

variable (L : Transfer A B)

/-- The full old-to-late partial isometry, extended by zero on the
orthogonal complement of the old image. -/
def head : Op H :=
  (synth A B L).toContinuousLinearMap.comp (synth A A (input A)).toContinuousLinearMap.adjoint

theorem head_sum (v : H.E) :
    HasSum (fun j => (L j ⟨A.level 0 j v, ⟨v, rfl⟩⟩).val) (head A B L v) := by
  refine ((target_orthogonal A B L).hasSum_linearIsometry
    ((synth A A (input A)).toContinuousLinearMap.adjoint v)).congr_fun fun j => ?_
  let a := ((synth A A (input A)).toContinuousLinearMap.adjoint v j)
  have he : (⟨A.level 0 j v, ⟨v, rfl⟩⟩ : source A j) = a :=
    Subtype.ext (synthesis_project A A (input A) v j).symm
  exact congrArg (fun w : source A j => (L j w).val) he

theorem head_apply_block (j : ℕ) (u : source A j) :
    head A B L u.val = (L j u).val := by
  refine (head_sum A B L u.val).unique ?_
  have ho (i : ℕ) (hi : i ≠ j) :
      (L i ⟨A.level 0 i u.val, ⟨u.val, rfl⟩⟩).val = 0 := by
    have hz := level_apply_ne A (show ((0, i) : ℕ × ℕ) ≠ (0, j) from
      fun h => hi (congrArg Prod.snd h)) u
    have he : (⟨A.level 0 i u.val, ⟨u.val, rfl⟩⟩ : source A i) = 0 := Subtype.ext hz
    rw [he, map_zero, Submodule.coe_zero]
  have h := hasSum_single (f := fun i => (L i ⟨A.level 0 i u.val, ⟨u.val, rfl⟩⟩).val) j ho
  have he : (⟨A.level 0 j u.val, ⟨u.val, rfl⟩⟩ : source A j) = u :=
    Subtype.ext (level_id A (0, j) u.property)
  rwa [he] at h

private theorem isometry_adjoint (L : Transfer A B) :
    (synth A B L).toContinuousLinearMap.adjoint.comp (synth A B L).toContinuousLinearMap = 1 :=
  (synth A B L).adjoint_comp_self

theorem late_sum (v : H.E) :
    HasSum (fun j => B.level 0 j v) ((head A B L * (head A B L).adjoint) v) := by
  let S := (synth A B L).toContinuousLinearMap
  let R := (synth A A (input A)).toContinuousLinearMap
  have he : head A B L * (head A B L).adjoint = S.comp S.adjoint := by
    change (S.comp R.adjoint).comp (S.comp R.adjoint).adjoint = _
    rw [adjoint_comp, adjoint_adjoint, comp_assoc S, ← comp_assoc R.adjoint,
      isometry_adjoint A A (input A)]
    rfl
  rw [he]
  exact ((target_orthogonal A B L).hasSum_linearIsometry (S.adjoint v)).congr_fun
    (fun j => (synthesis_project A B L v j).symm)

theorem head_norm (P : Op H) (hP : ∀ v, HasSum (fun j => A.level 0 j v) (P v)) (v : H.E) :
    ‖head A B L v‖ = ‖P v‖ := by
  let R := synth A A (input A)
  let u := R.toContinuousLinearMap.adjoint v
  have he : R u = P v :=
    (((target_orthogonal A A (input A)).hasSum_linearIsometry u).congr_fun
      (fun j => (synthesis_project A A (input A) v j).symm)).unique (hP v)
  change ‖synth A B L u‖ = _
  rw [(synth A B L).norm_map, ← he, R.norm_map]

theorem on_block (j : ℕ) :
    B.level 0 j * head A B L = head A B L * A.level 0 j := by
  ext v
  let R := (synth A A (input A)).toContinuousLinearMap
  let u := R.adjoint v
  have hproj (i : ℕ) : B.level 0 j (embed A B L i (u i)) =
      embed A B L i ((R.adjoint (A.level 0 j v)) i) := by
    by_cases hij : i = j
    · subst i
      have h₁ := synthesis_project A A (input A) (A.level 0 j v) j
      change ((R.adjoint (A.level 0 j v)) j).val = (A.level 0 j * A.level 0 j) v at h₁
      have hc : (R.adjoint (A.level 0 j v)) j = u j := by
        apply Subtype.ext
        rw [h₁, (A.projection 0 j).2]
        exact (synthesis_project A A (input A) v j).symm
      rw [hc]
      exact level_id B (0, j) (L j (u j)).property
    · have h₁ := synthesis_project A A (input A) (A.level 0 j v) i
      change ((R.adjoint (A.level 0 j v)) i).val = (A.level 0 i * A.level 0 j) v at h₁
      have hc : (R.adjoint (A.level 0 j v)) i = 0 := by
        apply Subtype.ext
        rw [h₁, A.apart (show ((0, i) : ℕ × ℕ) ≠ (0, j) from fun h => hij (congrArg Prod.snd h)),
          zero_apply]
        rfl
      rw [hc, map_zero]
      exact level_apply_ne B (show ((0, j) : ℕ × ℕ) ≠ (0, i) from
        fun h => hij (congrArg Prod.snd h).symm) (L i (u i))
  have hs (w : H.E) :
      HasSum (fun i => embed A B L i (R.adjoint w i)) (head A B L w) :=
    (target_orthogonal A B L).hasSum_linearIsometry _
  exact (((hs v).mapL (B.level 0 j)).congr_fun
    (fun i => (hproj i).symm)).unique (hs (A.level 0 j v))

/-- Build the full occupied completion from the actual blockwise
surjective isometries and the old projection sum. -/
def completion (P : Op H) (hP : IsStarProjection P)
    (hSum : ∀ v, HasSum (fun j => A.level 0 j v) (P v)) :
    MovingCompletion.Data H where
  image := P
  project := hP
  head := head A B L
  headNorm := head_norm A B L P hSum
  old := A
  late := B
  oldSum := hSum
  lateSum := late_sum A B L
  onBlock := on_block A B L

end QG.Scalar.Binding.MovingHead
