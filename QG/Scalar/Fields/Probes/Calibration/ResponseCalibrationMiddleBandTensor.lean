import QG.Scalar.Laboratory.Dials.DialOrderedBlockSpan
import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand

/-! Complete one-body band families generate the supported ordered block. -/

noncomputable section
set_option maxHeartbeats 900000
open Filter MeasureTheory Set QG.Recognition
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory
open private dialOrderedPoint_inner from QG.Scalar.Laboratory.Dials.DialOrderedSector

private def middle_bandToScreen (A : Set Space3) : faceOneBodyBand A →L[ℂ] dialScreen :=
  (faceOneBodyBand A).subtypeL.codRestrict dialScreen fun x => x.property.1

private theorem middle_prod_inner_update {n : ℕ} (g f : Fin n → dialScreen)
    (j : Fin n) (x : dialScreen) :
    ⟪dialOrderedPoint n g, dialOrderedPoint n (Function.update f j x)⟫_ℂ =
      ⟪g j, x⟫_ℂ * ∏ t ∈ (Finset.univ : Finset (Fin n)).erase j, ⟪g t, f t⟫_ℂ := by
  calc
    _ = ∏ t, ⟪g t, Function.update f j x t⟫_ℂ := dialOrderedPoint_inner n g _
    _ = ⟪g j, Function.update f j x j⟫_ℂ *
        ∏ t ∈ (Finset.univ : Finset (Fin n)).erase j, ⟪g t, Function.update f j x t⟫_ℂ :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ = _ := ?_
  rw [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

private theorem middle_orderedPoint_norm {n : ℕ} (f : Fin n → dialScreen) :
    ‖dialOrderedPoint n f‖ = ∏ j, ‖f j‖ := by
  have h : (↑(‖dialOrderedPoint n f‖ ^ 2) : ℂ) = ↑((∏ j, ‖f j‖) ^ 2) := calc
    _ = ⟪dialOrderedPoint n f, dialOrderedPoint n f⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (dialOrderedPoint n f)).symm
    _ = ∏ j, ⟪f j, f j⟫_ℂ := dialOrderedPoint_inner n f f
    _ = ∏ j, (↑(‖f j‖ ^ 2) : ℂ) := Finset.prod_congr rfl fun j _ => by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f j)
    _ = _ := by rw [← Complex.ofReal_prod, Finset.prod_pow]
  have hs := Complex.ofReal_injective h
  exact le_antisymm (le_of_sq_le_sq hs.le (Finset.prod_nonneg fun j _ => norm_nonneg (f j)))
    (le_of_sq_le_sq hs.ge (norm_nonneg _))

private def middle_orderedUpdate {n : ℕ} (f : Fin n → dialScreen) (j : Fin n) :
    dialScreen →L[ℂ] dialOrderedSpace n := by
  let T : dialScreen →ₗ[ℂ] dialOrderedSpace n :=
    { toFun := fun x => dialOrderedPoint n (Function.update f j x)
      map_add' := fun x y => eqByTotal (dialOrderedPoint_total n) fun g => by
        simp only [inner_add_right, middle_prod_inner_update, add_mul]
      map_smul' := fun c x => eqByTotal (dialOrderedPoint_total n) fun g => by
        simp only [inner_smul_right, middle_prod_inner_update, RingHom.id_apply, mul_assoc] }
  refine T.mkContinuous (∏ t ∈ (Finset.univ : Finset (Fin n)).erase j, ‖f t‖) fun x => ?_
  change ‖dialOrderedPoint n (Function.update f j x)‖ ≤ _
  rw [middle_orderedPoint_norm]
  conv_lhs =>
    rw [← Finset.mul_prod_erase _ (fun t => ‖Function.update f j x t‖) (Finset.mem_univ j),
      Function.update_self, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg x)
  exact Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

private theorem middle_bandPoint_mem_closure {n : ℕ} {A : Fin n → Set Space3}
    {ι : Fin n → Type*} (b : ∀ j, ι j → faceOneBodyBand (A j))
    (hb : ∀ j, Dense (Submodule.span ℂ (range (b j)) : Set (faceOneBodyBand (A j))))
    (f : ∀ j, faceOneBodyBand (A j)) :
    dialOrderedPoint n (fun j => middle_bandToScreen (A j) (f j)) ∈
      (Submodule.span ℂ (range fun a : ∀ j, ι j =>
        dialOrderedPoint n (fun j => middle_bandToScreen (A j) (b j (a j))))).topologicalClosure := by
  let U := (Submodule.span ℂ (range fun a : ∀ j, ι j =>
    dialOrderedPoint n (fun j => middle_bandToScreen (A j) (b j (a j))))).topologicalClosure
  have h (s : Finset (Fin n)) (g : ∀ j, faceOneBodyBand (A j))
      (hg : ∀ j ∉ s, g j ∈ range (b j)) :
      dialOrderedPoint n (fun j => middle_bandToScreen (A j) (g j)) ∈ U := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      choose a ha using fun j => hg j (Finset.notMem_empty j)
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨a, congrArg (dialOrderedPoint n) (funext fun j => congrArg _ (ha j))⟩)
    | insert j s hj ih =>
      let T := (middle_orderedUpdate (fun t => middle_bandToScreen (A t) (g t)) j).comp
        (middle_bandToScreen (A j))
      have hRep (x : faceOneBodyBand (A j)) :
          T x = dialOrderedPoint n (fun t => middle_bandToScreen (A t) (Function.update g j x t)) := by
        change dialOrderedPoint n
          (Function.update (fun t => middle_bandToScreen (A t) (g t)) j (middle_bandToScreen (A j) x)) = _
        congr 1
        funext t
        by_cases ht : t = j
        · subst t
          simp only [Function.update_self]
        · simp only [Function.update_of_ne ht]
      let C := U.comap T.toLinearMap
      have hSpan : Submodule.span ℂ (range (b j)) ≤ C := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a, rfl⟩
        change T (b j a) ∈ U
        rw [hRep]
        apply ih
        intro t ht
        by_cases he : t = j
        · subst t
          exact ⟨a, (Function.update_self j (b j a) g).symm⟩
        · rw [Function.update_of_ne he]
          exact hg t (by simpa only [Finset.mem_insert, not_or] using And.intro he ht)
      have hC : IsClosed (C : Set (faceOneBodyBand (A j))) :=
        (Submodule.isClosed_topologicalClosure _).preimage T.continuous
      have hMem : g j ∈ C := closure_minimal hSpan hC (hb j (g j))
      change T (g j) ∈ U at hMem
      rwa [hRep, Function.update_eq_self] at hMem
  exact h Finset.univ f fun j hj => (hj (Finset.mem_univ j)).elim

private theorem middle_mask_mem_bandSpan {n : ℕ} {A : Fin n → Set Space3}
    (hA : ∀ j, MeasurableSet (A j)) {ι : Fin n → Type*}
    (b : ∀ j, ι j → faceOneBodyBand (A j))
    (hb : ∀ j, Dense (Submodule.span ℂ (range (b j)) : Set (faceOneBodyBand (A j))))
    (v : dialOrderedSpace n) :
    dialOrderedMask hA v ∈
      (Submodule.span ℂ (range fun a : ∀ j, ι j =>
        dialOrderedPoint n (fun j => middle_bandToScreen (A j) (b j (a j))))).topologicalClosure := by
  have hMask : dialOrderedMask hA v ∈ (dialOrderedMask hA).toLinearMap.range := ⟨v, rfl⟩
  rw [dialOrderedMask_range_eq hA] at hMask
  refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) hMask
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, rfl⟩
  let g (j : Fin n) : faceOneBodyBand (A j) :=
    ⟨(dialScreenMask (hA j) (f j) : RealFrameAmbient), by
      refine ⟨(dialScreenMask (hA j) (f j)).property, ?_⟩
      filter_upwards [dialScreenMask_rep (hA j) (f j)] with q hq hout
      rw [hq, indicator_of_notMem hout]⟩
  exact middle_bandPoint_mem_closure b hb g

end QG.Scalar.Fields
