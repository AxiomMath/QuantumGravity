import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalWalk
import QG.Recognition.Total

/-! Extending the partner packet matrix to all body legs of the original walk. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Recognition
open QG.ScalarModel.BH.IdleLaw (dimension)
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting}

private def bodyMatrix {ι : Type*} (M : ι → ι → ℂ) : Option ι → Option ι → ℂ
  | none, none => 1
  | some l, some i => M l i
  | _, _ => 0

private theorem bodyMatrix_zero {ι : Type} (M : ι → ι → ℂ) (m : ℕ) (a b : Option ι)
    (h : ¬(PartnerWalk.legal s m a ↔ PartnerWalk.legal s m b)) :
    bodyMatrix M a b = 0 := by
  cases a <;> cases b <;> simp_all [bodyMatrix, PartnerWalk.legal]

private theorem bodyMatrix_columns {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℂ)
    (h : ∀ a b, ∑ l, conj (M l a) * M l b = if a = b then 1 else 0) (a b : Option ι) :
    ∑ l, conj (bodyMatrix M l a) * bodyMatrix M l b = if a = b then 1 else 0 := by
  rw [Fintype.sum_option]
  cases a <;> cases b <;> simp [bodyMatrix, h]

private theorem bodyMatrix_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℂ)
    (h : ∀ a b, ∑ l, M a l * conj (M b l) = if a = b then 1 else 0) (a b : Option ι) :
    ∑ l, bodyMatrix M a l * conj (bodyMatrix M b l) = if a = b then 1 else 0 := by
  rw [Fintype.sum_option]
  cases a <;> cases b <;> simp [bodyMatrix, h]

namespace OriginalWalk

theorem packet_matrix_columns (P : OriginalWalk x H F s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (hV : ∀ i, V (P.ports.packet 0 i) = ∑ l, M l i • P.ports.packet 0 l)
    (a b : P.partnerFrame.Index) :
    ∑ l, conj (M l a) * M l b = if a = b then 1 else 0 := by
  have hGram := (P.ports.carries 0).1
  have h := V.inner_map_map (P.ports.packet 0 a) (P.ports.packet 0 b)
  simp_rw [hV, sum_inner, inner_smul_left, inner_sum, inner_smul_right, hGram] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  simpa only [hGram] using h

theorem packet_matrix_rows (P : OriginalWalk x H F s)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (h : ∀ a b, ∑ l, conj (M l a) * M l b = if a = b then 1 else 0)
    (a b : P.partnerFrame.Index) :
    ∑ l, M a l * conj (M b l) = if a = b then 1 else 0 := by
  let A : Matrix P.partnerFrame.Index P.partnerFrame.Index ℂ := Matrix.of M
  have hCol : Aᴴ * A = 1 := Matrix.ext fun i j => by
    simpa only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      ← starRingEnd_apply] using h i j
  have hRow := congrArg (fun N : Matrix P.partnerFrame.Index P.partnerFrame.Index ℂ => N a b)
    (mul_eq_one_comm.mp hCol)
  simpa only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply,
    ← starRingEnd_apply] using hRow

private theorem body_inner (P : OriginalWalk x H F s) (m n : ℕ)
    (j : Fin (dimension P.d m)) (k : Fin (dimension P.d n))
    (a b : Option P.partnerFrame.Index) (v u : x.H.E) :
    ⟪P.transport.body m j a v, P.transport.body n k b u⟫_ℂ =
      if (m, j.val) = (n, k.val) ∧ a = b ∧ PartnerWalk.legal s m a then ⟪v, u⟫_ℂ else 0 := by
  by_cases h : (m, j.val, a) = (n, k.val, b)
  · have he : m = n ∧ j.val = k.val ∧ a = b := by simpa only [Prod.mk.injEq] using h
    obtain ⟨rfl, hk, rfl⟩ := he
    obtain rfl : j = k := Fin.ext hk
    by_cases ha : PartnerWalk.legal s m a
    · let L : x.H.E →ₗᵢ[ℂ] P.transport.K.E :=
        ⟨(P.transport.body m j a).toLinearMap, P.transport.isometry m j a ha⟩
      simp only [ha, and_true, ite_true]
      exact L.inner_map_map v u
    · simp [ha, P.transport.invalid m j a ha]
  · have he : ¬((m, j.val) = (n, k.val) ∧ a = b ∧ PartnerWalk.legal s m a) := by
      rintro ⟨hjk, hab, _⟩
      obtain ⟨hm, hj⟩ := Prod.mk.inj hjk
      exact h (by simp [hm, hj, hab])
    rw [ite_eq_right he, P.transport.separate m n j k a b h v u]

private abbrev BodyIndex (P : OriginalWalk x H F s) :=
  Σ m : ℕ, Fin (dimension P.d m) × Option P.partnerFrame.Index × x.H.E

private def bodyColumn (P : OriginalWalk x H F s) (z : BodyIndex P) : P.transport.K.E :=
  P.transport.body z.1 z.2.1 z.2.2.1 z.2.2.2

private def mixedBody (P : OriginalWalk x H F s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (z : BodyIndex P) : P.transport.K.E :=
  ∑ l, bodyMatrix M l z.2.2.1 • P.transport.body z.1 z.2.1 l (V z.2.2.2)

private theorem bodyColumn_total (P : OriginalWalk x H F s) : Total (bodyColumn P) := by
  apply (totalSpan _).mpr
  apply P.transport.dense.mono
  apply Submodule.span_mono
  simp only [Set.iUnion_subset_iff]
  rintro m j a _ ⟨v, rfl⟩
  exact ⟨⟨m, j, a, v⟩, rfl⟩

private theorem mixedBody_gram (P : OriginalWalk x H F s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (hCol : ∀ a b, ∑ l, conj (bodyMatrix M l a) * bodyMatrix M l b = if a = b then 1 else 0) :
    Matrix.gram ℂ (bodyColumn P) = Matrix.gram ℂ (mixedBody P V M) := by
  apply Matrix.ext
  rintro ⟨m, j, a, v⟩ ⟨n, k, b, u⟩
  simp only [Matrix.gram_apply, bodyColumn, mixedBody]
  by_cases hBlock : (m, j.val) = (n, k.val)
  · obtain ⟨rfl, hk⟩ := Prod.mk.inj hBlock
    obtain rfl : j = k := Fin.ext hk
    have hInner (l : Option P.partnerFrame.Index) :
        ⟪P.transport.body m j l (V v),
          ∑ q, bodyMatrix M q b • P.transport.body m j q (V u)⟫_ℂ =
          if PartnerWalk.legal s m l then bodyMatrix M l b * ⟪v, u⟫_ℂ else 0 := by
      simp only [inner_sum, inner_smul_right, body_inner, V.inner_map_map, true_and]
      rw [Finset.sum_eq_single l]
      · by_cases hl : PartnerWalk.legal s m l <;> simp [hl]
      · intro q _ hq
        simp [Ne.symm hq]
      · simp
    simp only [sum_inner, inner_smul_left, hInner, body_inner, true_and]
    have hTerm (l : Option P.partnerFrame.Index) :
        conj (bodyMatrix M l a) *
          (if PartnerWalk.legal s m l then bodyMatrix M l b * ⟪v,u⟫_ℂ else 0) =
        if PartnerWalk.legal s m a then
          (conj (bodyMatrix M l a) * bodyMatrix M l b) * ⟪v,u⟫_ℂ else 0 := by
      by_cases h : PartnerWalk.legal s m l ↔ PartnerWalk.legal s m a
      · simp only [h]
        split_ifs <;> simp [mul_assoc]
      · simp [bodyMatrix_zero M m l a h]
    simp_rw [hTerm]
    by_cases ha : PartnerWalk.legal s m a
    · simp only [ha, and_true, ite_true, ← Finset.sum_mul, hCol, ite_mul, one_mul, zero_mul]
    · simp [ha]
  · simp [body_inner, hBlock]

private theorem undo_mixedBody (P : OriginalWalk x H F s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (hRow : ∀ a b, ∑ l, bodyMatrix M a l * conj (bodyMatrix M b l) = if a = b then 1 else 0)
    (m : ℕ) (j : Fin (dimension P.d m)) (a : Option P.partnerFrame.Index) (v : x.H.E) :
    (∑ i, conj (bodyMatrix M a i) • mixedBody P V M ⟨m, j, i, V.symm v⟩) =
      P.transport.body m j a v := by
  simp only [mixedBody, V.apply_symm_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, mul_comm (conj (bodyMatrix M a _)), hRow]
  rw [Finset.sum_eq_single a]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

/-- The action on the original resident subspaces, including the
zero columns at illegal labels, and its two coefficient reads. -/
structure BodyAction (P : OriginalWalk x H F s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (T : Unitary P.transport.K P.transport.K) : Prop where
  vacant : ∀ m j v, T (P.transport.body m j none v) = P.transport.body m j none (V v)
  carried : ∀ m j i v, T (P.transport.body m j (some i) v) =
    ∑ l, M l i • P.transport.body m j (some l) (V v)
  readVacant : ∀ m j v, (P.transport.body m j none).adjoint (T v) =
    V ((P.transport.body m j none).adjoint v)
  readCarried : ∀ m j l v, (P.transport.body m j (some l)).adjoint (T v) =
    ∑ i, M l i • V ((P.transport.body m j (some i)).adjoint v)

/-- The packet action determines a unitary on the original walk and its adjoint body reads. -/
theorem exists_body_action (P : OriginalWalk x H F s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (hV : ∀ i, V (P.ports.packet 0 i) = ∑ l, M l i • P.ports.packet 0 l) :
    ∃ T : Unitary P.transport.K P.transport.K, BodyAction P V M T := by
  have hCol := packet_matrix_columns P V M hV
  have hRow := bodyMatrix_rows M (packet_matrix_rows P M hCol)
  have hTotal := bodyColumn_total P
  have hMixed : Total (mixedBody P V M) := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp hTotal).mono
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, j, a, v⟩, rfl⟩
    rw [bodyColumn, ← undo_mixedBody P V M hRow]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨m, j, i, V.symm v⟩, rfl⟩)
  obtain ⟨T, hT⟩ := totalEquiv hTotal hMixed (mixedBody_gram P V M (bodyMatrix_columns M hCol))
  have hinv (m : ℕ) (j : Fin (dimension P.d m)) (a : Option P.partnerFrame.Index) :
      (unitaryOp T.symm).comp (P.transport.body m j a) =
        ∑ i, conj (bodyMatrix M a i) • (P.transport.body m j i).comp (unitaryOp V.symm) := by
    apply ContinuousLinearMap.ext
    intro v
    change T.symm (P.transport.body m j a v) = _
    apply T.injective
    rw [T.apply_symm_apply]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      map_sum, map_smul]
    exact (undo_mixedBody P V M hRow m j a v).symm.trans
      (Finset.sum_congr rfl fun i _ => congrArg (conj (bodyMatrix M a i) • ·)
        (hT ⟨m, j, i, V.symm v⟩).symm)
  have hAdj (m : ℕ) (j : Fin (dimension P.d m)) (a : Option P.partnerFrame.Index) :
      (P.transport.body m j a).adjoint.comp (unitaryOp T) =
        ∑ i, bodyMatrix M a i • (unitaryOp V).comp (P.transport.body m j i).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (hinv m j a)
    have hTadj : (unitaryOp T.symm).adjoint = unitaryOp T := T.symm.adjoint_eq_symm
    have hVadj : (unitaryOp V.symm).adjoint = unitaryOp V := V.symm.adjoint_eq_symm
    simpa only [ContinuousLinearMap.adjoint_comp, hTadj, hVadj, map_sum, map_smulₛₗ,
      starRingEnd_apply, star_star] using h
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro m j v
    simpa [bodyColumn, mixedBody, Fintype.sum_option, bodyMatrix] using hT ⟨m, j, none, v⟩
  · intro m j i v
    simpa [bodyColumn, mixedBody, Fintype.sum_option, bodyMatrix] using hT ⟨m, j, some i, v⟩
  · intro m j v
    simpa [sum_apply, Fintype.sum_option, bodyMatrix, unitaryOp] using
      DFunLike.congr_fun (hAdj m j none) v
  · intro m j l v
    simpa [sum_apply, Fintype.sum_option, bodyMatrix, unitaryOp] using
      DFunLike.congr_fun (hAdj m j (some l)) v

end OriginalWalk

variable {w : Field x} {f : Factors x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}

private theorem packet_matrix_columns (P : Opening B s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (hV : ∀ i, V (P.ports.packet 0 i) = ∑ l, M l i • P.ports.packet 0 l)
    (a b : P.partnerFrame.Index) :
    ∑ l, conj (M l a) * M l b = if a = b then 1 else 0 :=
  OriginalWalk.packet_matrix_columns (OriginalWalk.ofOpening P) V M hV a b

private theorem packet_matrix_rows (P : Opening B s)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (h : ∀ a b, ∑ l, conj (M l a) * M l b = if a = b then 1 else 0)
    (a b : P.partnerFrame.Index) :
    ∑ l, M a l * conj (M b l) = if a = b then 1 else 0 :=
  OriginalWalk.packet_matrix_rows (OriginalWalk.ofOpening P) M h a b

/-- The resident action interface on an installed opening. -/
structure BodyAction (P : Opening B s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (T : Unitary P.transport.K P.transport.K) : Prop where
  vacant : ∀ m j v, T (P.transport.body m j none v) = P.transport.body m j none (V v)
  carried : ∀ m j i v, T (P.transport.body m j (some i) v) =
    ∑ l, M l i • P.transport.body m j (some l) (V v)
  readVacant : ∀ m j v, (P.transport.body m j none).adjoint (T v) =
    V ((P.transport.body m j none).adjoint v)
  readCarried : ∀ m j l v, (P.transport.body m j (some l)).adjoint (T v) =
    ∑ i, M l i • V ((P.transport.body m j (some i)).adjoint v)

theorem BodyAction.toOriginalWalk {P : Opening B s} {V : Unitary x.H x.H}
    {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
    {T : Unitary P.transport.K P.transport.K} (act : BodyAction P V M T) :
    OriginalWalk.BodyAction (OriginalWalk.ofOpening P) V M T :=
  ⟨act.vacant, act.carried, act.readVacant, act.readCarried⟩

/-- Extend the installed packet action using the original resident subspaces. -/
theorem exists_body_action (P : Opening B s) (V : Unitary x.H x.H)
    (M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ)
    (hV : ∀ i, V (P.ports.packet 0 i) = ∑ l, M l i • P.ports.packet 0 l) :
    ∃ T : Unitary P.transport.K P.transport.K, BodyAction P V M T := by
  obtain ⟨T, act⟩ := OriginalWalk.exists_body_action (OriginalWalk.ofOpening P) V M hV
  exact ⟨T, ⟨act.vacant, act.carried, act.readVacant, act.readCarried⟩⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
