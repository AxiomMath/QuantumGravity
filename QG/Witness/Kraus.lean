import QG.Witness.Squares

/-! A normal completely positive subchannel on the full algebra admits
a Kraus representation. The environment may be indexed by any set.
Square summability at each input is built into the representation. -/

noncomputable section
open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} (M : Operation H K)

private theorem gramPair (p : EventIndex H K) (u : K.E) (x : H.E) :
    ⟪(eventGram M).vector p,(eventGram M).vector ⟨u,x⟩⟫_ℂ =
      ⟪p.input,M.pull (rankOne ℂ p.test u) x⟫_ℂ :=
  QG.Kernel.inner_vector _ _ _

private def eventDual (d : (eventGram M).Space) (x : H.E) : StrongDual ℂ K.E :=
  let L : K.E →ₗ[ℂ] ℂ := {
    toFun := fun u => ⟪(eventGram M).vector ⟨u,x⟩,d⟫_ℂ
    map_add' := by
      intro u v
      have h : (eventGram M).vector ⟨u + v,x⟩ =
          (eventGram M).vector ⟨u,x⟩ + (eventGram M).vector ⟨v,x⟩ := by
        apply QG.Kernel.eq_of_inner_vector
        intro p
        simp only [inner_add_right, gramPair, map_add, add_apply]
      rw [h, inner_add_left]
    map_smul' := by
      intro c u
      have h : (eventGram M).vector ⟨c • u,x⟩ = conj c • (eventGram M).vector ⟨u,x⟩ := by
        apply QG.Kernel.eq_of_inner_vector
        intro p
        simp only [inner_smul_right, gramPair, map_smulₛₗ, RingHom.id_apply, smul_apply]
      rw [h, inner_smul_left, starRingEnd_self_apply]
      rfl }
  L.mkContinuous (‖d‖ * ‖x‖) fun u => (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (eventGramNorm M u x) (norm_nonneg _)).trans_eq (by ring))

private def eventVector (d : (eventGram M).Space) (x : H.E) : K.E :=
  (toDual ℂ K.E).symm (eventDual M d x)

private theorem eventEntry (d : (eventGram M).Space) (x : H.E) (u : K.E) :
    ⟪u,eventVector M d x⟫_ℂ = ⟪d,(eventGram M).vector ⟨u,x⟩⟫_ℂ := by
  rw [← inner_conj_symm, eventVector, toDual_symm_apply]
  exact inner_conj_symm d ((eventGram M).vector ⟨u,x⟩)

def krausOp (d : (eventGram M).Space) : Between H K :=
  let L : H.E →ₗ[ℂ] K.E := {
    toFun := eventVector M d
    map_add' := by
      intro x y
      apply ext_inner_left ℂ
      intro u
      have h : (eventGram M).vector ⟨u,x + y⟩ =
          (eventGram M).vector ⟨u,x⟩ + (eventGram M).vector ⟨u,y⟩ := by
        apply QG.Kernel.eq_of_inner_vector
        intro p
        simp only [inner_add_right, gramPair, map_add]
      rw [inner_add_right, eventEntry, eventEntry, eventEntry, h, inner_add_right]
    map_smul' := by
      intro c x
      apply ext_inner_left ℂ
      intro u
      have h : (eventGram M).vector ⟨u,c • x⟩ = c • (eventGram M).vector ⟨u,x⟩ := by
        apply QG.Kernel.eq_of_inner_vector
        intro p
        simp only [inner_smul_right, gramPair, map_smul]
      rw [inner_smul_right, eventEntry, eventEntry, h, inner_smul_right]
      rfl }
  L.mkContinuous ‖d‖ fun x => by
    change ‖(toDual ℂ K.E).symm (eventDual M d x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (eventDual M d x).opNorm_le_bound (by positivity) fun u =>
      (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (eventGramNorm M u x) (norm_nonneg _)).trans_eq (by ring))

variable {ι : Type}

theorem krausRank (b : HilbertBasis ι ℂ (eventGram M).Space)
    (x y : H.E) (u v : K.E) :
    HasSum (fun i => ⟪krausOp M (b i) x,rankOne ℂ u v (krausOp M (b i) y)⟫_ℂ)
      ⟪x,M.pull (rankOne ℂ u v) y⟫_ℂ := by
  rw [← gramPair M ⟨u,x⟩ v y]
  apply (b.hasSum_inner_mul_inner _ _).congr_fun
  intro i
  change ⟪eventVector M (b i) x,rankOne ℂ u v (eventVector M (b i) y)⟫_ℂ = _
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm (eventVector M (b i) x),
    eventEntry, eventEntry, inner_conj_symm, mul_comm]

structure Kraus (M : Operation H K) where
  index : Type
  V : index → Between H K
  sum : ∀ x, Summable (fun i => ‖V i x‖ ^ 2)
  bound : ∀ x, (∑' i, ‖V i x‖ ^ 2) ≤ ‖x‖ ^ 2
  reading : ∀ T x, HasSum (fun i => ⟪V i x,T (V i x)⟫_ℂ) ⟪x,M.pull T x⟫_ℂ

theorem hasKraus : Nonempty (Kraus M) := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (eventGram M).Space
  let V := fun i => krausOp M (b i)
  have h (x : H.E) : Summable (fun i => ‖V i x‖ ^ 2) ∧ (∑' i, ‖V i x‖ ^ 2) ≤ ‖x‖ ^ 2 ∧
      ∀ T, HasSum (fun i => ⟪V i x,T (V i x)⟫_ℂ) ⟪x,M.pull T x⟫_ℂ := by
    obtain ⟨v,hv,hb,he⟩ := vectorNormal M x
    have hr (u z : K.E) :
        HasSum (fun i => ⟪V i x,rankOne ℂ u z (V i x)⟫_ℂ) (∑' n, ⟪v n,rankOne ℂ u z (v n)⟫_ℂ) :=
      he _ ▸ krausRank M b x x u z
    have mass := squareMass hv (w := fun i => V i x) fun u => hr u u
    refine ⟨mass.summable, mass.tsum_eq.trans_le hb, fun T => ?_⟩
    rw [he]
    exact testSquares hv mass.summable hr T
  exact ⟨⟨ι,V,fun x => (h x).1, fun x => (h x).2.1, fun T x => (h x).2.2 T⟩⟩

end QG.Witness
