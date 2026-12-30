import QG.Scalar.Fields.Transfers.MovingDistinguishedGraph
import QG.Boson.Removal.Transfer

/-! Signed propagation from the bounded interaction on the free graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral

variable {H : Hilbert}

/-- A bounded wait perturbation with an explicit conjugate on the
shifted free graph propagates that graph at both signs of time. The
generator identity is required only on the first free graph.
The rate is exactly the norm of the difference of the two interactions. -/
theorem moving_distinguished_graph_flow {E X : Spectrum H} (hE : E.nonnegative)
    {W : ℝ → Unitary H H} (hW : Stone X W)
    (hgroup : ∀ s t v, W s (W t v) = W (s+t) v)
    {m : ℕ} (hm : 0 < m) (B Bm : Op H)
    (hGraph : ∀ v, Graph (E.power m) (B (graphInverse E m v)) (Bm v))
    (hGenerator : ∀ v a, Graph E.operator v a → Graph X.operator v (a + B v)) :
    ∀ (t : ℝ) v, ∃ w,
      Graph (E.power m) (W t (graphInverse E m v)) w ∧
      ‖w‖ ≤ Real.exp (‖Bm-B‖ * |t|) * ‖v‖ := by
  let G := graphInverse E
  let T : Op H := ContinuousLinearMap.id ℂ H.E - G 1 + B.comp (G 1)
  have hT (v : H.E) : Graph X.operator (G 1 v) (T v) := by
    have h₁ := (graphInverse_iff hE 1 _ v).mpr (show G 1 v = graphInverse E 1 v by rfl)
    have hPower : Graph (E.power 1) (G 1 v) ((v-G 1 v) + G 1 v) := by
      rw [sub_add_cancel]
      exact_mod_cast h₁
    exact hGenerator (G 1 v) (v-G 1 v) ((powerOne E _ _).mp hPower)
  have hG (v : H.E) : G 1 (G m v) = G m (G 1 v) := by
    simp only [G,← graphInverse_add hE,Nat.add_comm]
  have hB (v : H.E) : B (G m v) = G m (Bm v) :=
    (graphInverse_iff hE m _ _).mp (hGraph v)
  have hC (v : H.E) : T (G m v) - G m (T v) = G m ((Bm-B) (G 1 v)) := by
    simp only [T,add_apply,sub_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,hG,hB,map_add,map_sub]
    abel
  intro t v
  obtain ⟨w,hw,hBound⟩ := propagate_inverse hE hW hgroup m hm T (Bm-B) hT hC t v
  exact ⟨w,(graphInverse_iff hE m _ _).mpr hw,hBound⟩

end QG.Scalar.Fields
