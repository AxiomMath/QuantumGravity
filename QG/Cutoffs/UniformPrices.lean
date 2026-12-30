import QG.Cutoffs.ApplySeries

/-! One threshold for every shape in a fixed box. The estimates are on
whole blocks, with no common pointwise majorant required for the layers. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {Ω : Type*} {n : ℕ} {q : Approximation.Degrees} {P : Ω → Expansion n}

def UniformPrices (q : Approximation.Degrees) (P : Ω → Expansion n) : Prop :=
  ∀ᶠ i in atTop, ∀ θ, ∑ d ∈ q.block i, price d * coeffNorm ((P θ).layer d) ≤ dyadic (i+1)

namespace UniformPrices

theorem byBlocks {Z E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (h : UniformPrices q P) (θ : Z → Ω) (u : Z → ℕ → E) (G : Z → E)
    (ht : ∀ z, Tendsto (fun d => ∑ i ∈ Finset.range (d+1), u z i) atTop (𝓝 (G z)))
    (hb : ∀ᶠ d in atTop, ∀ z, ‖u z d‖ ≤ price d * coeffNorm ((P (θ z)).layer d)) :
    TendstoUniformly (fun d z => ∑ i ∈ Finset.range (d+1), u z i) G atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and hb)
  let f := fun z d => ∑ i ∈ Finset.range (d+1), u z i
  have step (z : Z) (i : ℕ) (hi : N ≤ i) (d : ℕ) (h₁ : q.J i ≤ d)
      (h₂ : d ≤ q.J (i+1)) : dist (f z (q.J i)) (f z d) ≤ dyadic (i+1) := by
    rw [dist_comm, dist_eq_norm_sub]
    dsimp only [f]
    rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ h₁)]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum_of_subset_of_nonneg
      (show Finset.Ico (q.J i+1) (d+1) ⊆ q.block i from
        Finset.Ico_subset_Ico le_rfl (Nat.succ_le_succ h₂))
      (fun _ _ _ => norm_nonneg _)).trans
    refine (Finset.sum_le_sum ?_).trans ((hN i hi).1 (θ z))
    intro j hj
    exact (hN j (hi.trans ((q.increasing.id_le i).trans (q.mem_block.mp hj).1.le))).2 z
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (dyadicZero.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)))
  filter_upwards [eventually_ge_atTop (q.J (max L N))] with d hd z
  obtain ⟨h₁,h₂⟩ := q.stage_interval ((q.increasing.monotone (Nat.zero_le _)).trans hd)
  obtain ⟨hl,hi⟩ := max_le_iff.mp (q.stage_ge hd)
  obtain ⟨ht',he⟩ := dyadicTail (N := N) (f := fun i => f z (q.J i))
    (fun i hN => step z i hN _ (q.increasing (Nat.lt_succ_self i)).le le_rfl)
  have eq := tendsto_nhds_unique ht' ((ht z).comp q.increasing.tendsto_atTop)
  have hend := he (q.stage d) hi
  rw [eq,dist_comm] at hend
  refine (dist_triangle _ (f z (q.J (q.stage d))) _).trans_lt ?_
  exact (add_le_add hend (step z _ hi d h₁ h₂.le)).trans_lt
    (by linarith [hL (q.stage d+1) (by omega)])

theorem symbols (h : UniformPrices q P) (R : ℝ) (hR : 0 < R) :
    TendstoUniformly (fun d (z : Ω × ↥(Metric.closedBall (0 : ComplexPoint n) R)) =>
      polynomialValue ((P z.1).jet d) z.2) (fun z => (P z.1).series.sum z.2) atTop := by
  simp only [Expansion.jet,Expansion.termsValue]
  refine h.byBlocks (Z := Ω × ↥(Metric.closedBall (0 : ComplexPoint n) R))
    Prod.fst (fun z i => polynomialValue ((P z.1).layer i) z.2) _ ?_ ?_
  · intro z
    simp_rw [← Expansion.termsValue]
    exact ((P z.1).uniform R hR).tendsto_at z.2.property
  · have ht : Tendsto (fun d : ℕ => (d.factorial : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
    filter_upwards [ht.eventually_ge_atTop R] with d hd z
    rw [← Expansion.diagonal]
    apply (((P z.1).series d).le_opNorm _).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hz := Metric.mem_closedBall.mp z.2.property
    rw [dist_zero_right] at hz
    rw [mul_comm]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (hz.trans hd) d).trans
      (le_add_of_nonneg_left zero_le_one)) (layerMapBound _) (norm_nonneg _) (priceNonneg _)

theorem coreActions {H : Hilbert} {hbar : ℝ} (h : UniformPrices q P) (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) :
    TendstoUniformly (fun d θ => core hh U (polyQuant hbar ((P θ).jet d) p))
      (fun θ => (P θ).action hh U p) atTop := by
  have hp : p ∈ Submodule.span ℂ (Set.range (unitPoly hh U)) := by rw [span_unitPoly]; trivial
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,rfl⟩ := hx
    simp only [Expansion.jet,Expansion.termsAction]
    refine h.byBlocks id
      (fun θ i => core hh U (polyQuant hbar ((P θ).layer i) (unitPoly hh U m))) _ ?_ ?_
    · intro θ
      simpa only [Expansion.jet,Expansion.termsAction] using (P θ).jetLimit hh U (unitPoly hh U m)
    · filter_upwards [factorialTail (2 * scale hbar * Real.sqrt (1 + level m))] with d hd θ
      apply (layerOnOccupation hh U m _ ((P θ).degree d)).trans
      have hs := scale_pos hh
      rw [mul_comm (coeffNorm _)]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hd d).trans (le_add_of_nonneg_left zero_le_one))
        (coeffNorm_nonneg _)
  | zero =>
    simp only [map_zero]
    exact Metric.tendstoUniformly_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ => by rwa [dist_self]
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul a x _ hx =>
    simp only [map_smul]
    exact (uniformContinuous_const_smul a).comp_tendstoUniformly hx

end UniformPrices
end QG.Cutoffs
