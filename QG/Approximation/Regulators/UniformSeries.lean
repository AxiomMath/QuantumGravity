import QG.Approximation.Regulators.Majorant
import QG.Cutoffs.ApplySeries

/-! Uniform convergence of total Taylor jets on bounded sets of sites and complex arguments, and of their Weyl actions in every fixed number graph. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Oscillator Cutoffs

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    {α : Type*} {s : Set α} (q : α → Expansion n) {u : ℕ → ℝ}
    (hu : Summable u)
    (hb : ∀ᶠ j in atTop, ∀ x ∈ s, layerPrice hh U j ((q x).layer j) ≤ u j)

include hu hb in
theorem uniform_entire (R : ℝ) :
    TendstoUniformlyOn (fun d t => polynomialValue ((q t.1).jet d) t.2)
      (fun t => (q t.1).series.sum t.2) atTop (s ×ˢ Metric.closedBall 0 R) := by
  have ha := tendstoUniformlyOn_tsum_nat_eventually
    (s := s ×ˢ Metric.closedBall (0 : ComplexPoint n) R)
    (f := fun j t => (q t.1).series j (fun _ => t.2)) hu (by
      filter_upwards [hb,tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop R)] with j hj hr
      rintro ⟨x,z⟩ ⟨hx,hz⟩
      have hn : ‖z‖ ≤ 1 + (j:ℝ) :=
        (mem_closedBall_zero_iff.mp hz).trans (hr.trans (le_add_of_nonneg_left zero_le_one))
      refine ((q x).series j |>.le_opNorm (fun _ => z)).trans (le_trans ?_ (hj x hx))
      rw [prod_const,card_univ,Fintype.card_fin]
      exact mul_le_mul (layerMapBound _) ((pow_le_pow_left₀ (norm_nonneg _) hn j).trans
        (price_ball hh U j)) (by positivity) (coeffNorm_nonneg _))
  simp_rw [Expansion.jet,Expansion.termsValue, ← Expansion.diagonal]
  exact fun V hV => (tendsto_add_atTop_nat 1).eventually (ha V hV)

def graphSum (k : ℕ) (P : Expansion n) (p : CorePoly n) :=
  ∑' j, core hh U (weight hh U (powerWeight k) (polyQuant hbar (P.layer j) p))

theorem terms_power (P : Expansion n) (p : CorePoly n) (k d : ℕ) :
    core hh U (weight hh U (powerWeight k) (polyQuant hbar (P.terms d) p)) =
      ∑ j ∈ range d,
        core hh U (weight hh U (powerWeight k) (polyQuant hbar (P.layer j) p)) := by
  induction d with
  | zero => simp [Expansion.terms,polyQuant]
  | succ d ih =>
    have he (v w : SymbolPoly n) : polyQuant hbar (v ++ w) =
        polyQuant hbar v + polyQuant hbar w := by simp [polyQuant]
    rw [Expansion.terms,he,LinearMap.add_apply,map_add,map_add,ih,sum_range_succ]

include hu hb in
theorem uniform_graph_sum (p : CorePoly n) (k : ℕ) :
    TendstoUniformlyOn (fun d x =>
      core hh U (weight hh U (powerWeight k) (polyQuant hbar ((q x).jet d) p)))
        (fun x => graphSum hh U k (q x) p) atTop s := by
  have h := tendstoUniformlyOn_tsum_nat_eventually (s := s) (f := fun j x =>
      core hh U (weight hh U (powerWeight k) (polyQuant hbar ((q x).layer j) p)))
    (hu.mul_right ‖core hh U p‖) (by
      filter_upwards [hb, eventually_inBand hh U p, eventually_ge_atTop k] with j hj hp hk
      exact fun x hx => (hp.quant_le hk ((q x).degree j)).trans
        (mul_le_mul_of_nonneg_right (hj x hx) (norm_nonneg _)))
  simp_rw [Expansion.jet,terms_power]
  exact fun V hV => (tendsto_add_atTop_nat 1).eventually (h V hV)

include hu hb in
theorem graph_sum (p : CorePoly n) (k : ℕ) (x : α) (hx : x ∈ s) :
    Graph (numberOp hh U k) ((q x).action hh U p) (graphSum hh U k (q x) p) :=
  Recognition.graphMem.mpr (IsClosed.mem_of_tendsto (numberOp_closed hh U k)
    (((q x).jetLimit hh U p).prodMk_nhds
      ((uniform_graph_sum hh U q hu hb p k).tendsto_at hx))
    (.of_forall fun _ => Recognition.graphMem.mp (numberOp_poly hh U k _)))

end QG.Approximation
