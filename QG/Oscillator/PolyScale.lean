import QG.Oscillator.Relative
import QG.Oscillator.NumberScale

/-! Polynomial action on the maximal number domains, tested against the Hermite core. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Oscillator

open ScalarModel

/-- Bounded linear data on a core graph converge along the same approximating sequence.
The output graph is recovered from closedness. -/
theorem graph_approx_of_core_bounds {P : Type*} [AddCommGroup P] [Module ℂ P]
    {H K : Hilbert} {T : PartialOp K} (hT : T.IsClosed)
    (i a : P →ₗ[ℂ] H.E) (b c : P →ₗ[ℂ] K.E) (C : ℝ)
    (hgraph : ∀ p, Graph T (b p) (c p)) (hb : ∀ p, ‖b p‖ ≤ ‖c p‖)
    (hc : ∀ p, ‖c p‖ ≤ C * ‖a p‖) {v w : H.E}
    (hv : (v, w) ∈ closure (Set.range fun p => (i p, a p))) :
    ∃ (u : ℕ → P) (y t : K.E),
      Tendsto (fun m => (i (u m), a (u m))) atTop (𝓝 (v, w)) ∧
      Tendsto (fun m => (b (u m), c (u m))) atTop (𝓝 (y, t)) ∧
      Graph T y t ∧ ‖t‖ ≤ C * ‖w‖ := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  choose u hu using fun m => Set.mem_range.mp (hs m)
  have hi : Tendsto (fun m => (i (u m), a (u m))) atTop (𝓝 (v, w)) :=
    hlim.congr fun m => (hu m).symm
  have ha : Tendsto (fun m => a (u m)) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hi
  let d := b.prod c
  have hd (p : P) : ‖d p‖ ≤ C * ‖a p‖ := by
    change max ‖b p‖ ‖c p‖ ≤ C * ‖a p‖
    exact max_le (le_trans (hb p) (hc p)) (hc p)
  have hCauchy : CauchySeq fun m => d (u m) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hda := cauchySeq_iff_tendsto_dist_atTop_0.mp ha.cauchySeq
    refine squeeze_zero (g := fun m => C * dist (a (u m.1)) (a (u m.2)))
      (fun _ => dist_nonneg) (fun m => ?_) ?_
    · simpa only [map_sub, dist_eq_norm] using hd (u m.1 - u m.2)
    · simpa only [mul_zero] using hda.const_mul C
  obtain ⟨⟨y, t⟩, htend⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨u, y, t, hi, htend, Recognition.graphMem.mpr ?_, ?_⟩
  · exact IsClosed.mem_of_tendsto hT htend (.of_forall fun m => Recognition.graphMem.mp (hgraph (u m)))
  · have ht : Tendsto (fun m => c (u m)) atTop (𝓝 t) := (continuous_snd.tendsto _).comp htend
    exact le_of_tendsto_of_tendsto' ht.norm (ha.norm.const_mul C) fun m => hc (u m)

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- The weak polynomial action determined by testing against all finite Hermite sums. -/
def TestsPoly (q : SymbolPoly n) (x y : H.E) : Prop :=
  ∀ p, ⟪core hh U p, y⟫_ℂ = ⟪core hh U (polyQuant hbar q p), x⟫_ℂ

theorem testsPoly_unique {q : SymbolPoly n} {x y z : H.E}
    (hy : TestsPoly hh U q x y) (hz : TestsPoly hh U q x z) : y = z :=
  (dense_core hh U).eq_of_inner_right ℂ fun p => (hy p).trans (hz p).symm

/-- A degree at most 2j costs j powers of one plus the number operator on the maximal domains. -/
theorem poly_scale (k j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : SymbolPoly n, (∀ a ∈ q, a.2.length ≤ 2*j) →
      ∀ v z, Graph (numberOp hh U (k+j)) v z → ∃ y t,
        TestsPoly hh U q v y ∧ Graph (numberOp hh U k) y t ∧ ‖t‖ ≤ C * coeffNorm q * ‖z‖ := by
  obtain ⟨C, hC, hbound⟩ := polyQuant_power_bound hh U k j
  refine ⟨C, hC, fun q hq v z hv => ?_⟩
  let i := core hh U
  let a := i.comp (weight hh U (powerWeight (k+j)))
  let b := i.comp (polyQuant hbar q)
  let c := i.comp ((weight hh U (powerWeight k)).comp (polyQuant hbar q))
  have h0 : halfWeight (n := n) 0 = fun _ => (1 : ℝ) := funext fun _ => pow_zero _
  have hb (p : CorePoly n) : ‖b p‖ ≤ ‖c p‖ := by
    change ‖core hh U (polyQuant hbar q p)‖ ≤
      ‖core hh U (weight hh U (powerWeight k) (polyQuant hbar q p))‖
    simpa only [h0, weight_one, Module.End.one_apply, halfWeight_even] using
      halfWeight_mono_norm hh U (Nat.zero_le (2*k)) (polyQuant hbar q p)
  have hgraph (p : CorePoly n) : Graph (numberOp hh U k) (b p) (c p) :=
    numberOp_poly hh U k (polyQuant hbar q p)
  obtain ⟨u, y, t, hi, ho, ht, hnorm⟩ :=
    graph_approx_of_core_bounds (numberOp_closed hh U k) i a b c (C * coeffNorm q)
      hgraph hb (hbound q hq) ((numberOp_core hh U (k+j) v z).mp hv)
  refine ⟨y, t, ?_, ht, hnorm⟩
  intro p
  have hx : Tendsto (fun m => i (u m)) atTop (𝓝 v) := (continuous_fst.tendsto _).comp hi
  have hy : Tendsto (fun m => b (u m)) atTop (𝓝 y) := (continuous_fst.tendsto _).comp ho
  have hl : Tendsto (fun m => ⟪core hh U p, b (u m)⟫_ℂ) atTop (𝓝 ⟪core hh U p,y⟫_ℂ) :=
    tendsto_const_nhds.inner hy
  have hr : Tendsto (fun m => ⟪core hh U (polyQuant hbar q p), i (u m)⟫_ℂ) atTop
      (𝓝 ⟪core hh U (polyQuant hbar q p),v⟫_ℂ) := tendsto_const_nhds.inner hx
  exact tendsto_nhds_unique hl (hr.congr fun m => core_quant_symmetric hh U q p (u m))

end QG.Oscillator
