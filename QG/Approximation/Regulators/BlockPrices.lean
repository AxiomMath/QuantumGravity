import QG.Approximation.Regulators.Majorant
import QG.Cutoffs.Entire

/-! Small homogeneous presentations on old rectangles. The canonical Taylor list can contain repeated words and cancellations. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Geometry

variable {c : Constants} (p : Plan c) (a : Site)

abbrev LayersAt (a : Site) := ℕ → SymbolPoly (a.g+a.s)

def solvedLayer (d : ℕ) : SymbolPoly (a.g+a.s) :=
  Cutoffs.restriction p.chart p.series (p.basis a) d

def Cheap (p : Plan c) (a : Site) (d : ℕ) (b : SymbolPoly (a.g+a.s)) : Prop :=
  HomogeneousList d b ∧ polynomialValue b = polynomialValue (solvedLayer p a d) ∧
    layerPrice c.quantum (p.coordinates a) d b ≤ Cutoffs.dyadic d

/-- Only the inner box and the previously reached rectangles are tested.
At an early shape outside that box no small bound is needed. -/
def BlockPrices (p : Plan c) (q : Degrees) : Prop :=
  ∀ i a, (counts a).index ≤ i → InBox (i+1) a → ∀ d ∈ q.block i, ∃ b, Cheap p a d b

variable {p a} {q : Degrees}

theorem Degrees.later {d i : ℕ} (h : q.J i < d) :
    ∃ j ≥ i, d ∈ q.block j := by
  have hi : i < q.owner d := lt_of_not_ge (fun he => h.not_ge ((q.owner_le d i).mp he))
  have h₁ : q.owner d - 1 + 1 = q.owner d := Nat.sub_add_cancel (by omega)
  refine ⟨q.owner d - 1,by omega, q.mem_block.mpr ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun he => by
      have hb := (q.owner_le _ _).mpr he
      omega
  rw [h₁]
  exact (q.owner_le _ _).mp le_rfl

theorem BlockPrices.pick (h : BlockPrices p q) :
    ∃ f : ∀ a, LayersAt a,
      (∀ a d, HomogeneousList d (f a d) ∧
        polynomialValue (f a d) = polynomialValue (solvedLayer p a d)) ∧
      ∀ i d, q.J i < d → ∀ a, (counts a).index ≤ i → InBox (i+1) a →
        layerPrice c.quantum (p.coordinates a) d (f a d) ≤ Cutoffs.dyadic d := by
  have aux (a : Site) (d : ℕ) : ∃ b : SymbolPoly (a.g+a.s),
      (HomogeneousList d b ∧ polynomialValue b = polynomialValue (solvedLayer p a d)) ∧
      ((∃ t, Cheap p a d t) →
        layerPrice c.quantum (p.coordinates a) d b ≤ Cutoffs.dyadic d) := by
    by_cases hs : ∃ t, Cheap p a d t
    · obtain ⟨t,ht,he,hp⟩ := hs
      exact ⟨t,⟨ht,he⟩,fun _ => hp⟩
    exact ⟨solvedLayer p a d,⟨fun _ hm => homogeneous_degree _ hm,rfl⟩,fun ht => (hs ht).elim⟩
  choose f hf hp using aux
  refine ⟨f,hf,fun i d hd a ha hb => hp a d ?_⟩
  obtain ⟨j,hj,hm⟩ := Degrees.later hd
  exact h j a (ha.trans hj) (hb.mono (Nat.succ_le_succ hj)) d hm

theorem sum_dyadic (m n : ℕ) : ∑ d ∈ Ico (m+1) n, Cutoffs.dyadic d ≤ Cutoffs.dyadic m := by
  have he : Summable Cutoffs.dyadic :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_left (Cutoffs.dyadic (m+1))
  rw [show (1 - (1/2:ℝ))⁻¹ = 2 by norm_num, show Cutoffs.dyadic (m+1) * 2 = Cutoffs.dyadic m by
    simp only [Cutoffs.dyadic,pow_succ]; ring] at ht
  simp_rw [Cutoffs.dyadic,← pow_add] at ht
  change _ ≤ (1/2:ℝ)^m
  rw [← ht.tsum_eq]
  rw [sum_Ico_eq_sum_range]
  exact (he.comp_injective (i := fun d => m+1+d)
    (fun _ _ h => Nat.add_left_cancel h)).sum_le_tsum _ (fun _ _ => by
      unfold Cutoffs.dyadic; positivity)

theorem prices_of_late {u : LayersAt a}
    (hu : ∀ i d, q.J i < d → (counts a).index ≤ i → InBox (i+1) a →
      layerPrice c.quantum (p.coordinates a) d (u d) ≤ Cutoffs.dyadic d) :
    Cutoffs.PriceTests q u := by
  obtain ⟨b,_,hb⟩ := covered a
  filter_upwards [eventually_ge_atTop (max b (counts a).index)] with i hi
  obtain ⟨hb',ha⟩ := max_le_iff.mp hi
  have hl : i+1 ≤ q.J i := by
    clear hi hb' ha
    induction i with
    | zero => exact (show 1 ≤ 4 by decide).trans q.first
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (q.increasing (Nat.lt_succ_self _)))
  refine le_trans (sum_le_sum ?_) ((sum_dyadic (q.J i) (q.J (i+1)+1)).trans
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hl))
  intro d hd
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (price_factorial c.quantum (p.coordinates a) d)
    (coeffNorm_nonneg _)).trans (hu i d (q.mem_block.mp hd).1 ha
      (hb.mono (hb'.trans (Nat.le_succ _))))

theorem jets_of_restriction (P : Cutoffs.Expansion (a.g+a.s))
    (H : PlaneBounds p.chart (liftLinear (p.basis a)))
    (he : ∀ d, polynomialValue (P.layer d) = polynomialValue (solvedLayer p a d))
    (d : ℕ) : Jet p.chart p.series (p.basis a) d (P.jet d) := by
  have hj : polynomialValue (P.jet d) = polynomialValue (jetList p.chart p.series (p.basis a) d) := by
    induction d with
    | zero => exact he 0
    | succ d ih =>
      rw [jetList_succ H]
      change polynomialValue (P.jet d ++ P.layer (d+1)) = _
      funext z
      rw [polynomialValue_append,polynomialValue_append,ih,he]
      rfl
  exact fun x => (congrFun hj (realPoint x)).trans (jetList_spec (p.analytic a) d x)

theorem BlockPrices.expansions (h : BlockPrices p q)
    (H : ∀ a, PlaneBounds p.chart (liftLinear (p.basis a))) :
    ∃ P : ∀ a : Site, Cutoffs.Expansion (a.g+a.s),
      (∀ a d, Jet p.chart p.series (p.basis a) d ((P a).jet d)) ∧
      ∀ i d, q.J i < d → ∀ a, (counts a).index ≤ i → InBox (i+1) a →
        layerPrice c.quantum (p.coordinates a) d ((P a).layer d) ≤ Cutoffs.dyadic d := by
  obtain ⟨f,hf,hp⟩ := h.pick
  have hc (a : Site) : Cutoffs.PriceTests q (f a) :=
    prices_of_late (p := p) (a := a) fun i d hd => hp i d hd a
  let P (a : Site) : Cutoffs.Expansion (a.g+a.s) :=
    ⟨f a,fun d => (hf a d).1,(hc a).summable⟩
  exact ⟨P,fun a => jets_of_restriction (P a) (H a) (fun d => (hf a d).2), hp⟩

end QG.Approximation
