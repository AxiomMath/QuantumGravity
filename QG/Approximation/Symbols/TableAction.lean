import QG.Approximation.Symbols.LeadingTests

/-! The achievable coefficient tables are stable under continuous real linear changes. The finite lists and prices are retained in the same derivative class. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {n g s a b : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem affordable_map {w : Contraction n → ℝ} {m : ℕ} {v : Contraction n → X}
    {y : Contraction n → Y} (T : X →L[ℝ] Y) (he : ∀ ν, T (v ν) = y ν)
    {x : X} (h : x ∈ affordable w m v) : T x ∈ affordable w m y := by
  rw [affordable_iff] at h ⊢
  intro ε heps
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (T.continuous.tendsto x) _ heps
  obtain ⟨l,hl,hp,hd⟩ := h _ (lt_min heps hδ)
  have hc := ht ((lt_min_iff.mp hd).2)
  refine ⟨l,hl,(lt_min_iff.mp hp).1,?_⟩
  simpa only [evaluation,map_list_sum,List.map_map,Function.comp_def,map_smul,he] using hc

def act (H : Slot g s → Slot g s → ℝ) : Table n g s a b →L[ℝ] Table n g s a b :=
  ContinuousLinearMap.pi fun z => ∑ y : Grid n g s,
    (∏ i, H (z i) (y i)) • ContinuousLinearMap.proj y

theorem act_apply (H : Slot g s → Slot g s → ℝ) (v : Table n g s a b) (z : Grid n g s) :
    act H v z = ∑ y : Grid n g s, (∏ i, H (z i) (y i)) • v y := by
  rw [act,ContinuousLinearMap.pi_apply,sum_apply]
  rfl

theorem act_datum (H : Slot g s → Slot g s → ℝ) (z y : Grid n g s) (f : C(Box a b,ℝ)) :
    act H (datum z f) y = (∏ i, H (y i) (z i)) • f := by
  rw [act_apply,Finset.sum_eq_single z]
  · rw [datum_same]
  · exact fun j _ hj => by rw [datum_other hj,smul_zero]
  simp

theorem act_pair (H K : Slot g s → Slot g s → ℝ)
    (he : ∀ i j, ∑ k, H i k * K k j = if i = j then 1 else 0)
    (z : Grid n g s) (f : C(Box a b,ℝ)) :
    act H (act K (datum z f)) = datum z f := by
  funext y
  rw [act_apply]
  simp_rw [act_datum,smul_smul,← Finset.prod_mul_distrib]
  rw [← Finset.sum_smul,← Fintype.prod_sum
    (f := fun i k => H (y i) k * K k (z i))]
  simp_rw [he]
  by_cases h : y = z
  · subst y
    simp [datum_same]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),zero_smul,datum_other h]

end QG.Approximation
