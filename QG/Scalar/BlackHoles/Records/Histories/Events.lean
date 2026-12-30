import QG.ScalarModel.BlackHoles.Release

/-! Failure estimates for the uniform finite draw used by `Driven.operated`. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open QG.ScalarModel.BH.Driven

variable {Ω : Type} [Fintype Ω]

theorem probabilityOf_nonneg (event : Ω → Prop) : 0 ≤ probabilityOf event := by
  unfold probabilityOf
  positivity

theorem probabilityOf_mono {event larger : Ω → Prop} (h : ∀ ω, event ω → larger ω) :
    probabilityOf event ≤ probabilityOf larger := by
  have hc : (Finset.univ.filter event).card ≤ (Finset.univ.filter larger).card :=
    Finset.card_le_card fun ω hw => Finset.mem_filter.mpr
      ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.mp hw).2⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- The complementary event has the remaining probability on a nonempty draw space. -/
theorem probabilityOf_compl [Nonempty Ω] (event : Ω → Prop) :
    probabilityOf (fun ω => ¬ event ω) = 1 - probabilityOf event := by
  have hsum : probabilityOf event + probabilityOf (fun ω => ¬ event ω) = 1 := by
    unfold probabilityOf
    rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    exact div_self (by positivity)
  linarith

/-- Counting each failure event separately bounds the probability of their union. -/
theorem probabilityOf_union_le {ι : Type} (s : Finset ι) (event : ι → Ω → Prop) :
    probabilityOf (fun ω => ∃ i ∈ s, event i ω) ≤ ∑ i ∈ s, probabilityOf (event i) := by
  let hits (i : ι) := Finset.univ.filter (event i)
  let unionEvent (ω : Ω) := ∃ i ∈ s, event i ω
  have hfilter : @Finset.filter Ω unionEvent (Classical.decPred unionEvent) Finset.univ =
      s.biUnion hits := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hits, unionEvent]
  have hc : ((s.biUnion hits).card : ℝ) ≤ ∑ i ∈ s, ((hits i).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := s) (t := hits))
  change probabilityOf unionEvent ≤ _
  unfold probabilityOf
  erw [hfilter]
  change ((s.biUnion hits).card : ℝ) / Fintype.card Ω ≤
    ∑ i ∈ s, ((hits i).card : ℝ) / Fintype.card Ω
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem probabilityOf_exists_le {ι : Type} [Fintype ι] (event : ι → Ω → Prop) :
    probabilityOf (fun ω => ∃ i, event i ω) ≤ ∑ i, probabilityOf (event i) := by
  simpa only [Finset.mem_univ, true_and] using probabilityOf_union_le Finset.univ event

/-- Markov's inequality for any nonnegative function on the finite draw space. -/
theorem probabilityOf_markov (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    probabilityOf (fun ω => t ≤ f ω) ≤ ((∑ ω, f ω) / Fintype.card Ω) / t := by
  let hits := Finset.univ.filter (fun ω => t ≤ f ω)
  have hm : (hits.card : ℝ) * t ≤ ∑ ω, f ω := calc
    _ = ∑ ω ∈ hits, t := by simp
    _ ≤ ∑ ω ∈ hits, f ω := Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω, f ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => hf ω
  apply (le_div_iff₀ ht).mpr
  change ((hits.card : ℝ) / Fintype.card Ω) * t ≤ (∑ ω, f ω) / Fintype.card Ω
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

/-- A second-moment estimate for an absolute error with positive tolerance. -/
theorem probabilityOf_abs_markov (error : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    probabilityOf (fun ω => t ≤ |error ω|) ≤ ((∑ ω, (error ω) ^ 2) / Fintype.card Ω) / t ^ 2 := by
  refine (probabilityOf_mono (larger := fun ω => t ^ 2 ≤ (error ω) ^ 2) (fun ω hω => ?_)).trans
    (probabilityOf_markov (fun ω => (error ω) ^ 2) (fun ω => sq_nonneg (error ω)) (sq_pos_of_pos ht))
  simpa only [sq_abs] using (sq_le_sq₀ ht.le (abs_nonneg (error ω))).mpr hω

/-- A single draw satisfies every requested event when the sum of the failure bounds is small. -/
theorem probabilityOf_forall_lower [Nonempty Ω] {ι : Type} (s : Finset ι) (good : ι → Ω → Prop)
    (bound : ι → ℝ) {ε : ℝ}
    (hfail : ∀ i ∈ s, probabilityOf (fun ω => ¬ good i ω) ≤ bound i)
    (hsum : (∑ i ∈ s, bound i) ≤ ε) :
    1 - ε ≤ probabilityOf (fun ω => ∀ i ∈ s, good i ω) := by
  have hnot : probabilityOf (fun ω => ¬ ∀ i ∈ s, good i ω) ≤
      probabilityOf (fun ω => ∃ i ∈ s, ¬ good i ω) := by
    apply probabilityOf_mono
    intro ω hω
    by_contra hn
    apply hω
    intro i hi
    by_contra hb
    exact hn ⟨i, hi, hb⟩
  have hb := (hnot.trans (probabilityOf_union_le s fun i ω => ¬ good i ω)).trans
    ((Finset.sum_le_sum hfail).trans hsum)
  rw [probabilityOf_compl] at hb
  linarith

theorem probabilityOf_forall_fintype_lower [Nonempty Ω] {ι : Type} [Fintype ι]
    (good : ι → Ω → Prop) (bound : ι → ℝ) {ε : ℝ}
    (hfail : ∀ i, probabilityOf (fun ω => ¬ good i ω) ≤ bound i)
    (hsum : (∑ i, bound i) ≤ ε) : 1 - ε ≤ probabilityOf (fun ω => ∀ i, good i ω) := by
  simpa only [Finset.mem_univ, true_implies] using
    probabilityOf_forall_lower Finset.univ good bound (fun i _ => hfail i) hsum

/-- Relabelling the draw by an equivalence preserves the event probability. -/
theorem probabilityOf_equiv {Ξ : Type} [Fintype Ξ] (e : Ω ≃ Ξ) (event : Ξ → Prop) :
    probabilityOf (fun ω => event (e ω)) = probabilityOf event := by
  unfold probabilityOf
  rw [Fintype.card_congr e, ← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
  rfl

theorem probabilityOf_prod_fst {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] (event : Ω → Prop) :
    probabilityOf (fun z : Ω × Ξ => event z.1) = probabilityOf event := by
  unfold probabilityOf
  rw [← Finset.univ_product_univ]
  erw [Finset.filter_product_left (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset Ξ)) event]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

theorem probabilityOf_prod_snd {Ξ : Type} [Fintype Ξ] [Nonempty Ω] (event : Ξ → Prop) :
    probabilityOf (fun z : Ω × Ξ => event z.2) = probabilityOf event :=
  (probabilityOf_equiv (Equiv.prodComm Ω Ξ) (fun z => event z.1)).trans (probabilityOf_prod_fst event)

/-- A branch event has its own setting probability on the common dependent Boolean draw. -/
theorem probabilityOf_bool_settings {S : Bool → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (i : Bool) (event : S i → Prop) :
    probabilityOf (fun z : ∀ j, S j => event (z i)) = probabilityOf event := by
  let e : (∀ j, S j) ≃ S false × S true :=
    { toFun := fun z => (z false, z true)
      invFun := fun z => @Bool.rec S z.1 z.2
      left_inv := fun z => funext fun j => by cases j <;> rfl
      right_inv := fun _ => rfl }
  cases i
  · exact (probabilityOf_equiv e (fun z => event z.1)).trans (probabilityOf_prod_fst event)
  · exact (probabilityOf_equiv e (fun z => event z.2)).trans (probabilityOf_prod_snd event)

end QG.Scalar.Records
