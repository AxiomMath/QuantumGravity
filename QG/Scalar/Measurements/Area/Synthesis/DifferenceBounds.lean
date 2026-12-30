import QG.Scalar.Measurements.Area.Synthesis.Differences

/-! Scalar bounds for the mixed difference after normalizing by its
order. Surplus incidences supply a power of the step, whereas errors
in the prescribed jets enter without any inverse powers. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- The normalized Boolean mixed forward difference. -/
def normalizedDifference (δ : ℝ) (J : Finset α) (f : Finset α → ℂ) : ℂ :=
  ((δ : ℂ) ^ J.card)⁻¹ * mixedDifference J f

/-- The vertex of an affine quadratic exponential, with the gradient
and cross coefficients given by their singleton and pair supports. -/
def differenceVertex (δ : ℝ) (A : Finset ι) (support : ι → Finset α)
    (F₀ : ℂ) (c : ι → ℂ) (V : Finset α) : ℂ :=
  Complex.exp (F₀ + ∑ a ∈ A.filter (fun a => support a ⊆ V),
    (δ : ℂ) ^ (support a).card * c a)

/-- The number of leg incidences, counted with multiplicity. -/
def coverDegree (support : ι → Finset α) (K : Finset ι) : ℕ :=
  ∑ a ∈ K, (support a).card

private def normalizedAtom (δ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (Complex.exp ((δ : ℂ)^k * z) - 1) / (δ : ℂ)^k

private theorem normalizedAtom_bounds {δ B : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B)
    (hStep : δ * B ≤ 1) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ B / 2) :
    ‖normalizedAtom δ k z‖ ≤ B ∧ ‖normalizedAtom δ k z - z‖ ≤ δ * B^2 := by
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_right hδ.le hB).trans hStep
  have hδk : δ ^ k ≤ δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hδ.le hδ₁ hk
  have hd : ((δ : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hδ.ne')
  have hn : ‖((δ : ℂ)^k * z)‖ = δ^k * ‖z‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hSmall : ‖((δ : ℂ)^k * z)‖ ≤ 1 := by
    rw [hn]
    calc
      _ ≤ δ * B := mul_le_mul hδk (hz.trans (by linarith)) (norm_nonneg _) hδ.le
      _ ≤ 1 := hStep
  constructor
  · rw [normalizedAtom, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    apply (div_le_iff₀ (pow_pos hδ _)).mpr
    have h := Complex.norm_exp_sub_one_le hSmall
    rw [hn] at h
    exact h.trans (by
      calc
        _ = 2 * ‖z‖ * δ ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hδ.le _))
  · have he : normalizedAtom δ k z - z =
        (Complex.exp ((δ : ℂ)^k * z) - 1 - (δ : ℂ)^k * z) / (δ : ℂ)^k := by
      unfold normalizedAtom
      field_simp [hd]
    rw [he, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    apply (div_le_iff₀ (pow_pos hδ _)).mpr
    have h := Complex.norm_exp_sub_one_sub_id_le hSmall
    rw [hn] at h
    refine h.trans ?_
    have hSq : ‖z‖ ^ 2 ≤ B^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hz.trans (by linarith)) 2
    calc
      _ = (δ^k * ‖z‖^2) * δ^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hδk hSq (sq_nonneg _) hδ.le) (pow_nonneg hδ.le _)

private theorem normalized_cover {δ : ℝ} (hδ : 0 < δ)
    (J : Finset α) (A : Finset ι) (support : ι → Finset α)
    (hSupport : ∀ a ∈ A, support a ⊆ J) (F₀ : ℂ) (c : ι → ℂ) :
    normalizedDifference δ J (differenceVertex δ A support F₀ c) =
      Complex.exp F₀ * ∑ K ∈ A.powerset.filter (fun K => K.biUnion support = J),
        (δ : ℂ) ^ (coverDegree support K - J.card) *
          ∏ a ∈ K, normalizedAtom δ (support a).card (c a) := by
  classical
  unfold normalizedDifference differenceVertex
  rw [mixedDifference_exp_eq J A support hSupport,
    mul_left_comm ((↑δ : ℂ)^J.card)⁻¹ (Complex.exp F₀), Finset.mul_sum]
  apply congrArg (Complex.exp F₀ * ·)
  apply Finset.sum_congr rfl
  intro K hK
  have hDeg : J.card ≤ coverDegree support K := by
    rw [← (Finset.mem_filter.mp hK).2]
    exact Finset.card_biUnion_le
  have hPart (a : ι) :
      Complex.exp ((δ : ℂ)^(support a).card * c a) - 1 =
        (δ : ℂ)^(support a).card * normalizedAtom δ (support a).card (c a) := by
    rw [normalizedAtom, mul_div_cancel₀]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hδ.ne')
  simp_rw [hPart, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hPow : (δ : ℂ)^coverDegree support K = (δ : ℂ)^J.card *
      (δ : ℂ)^(coverDegree support K - J.card) := by
    rw [← pow_add, Nat.add_sub_of_le hDeg]
  change _ * ((δ : ℂ)^coverDegree support K * _) = _
  rw [hPow, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hδ.ne')), one_mul]

omit [DecidableEq ι] in
private theorem norm_product_le (K : Finset ι) (u : ι → ℂ) {B : ℝ}
    (h : ∀ a ∈ K, ‖u a‖ ≤ B) : ‖∏ a ∈ K, u a‖ ≤ B ^ K.card :=
  (Finset.norm_prod_le K u).trans (by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h)

private theorem norm_product_sub_le (K : Finset ι) (u v : ι → ℂ)
    {B E : ℝ} (hB : 1 ≤ B) (hE : 0 ≤ E) (hu : ∀ a ∈ K, ‖u a‖ ≤ B)
    (hv : ∀ a ∈ K, ‖v a‖ ≤ B) (h : ∀ a ∈ K, ‖u a - v a‖ ≤ E) :
    ‖(∏ a ∈ K, u a) - ∏ a ∈ K, v a‖ ≤ (K.card : ℝ) * E * B ^ K.card := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set U := ∏ i ∈ K, u i
    set V := ∏ i ∈ K, v i
    have hU : ‖U‖ ≤ B ^ K.card := norm_product_le K u fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hUV : ‖U - V‖ ≤ (K.card : ℝ) * E * B ^ K.card :=
      ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
        (fun i hi => hv i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have he : u a * U - v a * V = (u a - v a) * U + v a * (U - V) := by ring
    rw [he]
    calc
      _ ≤ ‖(u a - v a) * U‖ + ‖v a * (U - V)‖ := norm_add_le _ _
      _ ≤ E * B ^ K.card + B * ((K.card : ℝ) * E * B ^ K.card) := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (h a (Finset.mem_insert_self _ _)) hU (norm_nonneg _) hE)
          (mul_le_mul (hv a (Finset.mem_insert_self _ _)) hUV (norm_nonneg _)
            (zero_le_one.trans hB))
      _ ≤ _ := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have hPow : 0 ≤ E * B ^ K.card := mul_nonneg hE (pow_nonneg (zero_le_one.trans hB) _)
        nlinarith only [mul_nonneg hPow (sub_nonneg.mpr hB)]

omit [DecidableEq ι] in
private theorem surplus_bound {δ B : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hStep : δ * B ≤ 1)
    (K : Finset ι) (u : ι → ℂ) (hu : ∀ a ∈ K, ‖u a‖ ≤ B)
    {n w : ℕ} (hw : n < w) (hCard : K.card ≤ w) :
    ‖(δ : ℂ) ^ (w - n) * ∏ a ∈ K, u a‖ ≤ δ * B ^ (n+1) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  refine (mul_le_mul_of_nonneg_left
    ((norm_product_le K u hu).trans (pow_le_pow_right₀ hB hCard)) (pow_nonneg hδ.le _)).trans ?_
  calc
    δ ^ (w - n) * B ^ w = B ^ n * (δ * B) ^ (w - n) := by
      rw [mul_pow, ← mul_assoc, mul_comm (B^n) (δ^(w-n)), mul_assoc, ← pow_add,
        Nat.add_sub_of_le hw.le]
    _ ≤ B^n * (δ * B) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hB) _)
      simpa only [pow_one] using pow_le_pow_of_le_one
        (mul_nonneg hδ.le (zero_le_one.trans hB)) hStep (show 1 ≤ w - n by omega)
    _ = _ := by rw [pow_succ]; ring

/-- The top-degree coefficient controls the mixed difference uniformly
as the step shrinks. The small jet error enters linearly and without
an inverse power of the step. -/
theorem normalizedDifference_error (J : Finset α) (A : Finset ι)
    (support : ι → Finset α) (hSupport : ∀ a ∈ A, support a ⊆ J)
    (hNonempty : ∀ a ∈ A, 1 ≤ (support a).card)
    (F₀ : ℂ) (c ideal : ι → ℂ) {δ B ε : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hStep : δ * B ≤ 1) (hε : 0 ≤ ε)
    (hc : ∀ a ∈ A, ‖c a‖ ≤ B / 2) (hI : ∀ a ∈ A, ‖ideal a‖ ≤ B)
    (hJet : ∀ a ∈ A, ‖c a - ideal a‖ ≤ ε) :
    ‖normalizedDifference δ J (differenceVertex δ A support F₀ c) -
      Complex.exp F₀ * ∑ K ∈ A.powerset.filter
        (fun K => K.biUnion support = J ∧ coverDegree support K = J.card),
        ∏ a ∈ K, ideal a‖ ≤
      ‖Complex.exp F₀‖ * (2 : ℝ)^A.card *
        ((J.card : ℝ) * (ε + δ * B^2) * B^J.card + δ * B^(J.card+1)) := by
  classical
  let b (a : ι) := normalizedAtom δ (support a).card (c a)
  let S := A.powerset.filter (fun K => K.biUnion support = J)
  let M := (J.card : ℝ) * (ε + δ * B^2) * B^J.card + δ * B^(J.card+1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hFilter : A.powerset.filter (fun K => K.biUnion support = J ∧ coverDegree support K = J.card) =
      S.filter (fun K => coverDegree support K = J.card) := by simp only [S, Finset.filter_filter]
  have hb (a : ι) (ha : a ∈ A) : ‖b a‖ ≤ B :=
    (normalizedAtom_bounds hδ hB hStep (hNonempty a ha) (hc a ha)).1
  have hDiff (a : ι) (ha : a ∈ A) : ‖b a - ideal a‖ ≤ ε + δ * B^2 := by
    rw [show b a - ideal a = (b a - c a) + (c a - ideal a) by ring, add_comm ε]
    exact (norm_add_le _ _).trans (add_le_add
      (normalizedAtom_bounds hδ hB hStep (hNonempty a ha) (hc a ha)).2 (hJet a ha))
  have hTerms :
      (∑ K ∈ S.filter (fun K => coverDegree support K = J.card), ∏ a ∈ K, ideal a) =
        ∑ K ∈ S, if coverDegree support K = J.card then ∏ a ∈ K, ideal a else 0 :=
    Finset.sum_filter _ _
  rw [normalized_cover hδ J A support hSupport, hFilter, hTerms, ← mul_sub,
    norm_mul, mul_assoc ‖Complex.exp F₀‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ K ∈ S, M := by
      apply Finset.sum_le_sum
      intro K hk
      obtain ⟨hkA, hkCover⟩ := Finset.mem_filter.mp hk
      have hSub := Finset.mem_powerset.mp hkA
      have hDeg : J.card ≤ coverDegree support K := hkCover ▸ Finset.card_biUnion_le
      have hCard : K.card ≤ coverDegree support K := by
        rw [coverDegree, Finset.card_eq_sum_ones K]
        exact Finset.sum_le_sum fun a ha => hNonempty a (hSub ha)
      change ‖(δ : ℂ)^(coverDegree support K - J.card) * (∏ a ∈ K, b a) -
        (if coverDegree support K = J.card then ∏ a ∈ K, ideal a else 0)‖ ≤ M
      by_cases he : coverDegree support K = J.card
      · rw [he, Nat.sub_self, pow_zero, one_mul, ite_eq_left rfl]
        have hKn : K.card ≤ J.card := hCard.trans_eq he
        refine (norm_product_sub_le K b ideal hB (by positivity)
          (fun a ha => hb a (hSub ha)) (fun a ha => hI a (hSub ha))
          (fun a ha => hDiff a (hSub ha))).trans ?_
        dsimp only [M]
        refine le_trans ?_ (le_add_of_nonneg_right (show 0 ≤ δ * B^(J.card+1) by positivity))
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hKn) (by positivity))
          (pow_le_pow_right₀ hB hKn) (by positivity) (by positivity)
      · rw [ite_eq_right he, sub_zero]
        refine (surplus_bound hδ hB hStep K b (fun a ha => hb a (hSub ha))
          (lt_of_le_of_ne hDeg (Ne.symm he)) hCard).trans ?_
        dsimp only [M]
        exact le_add_of_nonneg_left (by positivity)
    _ = (S.card : ℝ) * M := by simp
    _ ≤ (2 : ℝ) ^ A.card * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM
      have hN : S.card ≤ 2 ^ A.card := (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset A)
      exact_mod_cast hN

/-- If every selected pair has a first leg on which all competing singleton and pair
coefficients vanish, only the selected matching can contribute to the minimal-cover sum. -/
theorem minimalCover_eq_ownPairs (J : Finset α) (A P : Finset ι)
    (support : ι → Finset α) (ideal : ι → ℂ)
    (hNonempty : ∀ a ∈ A, 1 ≤ (support a).card)
    (hP : P ⊆ A) (hCover : P.biUnion support = J) (hDeg : coverDegree support P = J.card)
    (hFirst : ∀ a ∈ P, ∃ j ∈ support a, ∀ a' ∈ A, a' ≠ a → j ∈ support a' → ideal a' = 0) :
    (∑ K ∈ A.powerset.filter (fun K => K.biUnion support = J ∧ coverDegree support K = J.card),
      ∏ a ∈ K, ideal a) = ∏ a ∈ P, ideal a := by
  classical
  apply Finset.sum_eq_single P
  · intro K hK hKP
    obtain ⟨hkA, hkCover, hkDeg⟩ := Finset.mem_filter.mp hK
    have hkSub := Finset.mem_powerset.mp hkA
    by_contra hprod
    have hPK : P ⊆ K := by
      intro a ha
      obtain ⟨j, hj, hFirst'⟩ := hFirst a ha
      have hjJ : j ∈ J := hCover ▸ Finset.mem_biUnion.mpr ⟨a, ha, hj⟩
      obtain ⟨a', ha', hj'⟩ := Finset.mem_biUnion.mp (hkCover.symm ▸ hjJ)
      by_cases he : a' = a
      · simpa only [he] using ha'
      · exact False.elim (hprod (Finset.prod_eq_zero ha' (hFirst' a' (hkSub ha') he hj')))
    obtain ⟨a, haK, haP⟩ := Finset.not_subset.mp
      (fun hkP => hKP (Finset.Subset.antisymm hkP hPK))
    have hSum : 1 ≤ coverDegree support (K \ P) := by
      unfold coverDegree
      exact (hNonempty a (hkSub haK)).trans (Finset.single_le_sum (f := fun j => (support j).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨haK, haP⟩))
    have he : coverDegree support (K \ P) + coverDegree support P = coverDegree support K :=
      Finset.sum_sdiff hPK
    omega
  · intro h
    exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hCover, hDeg⟩))

/-- The pointwise error for the product over `P` in one choice of slots. Every other minimal
cover uses a jet error, and every nonminimal cover carries a positive power of the step. -/
theorem normalizedDifference_ownPairs_error (J : Finset α) (A P : Finset ι)
    (support : ι → Finset α) (hSupport : ∀ a ∈ A, support a ⊆ J)
    (hNonempty : ∀ a ∈ A, 1 ≤ (support a).card)
    (hP : P ⊆ A) (hCover : P.biUnion support = J) (hDeg : coverDegree support P = J.card)
    (F₀ : ℂ) (c ideal : ι → ℂ)
    (hFirst : ∀ a ∈ P, ∃ j ∈ support a, ∀ a' ∈ A, a' ≠ a → j ∈ support a' → ideal a' = 0)
    {δ B ε : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hStep : δ * B ≤ 1) (hε : 0 ≤ ε)
    (hc : ∀ a ∈ A, ‖c a‖ ≤ B / 2) (hI : ∀ a ∈ A, ‖ideal a‖ ≤ B)
    (hJet : ∀ a ∈ A, ‖c a - ideal a‖ ≤ ε) :
    ‖normalizedDifference δ J (differenceVertex δ A support F₀ c) -
      Complex.exp F₀ * ∏ a ∈ P, ideal a‖ ≤
      ‖Complex.exp F₀‖ * (2 : ℝ)^A.card *
        ((J.card : ℝ) * (ε + δ * B^2) * B^J.card + δ * B^(J.card+1)) := by
  rw [← minimalCover_eq_ownPairs J A P support ideal hNonempty hP hCover hDeg hFirst]
  exact normalizedDifference_error J A support hSupport hNonempty F₀ c ideal
    hδ hB hStep hε hc hI hJet

end QG.Scalar.Measurements.Area.Synthesis
