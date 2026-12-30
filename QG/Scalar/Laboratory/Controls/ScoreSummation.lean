import QG.Scalar.Laboratory.Controls.ScoreFourier

/-! Finite Fourier prices for the measured score tones. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel

/-- The exact spatial weight used in the canonical angular price. -/
def scoreModeWeight (s : ℕ) (Q : ℝ) (divide : Bool) (l : ℤ) (k : Space3) : ℝ :=
  (Real.sqrt (1 + (l : ℝ)^2) * bracket k)^s /
    (if divide then bracket (k + (Q*l) • axis 2) else 1)

theorem continuous_scoreModeWeight (s : ℕ) (Q : ℝ) (divide : Bool) (l : ℤ) :
    Continuous (scoreModeWeight s Q divide l) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  have hbase : Continuous (fun k => (Real.sqrt (1 + (l : ℝ)^2) * bracket k)^s) :=
    (continuous_const.mul hc).pow s
  have hden : Continuous (fun k : Space3 => if divide then bracket (k + (Q*l) • axis 2) else 1) := by
    cases divide
    · simpa only [Bool.false_eq_true, ite_false] using (continuous_const : Continuous (fun _ : Space3 => (1 : ℝ)))
    · change Continuous (bracket ∘ (fun k : Space3 => k + (Q*l) • axis 2))
      exact hc.comp (continuous_id.add continuous_const)
  unfold scoreModeWeight
  apply hbase.div hden
  intro k
  split_ifs
  · unfold bracket
    positivity
  · exact one_ne_zero

def scoreModePrice (s : ℕ) (Q : ℝ) (divide one : Bool) (l : ℤ) (F : Space3 → ℂ) : ℝ≥0∞ :=
  let G := fun k => (scoreModeWeight s Q divide l k : ℂ) * F k
  eLpNorm G 1 volume + if one then 0 else eLpNorm G 2 volume

/-- The canonical price of a profile whose Fourier rows have a finite
tone decomposition is bounded by the sum of the individual prices.
The mean-only price drops nonzero tones before taking norms. -/
theorem aNorm_le_sum_scoreModePrice {ι : Type*} [Fintype ι]
    (f : Periodic) (m : ι → ℤ) (F : ι → Space3 → ℂ)
    (h : ∀ l k, harmonic f l k = ∑ i, if m i = l then F i k else 0)
    (s : ℕ) (Q : ℝ) (divide onlyMean one : Bool) :
    aNorm s f Q divide onlyMean one ≤
      ∑ i, if onlyMean ∧ m i ≠ 0 then 0 else scoreModePrice s Q divide one (m i) (F i) := by
  classical
  let cost (i : ι) : ℝ≥0∞ :=
    if onlyMean ∧ m i ≠ 0 then 0 else scoreModePrice s Q divide one (m i) (F i)
  let G (l : ℤ) (i : ι) (k : Space3) : ℂ :=
    if m i = l then (scoreModeWeight s Q divide l k : ℂ) * F i k else 0
  have hm (l : ℤ) :
      (fun k => (scoreModeWeight s Q divide l k : ℂ) * harmonic f l k) = ∑ i, G l i := by
    funext k
    simp only [h, Finset.mul_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : m i = l <;> simp [G, hi]
  change (∑' l : ℤ, if onlyMean ∧ l ≠ 0 then 0 else
    scoreModePrice s Q divide one l (harmonic f l)) ≤ ∑ i, cost i
  calc
    _ ≤ ∑' l : ℤ, ∑ i, if m i = l then cost i else 0 := by
      apply ENNReal.tsum_le_tsum
      intro l
      by_cases hl : onlyMean ∧ l ≠ 0
      · exact (ite_eq_left hl).trans_le bot_le
      rw [ite_eq_right hl, scoreModePrice, hm]
      have hnorm (p : ℝ≥0∞) (hp : 1 ≤ p) :
          eLpNorm (∑ i, G l i) p volume ≤ ∑ i, eLpNorm (G l i) p volume :=
        eLpNorm_sum_le hp
      have heq : (∑ i, (eLpNorm (G l i) 1 volume + if one then 0 else eLpNorm (G l i) 2 volume)) =
          ∑ i, if m i = l then cost i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : m i = l
        · simp only [hi, ite_true, G, cost, hl, ite_false, scoreModePrice]
        · simp [G, hi]
      rw [← heq, Finset.sum_add_distrib]
      cases one <;> simp only [Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero] at *
      · exact add_le_add (hnorm 1 le_rfl) (hnorm 2 (by norm_num))
      · simpa only [add_zero] using hnorm 1 le_rfl
    _ = ∑' l : ℤ, ∑' i : ι, if m i = l then cost i else 0 := by simp only [tsum_fintype]
    _ = ∑' i : ι, ∑' l : ℤ, if m i = l then cost i else 0 := ENNReal.tsum_comm
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      rw [tsum_eq_single (m i)]
      · simp
      · intro l hl
        exact ite_eq_right (Ne.symm hl)

private theorem scoreTransform_reflect (f : Test) (k : Space3) :
    conj (transform f (-k)) = transform f k := by
  unfold transform
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [inner_neg_left, Complex.ofReal_neg, map_mul, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_neg, neg_mul]

/-- The negative tone of a real score is the reflected complex conjugate
of its positive tone, with both tones shifted by their physical carrier. -/
theorem scoreMinus_reflect (Q : ℝ) (l : ℤ) (u v : Test) (k : Space3) :
    scoreMinus Q l u v k = conj (scorePlus Q l u v (-k)) := by
  simp only [scorePlus, scoreMinus, map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
  have hk : -k + (Q * (l : ℝ)) • axis 2 = -(k - (Q * (l : ℝ)) • axis 2) := by abel
  rw [hk, scoreTransform_reflect, scoreTransform_reflect, neg_mul, sub_neg_eq_add]

/-- The two shifted Fourier prices agree under reflection of momentum
and conjugation of the Fourier row. -/
theorem scoreModePrice_reflect (s : ℕ) (Q : ℝ) (divide one : Bool) (l : ℤ)
    (F : Space3 → ℂ) (hF : AEStronglyMeasurable F volume) :
    scoreModePrice s Q divide one (-l) (fun k => conj (F (-k))) =
      scoreModePrice s Q divide one l F := by
  have hw (k : Space3) : scoreModeWeight s Q divide (-l) k = scoreModeWeight s Q divide l (-k) := by
    have hk : k + (Q * ((-l : ℤ) : ℝ)) • axis 2 = -(-k + (Q * (l : ℝ)) • axis 2) := by
      simp only [Int.cast_neg, mul_neg, neg_smul]
      abel
    simp only [scoreModeWeight, hk]
    simp only [Int.cast_neg, neg_sq, bracket, norm_neg]
  let G : Space3 → ℂ := fun k => (scoreModeWeight s Q divide l k : ℂ) * F k
  have hW : AEStronglyMeasurable (fun k : Space3 => (scoreModeWeight s Q divide l k : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_scoreModeWeight s Q divide l)).aestronglyMeasurable
  have hG : AEStronglyMeasurable G volume := hW.mul hF
  have he :
      (fun k => (scoreModeWeight s Q divide (-l) k : ℂ) * conj (F (-k))) =
        (fun k => conj (G k)) ∘ fun k => -k := by
    funext k
    simp only [hw, Function.comp_apply, G, map_mul, Complex.conj_ofReal]
  unfold scoreModePrice
  rw [he]
  have hn (p : ℝ≥0∞) : eLpNorm ((fun k => conj (G k)) ∘ fun k => -k) p volume =
      eLpNorm G p volume := by
    change eLpNorm (star G ∘ Neg.neg) p volume = eLpNorm G p volume
    rw [eLpNorm_comp_measurePreserving hG.star (Measure.measurePreserving_neg volume)]
    exact eLpNorm_congr_norm_ae hG.star hG (Eventually.of_forall fun k => Complex.norm_conj (G k))
  let H := (fun k => conj (G k)) ∘ fun k => -k
  change eLpNorm H 1 volume + (if one then 0 else eLpNorm H 2 volume) =
    eLpNorm G 1 volume + (if one then 0 else eLpNorm G 2 volume)
  rw [show eLpNorm H 1 volume = eLpNorm G 1 volume from hn 1,
    show eLpNorm H 2 volume = eLpNorm G 2 volume from hn 2]

private theorem scoreTransform_continuous (f : Test) : Continuous (transform f) := by
  rw [show transform f = (Boson.Labels.transformSchwartz f : Space3 → ℂ) from
    funext fun k => (Boson.Labels.transformSchwartz_apply f k).symm]
  exact (Boson.Labels.transformSchwartz f).continuous

private theorem scorePlus_continuous (Q : ℝ) (m : ℤ) (u v : Test) :
    Continuous (scorePlus Q m u v) := by
  unfold scorePlus
  have hu := (scoreTransform_continuous u).comp
    (continuous_id.add (continuous_const : Continuous (fun _ : Space3 => (Q*m) • axis 2)))
  have hv := (scoreTransform_continuous v).comp
    (continuous_id.add (continuous_const : Continuous (fun _ : Space3 => (Q*m) • axis 2)))
  exact (hu.sub (continuous_const.mul hv)).div_const 2

/-- The whole two-tone price is bounded by twice the sum of the
original-tone prices, with exact selection of the angular mean. -/
theorem aNorm_scoreProfile_le {ι : Type*} [Fintype ι] (Q : ℝ) (m : ι → ℤ)
    (u v : ι → Test) (s : ℕ) (divide onlyMean one : Bool) :
    aNorm s (scoreProfile Q m u v) Q divide onlyMean one ≤
      ∑ i, if onlyMean ∧ m i ≠ 0 then 0
        else 2 * scoreModePrice s Q divide one (m i) (scorePlus Q (m i) (u i) (v i)) := by
  let M : ι ⊕ ι → ℤ := Sum.elim m (fun i => -m i)
  let F : ι ⊕ ι → Space3 → ℂ :=
    Sum.elim (fun i => scorePlus Q (m i) (u i) (v i)) (fun i => scoreMinus Q (m i) (u i) (v i))
  have hH (l : ℤ) (k : Space3) :
      harmonic (scoreProfile Q m u v) l k = ∑ i, if M i = l then F i k else 0 := by
    rw [harmonic_scoreProfile, Fintype.sum_sum_type]
    congr 1
  refine (aNorm_le_sum_scoreModePrice _ M F hH s Q divide onlyMean one).trans_eq ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hRf : scoreMinus Q (m i) (u i) (v i) =
      fun k => conj (scorePlus Q (m i) (u i) (v i) (-k)) :=
    funext (scoreMinus_reflect Q (m i) (u i) (v i))
  have hR := scoreModePrice_reflect s Q divide one (m i) (scorePlus Q (m i) (u i) (v i))
    (scorePlus_continuous _ _ _ _).aestronglyMeasurable
  by_cases hm : onlyMean ∧ m i ≠ 0
  · simp [M, hm.1, hm.2]
  · simp only [M, F, Sum.elim_inl, Sum.elim_inr, neg_ne_zero, hm, ite_false, hRf, hR, two_mul]

end QG.Scalar.Laboratory
