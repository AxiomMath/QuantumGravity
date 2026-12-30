import QG.Scalar.Measurements.Stations.Cells.StationCellJetIntegral
import Mathlib.Algebra.Order.Chebyshev

/-! A squared-integral bound when corresponding rows have moved to new cells. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_join {ι : Type} [Fintype ι] (f g : ι → ℝ → ℝ)
    {l r s t q : ι → ℝ} {H A : ℝ} (hH : 0 ≤ H) (hq : ∀ i, 0 ≤ q i)
    (hF : ∀ i, Continuous (f i) ∧ tsupport (f i) ⊆ Ioo (l i) (r i) ∧ r i - l i ≤ H)
    (hG : ∀ i, Continuous (g i) ∧ tsupport (g i) ⊆ Ioo (s i) (t i) ∧ t i - s i ≤ H)
    (hP : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hQ : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j)))
    (h : ∀ i x, |f i x - g i x| ≤ A * Real.sqrt (q i)) :
    let F := fun x => ((∑ i, f i x) - (∑ i, g i x))^2
    Integrable F ∧ (∫ x, F x) ≤ 4*H*A^2 * ∑ i, q i := by
  classical
  intro F
  let D (i : ι) (x : ℝ) := f i x - g i x
  have hFZero (i : ι) {x : ℝ} (hx : x ∉ Ioo (l i) (r i)) : f i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx ((hF i).2.1 hx'))
  have hGZero (i : ι) {x : ℝ} (hx : x ∉ Ioo (s i) (t i)) : g i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx ((hG i).2.1 hx'))
  have hVolume {a b : ℝ} (hab : b - a ≤ H) : volume (Ioo a b) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal hab
  have hRow (i : ι) : Integrable (fun x => (D i x)^2) ∧
      (∫ x, (D i x)^2) ≤ 2*H*A^2*q i := by
    let J := Ioo (l i) (r i) ∪ Ioo (s i) (t i)
    let M := J.indicator (fun _ => A^2 * q i)
    have hMeas : MeasurableSet J := measurableSet_Ioo.union measurableSet_Ioo
    have hMeasure : volume J ≤ ENNReal.ofReal (2*H) := by
      refine (measure_union_le _ _).trans ?_
      rw [two_mul, ENNReal.ofReal_add hH hH]
      exact add_le_add (hVolume (hF i).2.2) (hVolume (hG i).2.2)
    have hFinite : volume J ≠ ∞ := (hMeasure.trans_lt ENNReal.ofReal_lt_top).ne
    have hReal : (volume J).toReal ≤ 2*H := by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*H)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hMeasure
    have hDom (x : ℝ) : (D i x)^2 ≤ M x := by
      by_cases hx : x ∈ J
      · simpa only [D, M, indicator_of_mem hx, sq_abs, mul_pow, Real.sq_sqrt (hq i)] using
          pow_le_pow_left₀ (abs_nonneg _) (h i x) 2
      · have hf := hFZero i (fun hf => hx (Or.inl hf))
        have hg := hGZero i (fun hg => hx (Or.inr hg))
        simp [D, M, hx, hf, hg]
    have hM : Integrable M := (integrableOn_const hFinite).integrable_indicator hMeas
    have hContinuous : Continuous (fun x => (D i x)^2) := ((hF i).1.sub (hG i).1).pow 2
    have hInt : Integrable (fun x => (D i x)^2) := hM.mono' hContinuous.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hDom x)
    refine ⟨hInt, (integral_mono hInt hM hDom).trans ?_⟩
    change (∫ x, J.indicator (fun _ => A^2 * q i) x) ≤ _
    rw [integral_indicator hMeas, setIntegral_const, smul_eq_mul, Measure.real]
    exact (mul_le_mul_of_nonneg_right hReal (mul_nonneg (sq_nonneg A) (hq i))).trans_eq
      (mul_assoc _ _ _).symm
  have hOne (a b : ι → ℝ)
      (hDisjoint : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) (x : ℝ) :
      (Finset.univ.filter fun i => x ∈ Ioo (a i) (b i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    exact Set.disjoint_left.mp (hDisjoint hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  let G (x : ℝ) := ∑ i, (D i x)^2
  have hPoint (x : ℝ) : F x ≤ 2 * G x := by
    let S := Finset.univ.filter (fun i => x ∈ Ioo (l i) (r i))
    let T := Finset.univ.filter (fun i => x ∈ Ioo (s i) (t i))
    let K := S ∪ T
    have hCard : (K.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_union_le S T).trans (Nat.add_le_add (hOne l r hP x) (hOne s t hQ x))
    have hSum : (∑ i ∈ K, D i x) = ∑ i, D i x := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hf : x ∉ Ioo (l i) (r i) := fun hx => hi
        (Finset.mem_union_left T (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩))
      have hg : x ∉ Ioo (s i) (t i) := fun hx => hi
        (Finset.mem_union_right S (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩))
      simp only [D, hFZero i hf, hGZero i hg, sub_self]
    calc
      F x = (∑ i ∈ K, D i x)^2 := by
        change ((∑ i, f i x) - (∑ i, g i x))^2 = _
        rw [hSum, ← Finset.sum_sub_distrib]
      _ ≤ (K.card : ℝ) * ∑ i ∈ K, (D i x)^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 2 * ∑ i ∈ K, (D i x)^2 :=
        mul_le_mul_of_nonneg_right hCard (Finset.sum_nonneg fun i _ => sq_nonneg (D i x))
      _ ≤ 2 * G x := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg (D i x))
        (by norm_num)
  have hGInt : Integrable (fun x => 2 * G x) :=
    (integrable_finsetSum Finset.univ (fun i _ => (hRow i).1)).const_mul 2
  have hFCont : Continuous F :=
    ((continuous_finsetSum _ fun i _ => (hF i).1).sub
      (continuous_finsetSum _ fun i _ => (hG i).1)).pow 2
  have hFInt : Integrable F := hGInt.mono' hFCont.aestronglyMeasurable
    (ae_of_all _ fun x => by
      have hNonneg : 0 ≤ F x := sq_nonneg _
      rw [Real.norm_of_nonneg hNonneg]
      exact hPoint x)
  refine ⟨hFInt, (integral_mono hFInt hGInt hPoint).trans ?_⟩
  calc
    _ = 2 * ∑ i, ∫ x, (D i x)^2 := by
      simp only [G, integral_const_mul, integral_finsetSum Finset.univ (fun i _ => (hRow i).1)]
    _ ≤ 2 * ∑ i, 2*H*A^2*q i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hRow i).2) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

end QG.Scalar.Measurements.Stations
