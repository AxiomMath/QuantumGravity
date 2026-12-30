import QG.Scalar.Scattering.Collision.Generators.TimedDuhamelJetRecursion
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedWeightRest

/-! Weighted norm estimates for the literal finite Duhamel jets. -/

noncomputable section
open MeasureTheory NormedSpace Set
open scoped Interval

namespace QG.Scalar.Scattering
open ScalarModel

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀

private abbrev decode (a : ℝ) (ha : 0 ≤ a) : Op₀ :=
  fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) a ha

/-- A bounded exact transfer of an operator from input occupation weight
`a` to output occupation weight `b`. -/
def FixedTotalTimedJetWeightBound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (T : Op₀) (C : ℝ) : Prop :=
  ∃ V : Op₀, decode b hb * V = T * decode a ha ∧ ‖V‖ ≤ C

private theorem FixedTotalTimedJetWeightBound.mul
    {a b c C D : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} {hc : 0 ≤ c} {T U : Op₀}
    (hT : FixedTotalTimedJetWeightBound b c hb hc T C)
    (hU : FixedTotalTimedJetWeightBound a b ha hb U D) :
    FixedTotalTimedJetWeightBound a c ha hc (T * U) (C * D) := by
  obtain ⟨V,hV,hVN⟩ := hT
  obtain ⟨W,hW,hWN⟩ := hU
  refine ⟨V*W,?_ , (norm_mul_le _ _).trans
    (mul_le_mul hVN hWN (norm_nonneg _) ((norm_nonneg _).trans hVN))⟩
  rw [← mul_assoc, hV, mul_assoc, hW, ← mul_assoc]

private theorem fixedTotalTimedWeightCut_decode (b : ℝ) (hb : 0 ≤ b) (N : ℕ) :
    (fixedTotalWeightCut b hb N : Op₀) * decode b hb = fixedTotalOccupationCut N := by
  apply ContinuousLinearMap.ext
  intro u
  ext n
  change fixedTotalWeightCut b hb N (decode b hb u) n = fixedTotalOccupationCut N u n
  rw [fixedTotalWeightCut_apply, fixedTotalWeightDecode_apply, fixedTotalOccupationCut_apply]
  split_ifs
  · rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show b * (n : ℝ) + -b*n = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  · rfl

private theorem signed_time_abs_add {s t : ℝ} (hs : s ∈ uIcc 0 t) :
    |s| + |t-s| = |t| := by
  rcases le_total (0 : ℝ) t with ht | ht
  · rw [uIcc_of_le ht] at hs
    rw [abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg ht]
    ring
  · rw [uIcc_of_ge ht] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos (sub_nonpos.mpr hs.1), abs_of_nonpos ht]
    ring

set_option maxHeartbeats 1700000 in
/-- One induction step with an elapsed-time weight loss and spare weight
`δ`. The highest generator jet enters with coefficient `4 * |t|`.
Lower jets use the right propagator with spare weight `δ/2`. -/
theorem fixedTotal_timedDuhamelJet_weight_bound_step
    {K : ℝ → Op₀} {x : ℝ} {j : ℕ} (hj : 0 < j) (hK : ContDiffAt ℝ j K x)
    {δ : ℝ} (hδ : 0 < δ) (C P : ℕ → ℝ)
    (hC : ∀ l, 0 ≤ C l) (hP : ∀ k, 0 ≤ P k)
    (hProp : ∀ {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p), p ≤ 2 →
      ∀ r : ℝ, |r| ≤ p-q →
        FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq (exp (r • K x)) 2)
    (hGen : ∀ l, 0 < l → l ≤ j → ∀ {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p),
      p ≤ 2 → δ/4 ≤ p-q →
        FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq (iteratedDeriv l K x) (C l))
    (hLow : ∀ k, 0 < k → k < j → ∀ {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p),
      p ≤ 2 → ∀ r : ℝ, |r| + δ/2 ≤ p-q →
        FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq
          (iteratedDeriv k (fun y => exp (r • K y)) x) (P k))
    {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ 2) (t : ℝ) (ht : |t| + δ ≤ a-b) :
    FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
      (iteratedDeriv j (fun y => exp (t • K y)) x)
      (4 * |t| * C j + 2 * |t| * (∑ l ∈ (Finset.range j).erase 0, (j.choose l : ℝ)*C l*P (j-l))) := by
  let J (k : ℕ) (r : ℝ) := iteratedDeriv k (fun y => exp (r • K y)) x
  let G (l : ℕ) := iteratedDeriv l K x
  let L (s : ℝ) := exp ((t-s) • K x)
  let E := (Finset.range (j+1)).erase 0
  let W (l : ℕ) := if l = j then 2 else P (j-l)
  let M (l : ℕ) := (j.choose l : ℝ) * (2 * (C l * W l))
  have hProd (s : ℝ) (hs : s ∈ uIcc 0 t) (l : ℕ) (hl : l ∈ E) :
      FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
        (L s * (G l * J (j-l) s)) (2 * (C l * W l)) := by
    have hl₀ : 0 < l := Nat.pos_of_ne_zero (Finset.mem_erase.mp hl).1
    have hlJ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hl).2)
    let p := b + |t-s| + δ/2
    let q := b + |t-s| + δ/4
    have hAbs := signed_time_abs_add hs
    have hbq : b < q := by dsimp [q]; linarith [abs_nonneg (t-s)]
    have hqp : q < p := by dsimp [q,p]; linarith
    have hRight : |s| + δ/2 ≤ a-p := by dsimp [p]; linarith
    have hpa : p < a := by linarith [abs_nonneg s]
    have hq₂ := hqp.le.trans (hpa.le.trans ha)
    have hp₂ := hpa.le.trans ha
    have hq : 0 ≤ q := hb.trans hbq.le
    have hp : 0 ≤ p := hq.trans hqp.le
    have hU : FixedTotalTimedJetWeightBound a p (hb.trans hba.le) hp (J (j-l) s) (W l) := by
      by_cases h : l = j
      · subst l
        simpa only [W, ite_eq_left rfl, Nat.sub_self, J, iteratedDeriv_zero] using
          hProp hp hpa ha s (by linarith)
      · have hlt : l < j := lt_of_le_of_ne hlJ h
        simpa only [W, ite_eq_right h, J] using
          hLow (j-l) (Nat.sub_pos_of_lt hlt) (by omega) hp hpa ha s hRight
    have hV : FixedTotalTimedJetWeightBound p q hp hq (G l) (C l) :=
      hGen l hl₀ hlJ hq hqp hp₂ (by dsimp [p,q]; linarith)
    have hL : FixedTotalTimedJetWeightBound q b hq hb (L s) 2 :=
      hProp hb hbq hq₂ (t-s) (by dsimp [q]; linarith)
    exact hL.mul (hV.mul hU)
  have hSum : (∑ l ∈ E, M l) =
      4*C j + 2 * (∑ l ∈ (Finset.range j).erase 0, (j.choose l : ℝ)*C l*P (j-l)) := by
    have hjE : j ∈ E := Finset.mem_erase.mpr ⟨Nat.ne_of_gt hj,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
    have hErase : E.erase j = (Finset.range j).erase 0 := by
      ext l
      simp only [E, Finset.mem_erase, Finset.mem_range]
      omega
    have hjM : M j = 4*C j := by
      have hjW : W j = 2 := by simp [W]
      simp only [M,hjW,Nat.choose_self,Nat.cast_one,one_mul]
      ring
    rw [← Finset.sum_erase_add E M hjE, hjM, hErase, Finset.mul_sum, add_comm (4*C j)]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hlt : l < j := Finset.mem_range.mp (Finset.mem_erase.mp hl).2
    simp only [M,W,ite_eq_right (Nat.ne_of_lt hlt)]
    ring
  let F (s : ℝ) := L s * (∑ l ∈ E, j.choose l • (G l * J (j-l) s))
  have hInt : IntervalIntegrable F volume 0 t :=
    (continuous_bounded_signed_duhamel_integrand hK t).intervalIntegrable 0 t
  have hJet : J j t = ∫ s in 0..t, F s := iteratedDeriv_bounded_signed_duhamel hj hK t
  let da := decode a (hb.trans hba.le)
  have hSum₀ : 0 ≤ ∑ l ∈ (Finset.range j).erase 0, (j.choose l : ℝ)*C l*P (j-l) :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC l)) (hP (j-l)))
  apply exists_fixedTotalWeightEncode_clm_of_cut_bound b hb ((J j t).comp da)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg t)) (hC j))
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg t)) hSum₀))
  intro N
  let cut : Op₀ := fixedTotalWeightCut b hb N
  let V : Op₀ →L[ℂ] Op₀ := ContinuousLinearMap.mulLeftRight ℂ Op₀ cut da
  have hV (T : Op₀) : V T = cut * (T * da) := by
    simp only [V, ContinuousLinearMap.mulLeftRight_apply, mul_assoc]
  change ‖V (J j t)‖ ≤ _
  rw [hJet, ← V.intervalIntegral_comp_comm hInt]
  have hBound (s : ℝ) (hs : s ∈ uIoc 0 t) : ‖V (F s)‖ ≤ ∑ l ∈ E, M l := by
    have he : V (F s) = ∑ l ∈ E, j.choose l • V (L s * (G l * J (j-l) s)) := by
      simp only [F,Finset.mul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hm := map_nsmul (ContinuousLinearMap.mul ℂ Op₀ (L s)) (j.choose l) (G l * J (j-l) s)
      change L s * (j.choose l • (G l * J (j-l) s)) = j.choose l • (L s * (G l * J (j-l) s)) at hm
      rw [hm, map_nsmul]
    rw [he]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    obtain ⟨A,hA,hAn⟩ := hProd s (uIoc_subset_uIcc hs) l hl
    calc
      _ ≤ (j.choose l : ℝ) * ‖V (L s * (G l * J (j-l) s))‖ := norm_nsmul_le
      _ ≤ M l := by
        rw [hV, ← hA, ← mul_assoc, fixedTotalTimedWeightCut_decode b hb N]
        refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
        exact (mul_le_mul (norm_fixedTotalOccupationCut_le N) hAn
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hBound).trans_eq ?_
  rw [sub_zero, hSum]
  ring

end QG.Scalar.Scattering
