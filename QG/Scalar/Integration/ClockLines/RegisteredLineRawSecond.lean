import QG.Scalar.Integration.ClockLines.RegisteredLineGateJets
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeCorrection
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! The numerator's global second derivative price on the signed native energy chart. -/

noncomputable section

open Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Fields
open private tubeRatio_subpower_add tubeRatio_subpower_const tubeRatio_subpower_mul
  tubeRatio_subpower_pow from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem lineJet_sum_le {k : ℕ} (hk : k ≤ 2) {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ≤ k, f i ≤ C) :
    (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * f i) ≤ 4 * C := by
  have hChoose : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) ≤ 4 := by
    interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * C :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (h i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi))
          (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) * C := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hChoose hC

private theorem lineCutoff_second_le {b : ℝ} (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F : SignedFreeNativeEnergy b → ℝ) (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F)
    (z : SignedFreeNativeEnergy b) (hz : ‖z‖ ≤ 2) {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hFit : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n F z‖ ≤ A)
    (hGate : let a (t : ℝ) := χ t ^ 2 / 2
      let e (y : SignedFreeNativeEnergy b) := ‖y‖ ^ 2
      ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (deriv a ∘ e) z‖ ≤ K ∧
        ‖iteratedFDeriv ℝ n (iteratedDeriv 2 a ∘ e) z‖ ≤ K) :
    ‖iteratedFDeriv ℝ 2 (signedFreeNativeCutoffTerms hb χ F (ContinuousLinearMap.id ℝ _)) z‖ ≤
      288 * (K * (b^2 * A)) := by
  let I := ContinuousLinearMap.id ℝ (SignedFreeNativeEnergy b)
  let a (t : ℝ) := χ t ^ 2 / 2
  let e (y : SignedFreeNativeEnergy b) := ‖y‖ ^ 2
  let d (i : ℕ) := ‖iteratedFDeriv ℝ i F z‖
  let c₁ (i : ℕ) := ‖iteratedFDeriv ℝ i (deriv a ∘ e) z‖
  let c₂ (i : ℕ) := ‖iteratedFDeriv ℝ i (iteratedDeriv 2 a ∘ e) z‖
  let m (i : ℕ) := if i = 0 then ‖z‖ else if i = 1 then 1 else 0
  let p (k : ℕ) := b^2 * ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * m i * m (k-i)
  let q (k : ℕ) := b^2 * ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * d (i+1) * m (k-i)
  have hm (i : ℕ) : 0 ≤ m i ∧ m i ≤ 2 := by
    dsimp only [m]
    split_ifs
    · exact ⟨norm_nonneg z, hz⟩
    · norm_num
    · norm_num
  have hp (k : ℕ) (hk : k ≤ 2) : p k ≤ 16 * b^2 := by
    unfold p
    simp_rw [mul_assoc]
    calc
      _ ≤ b^2 * (4 * (2 * 2)) :=
        mul_le_mul_of_nonneg_left
          (lineJet_sum_le hk (by norm_num) fun i _ =>
            mul_le_mul (hm i).2 (hm (k-i)).2 (hm (k-i)).1 (by norm_num))
          (sq_nonneg _)
      _ = _ := by ring
  have hq (k : ℕ) (hk : k ≤ 2) : q k ≤ 8 * (b^2 * A) := by
    unfold q
    simp_rw [mul_assoc]
    calc
      _ ≤ b^2 * (4 * (A * 2)) :=
        mul_le_mul_of_nonneg_left (lineJet_sum_le hk (by positivity) fun i hi =>
          mul_le_mul (hFit (i+1) (by omega)) (hm (k-i)).2 (hm (k-i)).1 hA) (sq_nonneg _)
      _ = _ := by ring
  have hInner (k : ℕ) (hk : k ≤ 2) :
      (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * d i * p (k-i)) ≤
        64 * (b^2 * A) := by
    simp_rw [mul_assoc]
    calc
      _ ≤ 4 * (A * (16 * b^2)) := lineJet_sum_le hk (by positivity) fun i hi =>
        (mul_le_mul_of_nonneg_left (hp (k-i) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hFit i (by omega)) (by positivity))
      _ = _ := by ring
  have hFirst :
      (∑ i ∈ Finset.range (2+1), ((2 : ℕ).choose i : ℝ) * c₂ i *
        (∑ l ∈ Finset.range (2-i+1), ((2-i).choose l : ℝ) * d l * p (2-i-l))) ≤
        4 * (K * (64 * (b^2 * A))) := by
    simp_rw [mul_assoc]
    refine lineJet_sum_le (k := 2) le_rfl (by positivity) fun i hi => ?_
    have h := hInner (2-i) (Nat.sub_le _ _)
    simp_rw [mul_assoc] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hGate i hi).2 (by positivity))
  have hSecond :
      (∑ i ∈ Finset.range (2+1), ((2 : ℕ).choose i : ℝ) * c₁ i * q (2-i)) ≤
        4 * (K * (8 * (b^2 * A))) := by
    simp_rw [mul_assoc]
    exact lineJet_sum_le (k := 2) le_rfl (by positivity) fun i hi =>
      (mul_le_mul_of_nonneg_left (hq (2-i) (Nat.sub_le _ _)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hGate i hi).1 (by positivity))
  have hId : ‖I‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg I) ContinuousLinearMap.norm_id_le
  refine (signedFreeNativeCutoffTerms_iteratedFDeriv_le hb χ F I hχ hF z (n := 2) le_rfl).trans ?_
  have hSum := mul_le_mul_of_nonneg_right (add_le_add hFirst hSecond) (sq_nonneg ‖I‖)
  refine hSum.trans ((mul_le_of_le_one_right (by positivity) hId).trans_eq ?_)
  ring

/-- The fixed gate and the paid fit and white jets yield a single subpower
second derivative price on the entire signed native energy chart. -/
theorem lineRaw_second_subpower (s : Schedule) (hGate : s.χ = dyadicGate s.floor)
    (hb : ∀ j, 0 ≤ s.band j)
    (F H : ∀ j, SignedFreeNativeEnergy (s.band j) → ℝ)
    (A W C₂ : ℕ → ℝ) (hA : subpower atTop r A 0) (hW : subpower atTop r W 0)
    (hC₂ : subpower atTop r C₂ 0)
    (hF : ∀ j, ContDiff ℝ 3 (F j)) (hH : ∀ j, ContDiff ℝ 2 (H j))
    (hFit : ∀ j z, ‖z‖ ≤ 2 → ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (F j) z‖ ≤ A j)
    (hWhite : ∀ j z, ‖z‖ ≤ 2 → ‖H j z‖ ≤ W j ∧ ‖fderiv ℝ (H j) z‖ ≤ W j ∧
      ‖iteratedFDeriv ℝ 2 (H j) z‖ ≤ C₂ j) :
    let χ (j : ℕ) (t : ℝ) := s.χ j (r j * t)
    let raw (j : ℕ) := physicalTraceNativeCorrection (hb j) (χ j) (F j) (H j)
    (∀ j z, 2 < ‖z‖ → raw j z = 0) →
    ∃ P : ℕ → ℝ, subpower atTop r P 0 ∧
      ∀ j z, ‖iteratedFDeriv ℝ 2 (raw j) z‖ ≤ P j := by
  intro χ raw hOff
  obtain ⟨K, hK, hJets⟩ := lineGate_jets
  let P (j : ℕ) := 4 * (K * (W j + C₂ j)) + 288 * (K * ((s.band j)^2 * A j))
  have hBand := (s.slow s.band (by simp)).2.1
  have hFixed := tubeRatio_subpower_const K
  have hP : subpower atTop r P 0 :=
    tubeRatio_subpower_add
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 4)
        (tubeRatio_subpower_mul hFixed (tubeRatio_subpower_add hW hC₂)))
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 288)
        (tubeRatio_subpower_mul hFixed (tubeRatio_subpower_mul (tubeRatio_subpower_pow hBand 2) hA)))
  refine ⟨P, hP, fun j z => ?_⟩
  have hA₀ : 0 ≤ A j := (norm_nonneg _).trans (hFit j 0 (by simp) 0 (by decide))
  have hAtZero := hWhite j 0 (by simp)
  have hW₀ : 0 ≤ W j := (norm_nonneg _).trans hAtZero.1
  have hC₂₀ : 0 ≤ C₂ j := (norm_nonneg _).trans hAtZero.2.2
  by_cases hz : ‖z‖ ≤ 2
  · let E := SignedFreeNativeEnergy (s.band j)
    let G (y : E) := χ j (‖y‖ ^ 2) ^ 2
    let Q := signedFreeNativeCutoffTerms (hb j) (χ j) (F j) (ContinuousLinearMap.id ℝ E)
    have hχ : ContDiff ℝ 4 (χ j) := by
      simp only [χ, hGate]
      exact ((dyadicGate_support s.floor j).1 4).comp (contDiff_const.mul contDiff_id)
    have hG : ContDiff ℝ 2 G :=
      (((hχ.of_le (by decide)).comp (contDiff_id.norm_sq ℝ)).pow 2)
    have hQ : ContDiff ℝ 2 Q :=
      signedFreeNativeCutoffTerms_contDiff (hb j) (χ j) (F j) _ hχ (hF j)
    have hGates : let a (t : ℝ) := χ j t ^ 2 / 2
        let e (y : E) := ‖y‖ ^ 2
        ∀ n ≤ 2, ‖iteratedFDeriv ℝ n G z‖ ≤ K ∧
          ‖iteratedFDeriv ℝ n (deriv a ∘ e) z‖ ≤ K ∧
          ‖iteratedFDeriv ℝ n (iteratedDeriv 2 a ∘ e) z‖ ≤ K := by
      simpa only [G, χ, hGate] using hJets s.floor j (s.band j) z hz
    have hWhite' (n : ℕ) (hn : n ≤ 2) :
        ‖iteratedFDeriv ℝ n (H j) z‖ ≤ W j + C₂ j := by
      obtain ⟨h₀, h₁, h₂⟩ := hWhite j z hz
      interval_cases n
      · rw [norm_iteratedFDeriv_zero]
        exact h₀.trans (le_add_of_nonneg_right hC₂₀)
      · rw [norm_iteratedFDeriv_one]
        exact h₁.trans (le_add_of_nonneg_right hC₂₀)
      · exact h₂.trans (le_add_of_nonneg_left hW₀)
    have hProduct : ‖iteratedFDeriv ℝ 2 (G * H j) z‖ ≤ 4 * (K * (W j + C₂ j)) := by
      refine (norm_iteratedFDeriv_mul_le hG (hH j) z (n := 2) le_rfl).trans ?_
      simp_rw [mul_assoc]
      exact lineJet_sum_le (k := 2) le_rfl (by positivity) fun i hi =>
        mul_le_mul (hGates i hi).1 (hWhite' (2-i) (Nat.sub_le _ _)) (norm_nonneg _) hK
    have hCutoff := lineCutoff_second_le (hb j) (χ j) (F j) hχ (hF j) z hz hA₀ hK
      (hFit j z hz) (fun n hn => (hGates n hn).2)
    change ‖iteratedFDeriv ℝ 2 ((G * H j) + Q) z‖ ≤ P j
    have hSmoothProduct : ContDiff ℝ 2 (G * H j) := hG.mul (hH j)
    rw [iteratedFDeriv_add_apply hSmoothProduct.contDiffAt hQ.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add hProduct hCutoff)
  · have hz' := lt_of_not_ge hz
    have hZero : raw j =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with y hy
      exact hOff j y hy
    rw [(hZero.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp only [Pi.zero_def, iteratedFDeriv_fun_zero, norm_zero]
    dsimp only [P]
    positivity

end QG.Scalar.Integration.RegisteredClockBlocks
