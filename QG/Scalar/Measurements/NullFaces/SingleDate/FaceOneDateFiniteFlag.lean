import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteRelative
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFlagBound

/-! The dyad flag inequality for the original finite-reference information test. -/

noncomputable section
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

private theorem dyadRead_eq_read {H : Hilbert} (ρ : State H) (P B : Op H) :
    dyadRead ρ P B = ρ.read (P.adjoint * B * P) := by
  unfold dyadRead Density.read
  apply tsum_congr
  intro i
  rw [ev, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

private theorem split_left_mul {H R L : Hilbert} (X : Split H R L) (A B : Op H) :
    X.left.pull (A * B) = X.left.pull A * X.left.pull B := by
  apply ContinuousLinearMap.ext_on X.full
  rintro _ ⟨v, z, rfl⟩
  simp only [mul_apply_eq_comp, X.first]

private theorem dyadRead_left {H R L : Hilbert} (X : Split H R L) {ρ : State H} {ω : State L}
    (h : Reduced X.left.pull ω ρ) (P B : Op H) :
    dyadRead ω (X.left.pull P) (X.left.pull B) = dyadRead ρ P B := by
  rw [dyadRead_eq_read, dyadRead_eq_read, ← pullAdjoint X.left.toOperation,
    ← split_left_mul, ← split_left_mul, ← h]

private theorem dyadRead_identity {H : Hilbert} (ρ : State H) (P : Op H) :
    dyadRead ρ P 1 = (dyadMass ρ P : ℂ) := by
  rw [dyadRead, dyadMass, Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  simp only [ev, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

private theorem dyadMass_left {H R L : Hilbert} (X : Split H R L) {ρ : State H} {ω : State L}
    (h : Reduced X.left.pull ω ρ) (P : Op H) :
    dyadMass ω (X.left.pull P) = dyadMass ρ P := by
  apply Complex.ofReal_injective
  rw [← dyadRead_identity, ← dyadRead_identity, ← X.left.total]
  exact dyadRead_left X h P 1

private theorem scaled_flag_entropy {ι : Type} (J : Finset ι) (t : ι → ℝ)
    (ht : ∀ j ∈ J, 0 ≤ t j) (hT : 0 < ∑ j ∈ J, t j) :
    (∑ j ∈ J, t j) * (∑ j ∈ J, entropyWeight (t j / ∑ k ∈ J, t k)) =
      oneDateFlagEntropy J t := by
  let T := ∑ j ∈ J, t j
  change T * (∑ j ∈ J, entropyWeight (t j / T)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  change T * entropyWeight (t j / T) = t j * Real.log (T / t j)
  rcases (ht j hj).eq_or_lt with hz | hp
  · simp [← hz, entropyWeight]
  · have hcancel : T * (t j / T) = t j := by rw [mul_comm, div_mul_cancel₀ _ hT.ne']
    rw [entropyWeight, ← mul_assoc, mul_neg, hcancel,
      Real.log_div hp.ne' hT.ne', Real.log_div hT.ne' hp.ne']
    ring

private theorem binary_flag_le_one (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    entropyWeight a + entropyWeight (1-a) ≤ 1 := by
  have h₁ := Real.negMulLog_le_one_sub_self ha.1
  have h₂ := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr ha.2)
  change entropyWeight a ≤ 1-a at h₁
  change entropyWeight (1-a) ≤ 1-(1-a) at h₂
  linarith only [h₁, h₂]

private theorem split_entropy_nonneg {A R E : Hilbert} [FiniteDimensional ℂ A.E]
    [FiniteDimensional ℂ R.E] [FiniteDimensional ℂ E.E] (Y : Split A R E) (τ : State E) :
    0 ≤ splitEntropyInformation Y τ := by
  apply sub_nonneg.mpr
  exact entropy_subadditive Y
    (fun B => ((channelState Y.left τ).choose_spec B).symm)
    (fun B => ((channelState Y.right τ).choose_spec B).symm)
    (finiteEntropy _) (finiteEntropy _) (finiteEntropy _)

set_option maxHeartbeats 500000 in
/-- Read the dyad bound in the actual canonical reference test and keep the same native
product action for every component. The field dyad masses are unchanged. -/
theorem finiteReferenceTest_dyadBound {H R L E : Hilbert} [FiniteDimensional ℂ R.E]
    {M : Algebra H} {n : ℕ} (X : Split H R L) (Y : Split (Dits n) R E)
    (D : Channel H (Dits n)) (Λ : Channel L E) (hD : Accessible M D.pull)
    (hprod : ProductAction X Y D.pull (identityOp R) Λ.pull)
    {ρ : State H} {ω : State L} (hρ : Reduced X.left.pull ω ρ)
    {τ : State E} (hτ : Reduced Λ.pull ω τ) {I : ℝ≥0∞} (hI : Comm.quantumInfo Y τ I)
    {ι : Type} (J : Finset ι) (P : ι → Op H) (w : ι → ℝ)
    (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j) (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1) :
    let t (j : ι) := w j * dyadMass ρ (P j)
    let T := ∑ j ∈ J, t j
    1 ≤ T ∧
    ∃ (ωj : ι → State L) (ρj : ι → State H) (τj : ι → State E) (gain : ι → ℝ) (read : ℝ),
      (∀ j B, dyadRead ω (X.left.pull (P j)) B = (dyadMass ρ (P j) : ℂ) * (ωj j).read B) ∧
      (∀ j, Reduced X.left.pull (ωj j) (ρj j)) ∧
      (∀ j B, dyadRead ρ (P j) B = (dyadMass ρ (P j) : ℂ) * (ρj j).read B) ∧
      (∀ j, Reduced Λ.pull (ωj j) (τj j)) ∧
      (∀ j, 0 ≤ gain j ∧ Comm.quantumInfo Y (τj j) (ENNReal.ofReal (gain j)) ∧
        Comm.referenceTest M (ρj j) (ENNReal.ofReal (gain j))) ∧
      I = ENNReal.ofReal read ∧
      read ≤ (∑ j ∈ J, t j * gain j) + 2 * oneDateFlagEntropy J t + T := by
  let b := productBasis Y (stdOrthonormalBasis ℂ (Dits n).E) (stdOrthonormalBasis ℂ R.E)
  let : FiniteDimensional ℂ E.E := b.toBasis.finiteDimensional_of_finite
  have hsum : ∑ j ∈ J, X.left.pull (P j) = 1 := by rw [← map_sum, hP, X.left.total]
  have hm (j : ι) := dyadMass_left X hρ (P j)
  obtain ⟨hT, ωj, τj, hωj, hτj, hbound⟩ :=
    finiteEntropyInformation_afterDyadChannel Y ω J (fun j => X.left.pull (P j)) w Λ
      hsum hw hrecip hτ
  simp_rw [hm] at hT hωj hbound
  let t (j : ι) := w j * dyadMass ρ (P j)
  let T := ∑ j ∈ J, t j
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have ht (j : ι) (hj : j ∈ J) : 0 ≤ t j := mul_nonneg (hw j hj).le (tsum_nonneg fun _ => sq_nonneg _)
  have hbin := binary_flag_le_one T⁻¹ ⟨inv_nonneg.mpr hT₀.le, (inv_le_one₀ hT₀).mpr hT⟩
  have hcharge := mul_le_mul_of_nonneg_left hbin hT₀.le
  rw [mul_one] at hcharge
  have hflag := scaled_flag_entropy J t ht hT₀
  choose ρj hρj using fun j => channelState X.left (ωj j)
  let gain (j : ι) := splitEntropyInformation Y (τj j)
  let read := splitEntropyInformation Y τ
  have hgain (j : ι) : Comm.quantumInfo Y (τj j) (ENNReal.ofReal (gain j)) :=
    (quantumInfo_iff_splitEntropyInformation Y (τj j) _).mpr rfl
  refine ⟨hT, ωj, ρj, τj, gain, read, hωj, (fun j B => (hρj j B).symm), ?_, hτj, ?_,
    (quantumInfo_iff_splitEntropyInformation Y τ I).mp hI, ?_⟩
  · intro j B
    rw [← dyadRead_left X hρ, hωj, hρj]
  · intro j
    exact ⟨split_entropy_nonneg Y (τj j), hgain j, R, L, X, ωj j, (fun B => (hρj j B).symm),
      n, E, Y, D, Λ, τj j, hD, hprod, hτj j, hgain j⟩
  · change read ≤ (∑ j ∈ J, t j * gain j) +
      2 * T * (∑ j ∈ J, entropyWeight (t j / T)) +
      T * (entropyWeight T⁻¹ + entropyWeight (1-T⁻¹)) at hbound
    rw [mul_assoc 2 T, hflag] at hbound
    exact hbound.trans (add_le_add (le_refl _) hcharge)


private theorem oneDateFlagEntropy_double {ι : Type} (J : Finset ι) (t : ι → ℝ) :
    oneDateFlagEntropy J (fun j => 2 * t j) = 2 * oneDateFlagEntropy J t := by
  unfold oneDateFlagEntropy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]

set_option maxHeartbeats 800000 in
/-- The finite price envelope bounds an actual canonical information value on the original
finite reference. The component information premise is tested on its actual normalized dyad
of positive mass and the same original extraction. The two component-label charges are paid
in the constant. -/
theorem oneDateFiniteReferenceInformationBound (ratio K M₀ W₀ : ℝ)
    (hratio : 1 ≤ ratio) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) (hW₀ : 0 ≤ W₀) :
    ∃ C ≥ 0, ∀ {H R L E : Hilbert} [FiniteDimensional ℂ R.E]
      {M : Algebra H} {n : ℕ} (X : Split H R L) (Y : Split (Dits n) R E)
      (D : Channel H (Dits n)) (Λ : Channel L E),
      Accessible M D.pull →
      ProductAction X Y D.pull (identityOp R) Λ.pull →
      ∀ {ρ : State H} {ω : State L}, Reduced X.left.pull ω ρ →
      ∀ {τ : State E}, Reduced Λ.pull ω τ →
      ∀ {I : ℝ≥0∞}, Comm.quantumInfo Y τ I →
      ∀ {ι : Type} (J : Finset ι) (P : ι → Op H) (good : ι → Bool) (s W : ι → ℝ) {B m : ℝ},
      1 ≤ B → 1 ≤ m → B ≤ ratio * m →
      (∑ j ∈ J, P j) = 1 →
      (∀ j ∈ J, 0 < W₀ * W j) → (∑ j ∈ J, (W₀ * W j)⁻¹) ≤ 1 →
      (∀ j ∈ J, 1 ≤ s j) → (∀ j ∈ J, 0 ≤ W j) →
      (∀ j ∈ J, W j ≤ 1 + (Real.log (s j))^2) →
      (∀ j ∈ J, good j = true → W j ≤ 1 + (Real.log (s j / oneDateCrossover B))^2) →
      (∑ j ∈ J, 1 / (4 * (s j)^2)) ≤ 1 →
      (∑ j ∈ J, dyadMass ρ (P j) * oneDateComponentCost (good j) (s j)) ≤ M₀ * m →
      (∀ j ∈ J, 0 < dyadMass ρ (P j) →
        ∀ (ω' : State L) (ρ' : State H) (τ' : State E) (I' : ℝ≥0∞),
        (∀ T, dyadRead ω (X.left.pull (P j)) T = (dyadMass ρ (P j) : ℂ) * ω'.read T) →
        Reduced X.left.pull ω' ρ' →
        (∀ T, dyadRead ρ (P j) T = (dyadMass ρ (P j) : ℂ) * ρ'.read T) →
        Reduced Λ.pull ω' τ' →
        Comm.quantumInfo Y τ' I' →
        Comm.referenceTest M ρ' I' →
        I' ≤ ENNReal.ofReal (K * oneDateComponentProfile B m (good j) (s j))) →
      I ≤ ENNReal.ofReal (C * m ^ (65/32 : ℝ)) := by
  obtain ⟨C, hC, hprice⟩ := oneDateFiniteInformationBound ratio (K/2) M₀ (2*W₀) hratio
    (div_nonneg hK (by norm_num)) hM₀ (mul_nonneg (by norm_num) hW₀)
  refine ⟨C, hC, ?_⟩
  intro H R L E _ M n X Y D Λ hD hprod ρ ω hρ τ hτ I hI ι J P good s W B m
    hB hm hBm hP hw hrecip hs hW hW₁ hWc hdyads hcost hcomp
  obtain ⟨hT, ωj, ρj, τj, gain, read, hωj, hρj, hfield, hτj, hgain, hread, hbound⟩ :=
    finiteReferenceTest_dyadBound X Y D Λ hD hprod hρ hτ hI J P (fun j => W₀ * W j)
      hP hw hrecip
  let p (j : ι) := dyadMass ρ (P j)
  let t (j : ι) := (W₀ * W j) * p j
  let componentGain (j : ι) := if 0 < p j then gain j / 2 else 0
  have hp (j : ι) (_ : j ∈ J) : 0 ≤ p j := tsum_nonneg fun _ => sq_nonneg _
  have hg (j : ι) (hj : j ∈ J) :
      componentGain j ≤ (K/2) * oneDateComponentProfile B m (good j) (s j) := by
    have hprof := (Real.rpow_nonneg (zero_le_one.trans (hs j hj)) (1/4 : ℝ)).trans
      (oneDateComponentProfile_overhead hB hm (hs j hj) (good j))
    by_cases hp' : 0 < p j
    · have hupper := hcomp j hj hp' (ωj j) (ρj j) (τj j) (ENNReal.ofReal (gain j))
        (hωj j) (hρj j) (hfield j) (hτj j) (hgain j).2.1 (hgain j).2.2
      have hg' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hprof)).mp hupper
      rw [show componentGain j = gain j / 2 by simp [componentGain, hp']]
      calc
        _ ≤ (K * oneDateComponentProfile B m (good j) (s j)) / 2 :=
          div_le_div_of_nonneg_right hg' (by norm_num)
        _ = _ := by ring
    · rw [show componentGain j = 0 by simp [componentGain, hp']]
      exact mul_nonneg (div_nonneg hK (by norm_num)) hprof
  have hs' : read ≤ (∑ j ∈ J, ((2*W₀) * (p j * W j)) * componentGain j) +
      oneDateFlagEntropy J (fun j => (2*W₀) * (p j * W j)) +
      (∑ j ∈ J, (2*W₀) * (p j * W j)) := by
    have ht : (fun j => (2*W₀) * (p j * W j)) = fun j => 2 * t j := funext fun j => by
      dsimp [t]
      ring
    change read ≤ (∑ j ∈ J, t j * gain j) + 2 * oneDateFlagEntropy J t + (∑ j ∈ J, t j) at hbound
    change 1 ≤ ∑ j ∈ J, t j at hT
    rw [show (∑ j ∈ J, ((2*W₀) * (p j * W j)) * componentGain j) =
        ∑ j ∈ J, t j * gain j from Finset.sum_congr rfl fun j hj => by
          by_cases h : 0 < p j
          · simp only [componentGain, ite_eq_left h, t]
            ring
          · have hz : p j = 0 := le_antisymm (le_of_not_gt h) (hp j hj)
            simp [t, hz],
      ht, oneDateFlagEntropy_double, ← Finset.mul_sum]
    linarith only [hbound, hT]
  rw [hread]
  exact ENNReal.ofReal_le_ofReal
    (hprice J good s p W componentGain hB hm hBm hs hp hW hW₁ hWc hdyads hcost hg hs')

end QG.Scalar.Laboratory
