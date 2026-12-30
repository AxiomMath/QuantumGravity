import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAperture
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRatioPrice

/-! Quantitative centre jets on the installed coefficient charts. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeStageDifferentiation

set_option maxHeartbeats 800000

/-- The centre uses the first moment of the exact aperture weight.
At fixed translation the derivative of the moment costs the spatial
radius once, independently of the derivative order. -/
theorem regularHeatScheduledTube_centre_coeff_price {s : Schedule} {j : ℕ} (S : Stage s j)
    {I : Set (Coeff S)} (hI : IsOpen I) (k : ℕ) {H δ B : ℝ}
    (hH : 0 ≤ H) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hSupport : ∀ p ∈ I, Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆
      closedBall (0 : Space3) H)
    (hFloor : ∀ p ∈ I, δ ≤ aperture S p)
    (hWeight : ∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ I, ∀ y ∈ closedBall (0 : Space3) H,
      ‖iteratedFDeriv ℝ n (fun q => weightIntegrand S (q, y)) p‖ ≤ B ^ n) :
    let V := volume.real (closedBall (0 : Space3) H)
    let Ba := max 1 V * B
    let M n := (H * V) * B ^ n
    ContDiffOn ℝ k (fun p => centre S.probe S.cutoff (amplitude S p)) I ∧
      ∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n (fun q => centre S.probe S.cutoff (amplitude S q)) p‖ ≤
        regularHeatScheduledQuotientPrice δ Ba M n := by
  intro V Ba M
  let K := closedBall (0 : Space3) H
  have hK : IsCompact K := isCompact_closedBall _ _
  have hWeight' (n : ℕ) (hn : n ≤ k) (p : Coeff S) (hp : p ∈ I) (y : Space3) (hy : y ∈ K) :
      ‖iteratedFDeriv ℝ n (fun q => weightIntegrand S (q, y)) p‖ ≤ B ^ n := by
    by_cases hn₀ : n = 0
    · subst n
      simp only [norm_iteratedFDeriv_zero, pow_zero]
      let A := probePower S.probe (DS.translate y (amplitude S p))
      change ‖S.cutoff A‖ ≤ 1
      have hlo := S.cutoffStep.2.2.1 (min_le_left A S.edge)
      have hhi := S.cutoffStep.2.2.1 (le_max_left A (2 * S.edge))
      rw [S.cutoffStep.2.2.2.1 _ (min_le_right _ _)] at hlo
      rw [S.cutoffStep.2.2.2.2 _ (le_max_right _ _)] at hhi
      simpa only [Real.norm_of_nonneg hlo] using hhi
    · exact hWeight n (by omega) hn p hp y hy
  have hA (n : ℕ) (hn₀ : 1 ≤ n) (hn : n ≤ k) (p : Coeff S) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ Ba ^ n := by
    have hEq : aperture S =ᶠ[𝓝 p] compactIntegral K (weightIntegrand S) := by
      filter_upwards [hI.mem_nhds hp] with q hq
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => not_not.mp fun h => hy (hSupport q hq h))
    rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (regularHeatScheduled_compactIntegral_coeff_deriv_le hK (weight_contDiff S n) p
      (hWeight' n hn p hp)).trans ?_
    have hV : V ≤ max 1 V ^ n := (le_max_right (1 : ℝ) V).trans
      (le_self_pow₀ (le_max_left _ _) (by omega))
    simpa only [Ba, mul_pow, mul_comm] using mul_le_mul_of_nonneg_right hV (pow_nonneg hB n)
  have hMom (n : ℕ) (hn : n ≤ k) (p : Coeff S) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ n (firstMoment S) p‖ ≤ M n := by
    have hEq : firstMoment S =ᶠ[𝓝 p] compactIntegral K (momentIntegrand S) := by
      filter_upwards [hI.mem_nhds hp] with q hq
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hW : weightIntegrand S (q, y) = 0 := not_not.mp fun h => hy (hSupport q hq h)
      simp only [momentIntegrand, hW, zero_smul]
    rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
    have hS (y : Space3) (hy : y ∈ K) :
        ‖iteratedFDeriv ℝ n (fun q => momentIntegrand S (q, y)) p‖ ≤ H * B ^ n := by
      let T := (ContinuousLinearMap.id ℝ ℝ).smulRight y
      have hT : ‖T‖ ≤ H := by
        rw [show T = (ContinuousLinearMap.id ℝ ℝ).smulRight y from rfl, ContinuousLinearMap.norm_smulRight_apply]
        exact (mul_le_of_le_one_left (norm_nonneg y) ContinuousLinearMap.norm_id_le).trans
          (mem_closedBall_zero_iff.mp hy)
      have hSl : ContDiff ℝ n (fun q => weightIntegrand S (q, y)) :=
        (weight_contDiff S n).comp (contDiff_id.prodMk contDiff_const)
      change ‖iteratedFDeriv ℝ n (T ∘ fun q => weightIntegrand S (q, y)) p‖ ≤ _
      exact (T.norm_iteratedFDeriv_comp_left hSl.contDiffAt le_rfl).trans
        (mul_le_mul hT (hWeight' n hn p hp y hy) (norm_nonneg _) hH)
    have hBound := regularHeatScheduled_compactIntegral_coeff_deriv_le hK
      ((weight_contDiff S n).smul contDiff_snd) p hS
    exact hBound.trans_eq (by dsimp [M, V, K]; ring)
  obtain ⟨hAC, hMC⟩ := aperture_contDiff S k
  obtain ⟨hInv, hInvBound⟩ := regularHeatScheduled_reciprocal_bound hI hAC.contDiffOn hδ hFloor hA
  have hC : (fun p => centre S.probe S.cutoff (amplitude S p)) =
      fun p => -((aperture S p)⁻¹ • firstMoment S p) := by
    funext p
    exact neg_smul _ _
  rw [hC]
  refine ⟨(hInv.smul hMC.contDiffOn).neg, fun n hn p hp => ?_⟩
  change ‖iteratedFDeriv ℝ n (-(fun q => (aperture S q)⁻¹ • firstMoment S q)) p‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  have hProduct := norm_iteratedFDerivWithin_smul_le hInv hMC.contDiffOn hI.uniqueDiffOn hp
    (n := n) (by exact_mod_cast hn)
  simp only [iteratedFDerivWithin_of_isOpen _ hI hp] at hProduct
  refine hProduct.trans ?_
  conv_rhs => rw [regularHeatScheduledQuotientPrice, ← Finset.sum_range_reflect]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hin, Nat.choose_symm hin]
  calc
    _ ≤ (n.choose i : ℝ) * regularHeatScheduledReciprocalPrice δ Ba i * M (n - i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hInvBound i (hin.trans hn) p hp) (Nat.cast_nonneg _))
        (hMom (n - i) ((Nat.sub_le _ _).trans hn) p hp) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hInvBound i (hin.trans hn) p hp)))
    _ = _ := mul_right_comm _ _ _

/-- A cutoff derivative price paid at the stage controls the signed
centre on every chart admitted by that stage. -/
theorem regularHeatScheduledTube_centre_cutoff_price
    {s : Schedule} {j : ℕ} (S : Stage s j) {k : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hCut : ∀ n, 1 ≤ n → n ≤ k → ∀ u : Fin S.count → ℂ,
      ‖iteratedFDeriv ℝ n (fun v : Fin S.count → ℂ =>
        S.cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C)
    {I : Set (Coeff S)} (hI : IsOpen I) {H δ : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (hSupport : ∀ p ∈ I, Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆
      closedBall (0 : Space3) H)
    (hFloor : ∀ p ∈ I, δ ≤ aperture S p) :
    let B := C * ((∑ i, normAmp (S.probe i)) * (S.modes.d : ℝ))
    let V := volume.real (closedBall (0 : Space3) H)
    let M n := H * V * B ^ n
    let centreOn := fun p => centre S.probe S.cutoff (amplitude S p)
    ContDiffOn ℝ k centreOn I ∧
      ∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n centreOn p‖ ≤
        regularHeatScheduledQuotientPrice δ (max 1 V * B) M n := by
  intro B V M centreOn
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let A := (∑ i, normAmp (S.probe i)) * (S.modes.d : ℝ)
  have hA : 0 ≤ A := mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  apply regularHeatScheduledTube_centre_coeff_price S hI k hH hδ
    (mul_nonneg hC₀ hA) hSupport hFloor
  intro n hn hk p hp y hy
  exact (regularHeatScheduled_aperture_weight_coeff_deriv_le S n p y hC₀ (hCut n hn hk)).trans
    ((mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by omega)) (pow_nonneg hA n)).trans_eq
      (mul_pow C A n).symm)

/-- With a common probe count and cutoff, the signed centre on every admitted
chart has a quantitative jet price at any fixed order. The cutoff constant
is chosen before the stage, the chart and the translated support ball. -/
theorem regularHeatScheduledTube_centre_same_cutoff
    {s : Schedule} (S : ∀ j, Stage s j) {count : ℕ}
    {cut : ℝ → ℝ} {e : ℝ} (he : 0 < e) (hCut : step cut e (2 * e))
    (hCount : ∀ j, (S j).count = count) (hSame : ∀ j, (S j).cutoff = cut) (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ j {I : Set (Coeff (S j))}, IsOpen I →
      ∀ {H δ : ℝ}, 0 ≤ H → 0 < δ →
      (∀ p ∈ I, Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
        closedBall (0 : Space3) H) →
      (∀ p ∈ I, δ ≤ aperture (S j) p) →
      let B := C * ((∑ i, normAmp ((S j).probe i)) * ((S j).modes.d : ℝ))
      let V := volume.real (closedBall (0 : Space3) H)
      let M n := H * V * B ^ n
      let centreOn := fun p => centre (S j).probe (S j).cutoff (amplitude (S j) p)
      ContDiffOn ℝ k centreOn I ∧
        ∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n centreOn p‖ ≤
          regularHeatScheduledQuotientPrice δ (max 1 V * B) M n := by
  classical
  choose K hK hPrice using fun m : Fin k =>
    regularHeatScheduled_aperture_cutoff_profile (n := count) he hCut
      (m.val + 1) (Nat.le_add_left 1 m.val)
  let C := 1 + ∑ m, K m
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hK m)
  refine ⟨C,hC,?_⟩
  intro j I hI H δ hH hδ hSupport hFloor B V M centreOn
  apply regularHeatScheduledTube_centre_cutoff_price (S j) hC _ hI hH hδ hSupport hFloor
  intro n hn hk u
  let m : Fin k := ⟨n - 1, by omega⟩
  have hm : m.val + 1 = n := by dsimp [m]; omega
  have hBound := hPrice m
  rw [hm, ← hCount j, ← hSame j] at hBound
  exact (hBound u).trans ((Finset.single_le_sum (fun l _ => hK l) (Finset.mem_univ m)).trans
    (le_add_of_nonneg_left zero_le_one))

end QG.Scalar.Fields
