import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps

/-! Choose the physical launch caps before taking a fitted path. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson
open ScalarModel.BH (units e₀ active r activation Schedule)
open QG.Canonical.BH
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry
open NativeFractionFit (launchCentres)
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open private activation_relative_le_dyad cap_subpower_shifted
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The two reference continuations fix a common lower bound for the energy
of every fitted path and its reference centres. -/
private theorem lineUniversal_energy_floor {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) :
    ∃ b > (0 : ℝ), ∀ P : FittedPath s a, ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
      Amplitude y ∧ Amplitude (toAmp units y) ∧ b ≤ e₀ y := by
  have hReference (i : Bool) :=
    continuation_clock_energy_floor (a.ref i).evolution ((a.ref i).evolution.launch 8)
  choose bRef hbRef hFloor using hReference
  let q := min (bRef false) (bRef true)
  have hq : 0 < q := lt_min (hbRef false) (hbRef true)
  have hSqrt := Real.sqrt_pos.mpr hq
  have hqle (i : Bool) : q ≤ bRef i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨q / 4, by positivity, ?_⟩
  intro P
  filter_upwards [P.follows false, P.follows true, P.accuracy false 0 1, P.accuracy true 0 1,
    eventually_ge_atTop (2 / Real.sqrt q)] with R hf ht hAf hAt hR
  rintro y ⟨i,t,ht',hy⟩
  have hInv : R⁻¹ ≤ Real.sqrt q / 2 := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hR
  let A := (a.ref i).evolution
  let z := referencePath a i t
  have hz : SmoothEnergy z := (A.lift _).2.1
  have hz₀ : Amplitude z := smooth_amplitude hz
  have hRef : q ≤ e₀ z := (hqle i).trans
    (hFloor i (A.launch 8 + t) (le_add_of_nonneg_right ht'.1))
  rcases hy with rfl | rfl
  · have hFit : motion s P.symbols R (P.z i R) t := by cases i <;> first | exact hf t ht' | exact ht t ht'
    have hy₀ := smooth_amplitude hFit.1
    have hErr : normAmp (P.z i R t - z) ≤ R⁻¹ := by
      rw [← Dirichlet.xNorm_zero_eq_normAmp]
      cases i
      · simpa only [z,referencePath,pow_one] using hAf t ht'
      · simpa only [z,referencePath,pow_one] using hAt t ht'
    have hDiff : normAmp z - normAmp (P.z i R t) ≤ R⁻¹ := by
      apply le_trans _ hErr
      rw [← ampLp_norm hz₀, ← ampLp_norm hy₀, ← ampLp_norm (amplitude_sub hy₀ hz₀), ampLp_sub hy₀ hz₀]
      calc
        _ ≤ |‖ampLp (P.z i R t)‖ - ‖ampLp z‖| := by
          rw [show ‖ampLp z‖ - ‖ampLp (P.z i R t)‖ =
            -(‖ampLp (P.z i R t)‖ - ‖ampLp z‖) by ring]
          exact neg_le_abs _
        _ ≤ _ := abs_norm_sub_norm_le _ _
    have hRefLow : Real.sqrt q ≤ normAmp z := by
      exact (Real.sqrt_le_sqrt hRef).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
    have hyLow : Real.sqrt q / 2 ≤ normAmp (P.z i R t) := by linarith only [hInv,hDiff,hRefLow]
    refine ⟨hy₀,hFit.2.1,?_⟩
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt q / 2) hyLow 2
    rw [div_pow, Real.sq_sqrt hq.le] at h
    simpa only [e₀, show (2 : ℝ)^2 = 4 by norm_num] using h
  · exact ⟨hz₀,(A.lift _).2.2.1,(by linarith only [hq] : q / 4 ≤ q).trans hRef⟩

/-- The paid order-ten reference cost gives launch caps shared by all fitted paths
with the ordinary amplitude bound. The eventual radius may depend on the path. -/
theorem lineUniversal_caps {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j))) :
    ∃ (b : ℝ) (M K : ℕ → ℝ), 0 < b ∧ (∀ j, 0 ≤ M j) ∧ (∀ j, 0 ≤ K j) ∧
      subpower atTop r (fun j => M j + 1) 0 ∧ subpower atTop r (fun j => K j + 1) 0 ∧
      ∀ (P : FittedPath s a),
        (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
          normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1) →
        ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
          Amplitude y ∧ Amplitude (toAmp units y) ∧ b ≤ e₀ y ∧
            ∀ j ≥ s.floor, (active R j ∨ s.χ j (R * e₀ y) ≠ 0) →
              R / r j * e₀ y ≤ M j ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j := by
  obtain ⟨b, hb, hFloor⟩ := lineUniversal_energy_floor a s
  let L := max 4 (2 / b)
  have hL₁ : 4 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 4).trans_le hL₁
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k,hk⟩ := (hr.eventually_ge_atTop (4 * L)).exists
  obtain ⟨D,hD,hAmpDecay⟩ := continuation_clock_amplitude_le_of_decay
    (P := a.P false) (δ := a.width) (J := J) (g := (a.ref false).g)
  obtain ⟨D',hD',hAmpDecay'⟩ := continuation_clock_amplitude_le_of_decay
    (P := a.P true) (δ := a.width) (J := J) (g := (a.ref true).g)
  let H := max 1 (max D D')
  let Cost j := r (j+k) ^ ScheduleInputs.exponent (s.m (j+k))
  let M (j : ℕ) := L * (Cost j + 1)^2
  let K (j : ℕ) := (L*H)^2 * (Cost j + 1)^2
  have hH : 1 ≤ H := le_max_left _ _
  have hCostPos (j : ℕ) : 0 ≤ Cost j := Real.rpow_nonneg (by unfold r; positivity) _
  refine ⟨b, M, K, hb, fun j => mul_nonneg hL₀.le (sq_nonneg (Cost j + 1)),
    fun j => mul_nonneg (sq_nonneg (L * H)) (sq_nonneg (Cost j + 1)),
    cap_subpower_shifted s k hL₀.le, cap_subpower_shifted s k (sq_nonneg (L * H)), ?_⟩
  have hPrice := PhysicalNumberWindow.relevant_stage_eventually hL₀
    ((tendsto_add_atTop_nat k).eventually hCost)
  intro P hAmp
  filter_upwards [hFloor P,hPrice,hAmp false,hAmp true,P.accuracy false 0 0,P.accuracy true 0 0,
    eventually_gt_atTop (0 : ℝ)] with R hF hP hAf hAt hEf hEt hR
  intro y hy
  obtain ⟨hyE,hyA,hLower⟩ := hF y hy
  refine ⟨hyE,hyA,hLower,?_⟩
  rintro j _ hj
  have hCompare := PhysicalNumberWindow.relevant_dyad_le hR hb hLower hL₁ (le_max_right _ _) hj
  have hrj : 0 < r j := by unfold r; positivity
  have hRatio : R / r j ≤ L := (div_le_iff₀ hrj).2
    (mul_comm (r j) L ▸ (div_le_iff₀ hL₀).1 hCompare)
  have h4 : 4 * R ≤ r (j+k) := by
    rw [show r (j+k) = r j * r k by unfold r; rw [pow_add]]
    have h := (div_le_iff₀ hL₀).1 hCompare
    nlinarith only [mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (4:ℝ)),
      mul_le_mul_of_nonneg_left hk hrj.le]
  obtain ⟨i,t,ht,hy⟩ := hy
  have ht' : t ∈ Icc 0 (200 * s.h (j+k+4)) :=
    ⟨ht.1, ht.2.trans (activation_relative_le_dyad hR s (show 4*R ≤ r (j+(k+4)) from
      h4.trans (pow_right_mono₀ (by norm_num) (show j+k ≤ j+(k+4) by omega))))⟩
  have hPrice := hP j hCompare i t ht'
  let z := referencePath a i t
  let A := (a.ref i).evolution
  have hz : Amplitude z := smooth_amplitude (A.lift _).2.1
  have hEnergy : normAmp z ≤ Cost j := by
    rw [← Dirichlet.xNorm_zero_eq_normAmp]
    exact (lower_X (show 0 ≤ 10 by decide) ((A.lift _).2.1 10)).2.trans hPrice.2
  have hOrd : normAmp (toAmp units z) ≤ H * Cost j := by
    cases i
    · exact (hAmpDecay _ _ (hCostPos j) hPrice.1 (by rwa [Dirichlet.xNorm_zero_eq_normAmp])).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hCostPos j))
    · exact (hAmpDecay' _ _ (hCostPos j) hPrice.1 (by rwa [Dirichlet.xNorm_zero_eq_normAmp])).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hCostPos j))
  have hBounds : normAmp y ≤ Cost j + 1 ∧ normAmp (toAmp units y) ≤ H * (Cost j + 1) := by
    rcases hy with rfl | rfl
    · have he : normAmp (P.z i R t - z) ≤ 1 := by
        rw [← Dirichlet.xNorm_zero_eq_normAmp]
        cases i
        · simpa only [z,referencePath,pow_zero,inv_one] using hEf t ht
        · simpa only [z,referencePath,pow_zero,inv_one] using hEt t ht
      have ha : normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units z) + 1 := by
        cases i
        · exact hAf t ht
        · exact hAt t ht
      constructor
      · rw [← ampLp_norm (amplitude_sub hyE hz), ampLp_sub hyE hz] at he
        rw [← ampLp_norm hz] at hEnergy
        rw [← ampLp_norm hyE]
        linarith only [he,hEnergy,
          norm_sub_norm_le (ampLp (P.z i R t)) (ampLp z)]
      · rw [mul_add, mul_one]
        exact ha.trans (add_le_add hOrd hH)
    · exact ⟨hEnergy.trans (by linarith), hOrd.trans (by
        rw [mul_add,mul_one]; exact le_add_of_nonneg_right (zero_le_one.trans hH))⟩
  constructor
  · exact mul_le_mul hRatio (pow_le_pow_left₀ (by unfold normAmp; positivity) hBounds.1 2)
      (sq_nonneg _) hL₀.le
  · unfold K
    rw [mul_pow, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (div_nonneg hR.le hrj.le) hRatio 2)
      ((pow_le_pow_left₀ (by unfold normAmp; positivity) hBounds.2 2).trans_eq (mul_pow _ _ _))
      (sq_nonneg _) (sq_nonneg _)

end QG.Scalar.Integration.RegisteredClockBlocks
