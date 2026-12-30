import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLaunchFloor
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockAppliedWords
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Transfer the paid activation cost to the physical clock centre caps. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel Boson
open ScalarModel.BH (units e₀ active r activation Schedule)
open QG.Canonical.BH
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration (ScheduleInputs)
open NativeFractionFit (launchCentres)
open private schedule_h_monotone from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent

private theorem activation_relative_le_dyad {R : ℝ} (hR : 0 < R) (s : Schedule)
    {j k : ℕ} (hK : 4 * R ≤ r (j + k)) :
    2 * activation s R / R ≤ 200 * s.h (j + k) := by
  unfold activation
  rw [show 2 * (100 * R * sSup (s.h '' {i | active R i})) / R =
    200 * sSup (s.h '' {i | active R i}) by field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases he : ({i | active R i} : Set ℕ).Nonempty
  · refine csSup_le (he.image _) ?_
    rintro _ ⟨i,hi,rfl⟩
    exact schedule_h_monotone s
      ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hi.2.trans hK))
  · rw [Set.not_nonempty_iff_eq_empty.mp he, image_empty, Real.sSup_empty]
    exact ((s.slow s.h (by simp)).2.2 _).le

/-- The relative activation dates grow by a subpower on the original
closed active list. This holds for every canonical schedule. -/
theorem physicalClock_activation_subpower (s : Schedule) :
    subpower atTop id (activation s) 1 := by
  intro ε hε
  have hHalf : 0 < ε/2 := half_pos hε
  have hStage : ∀ᶠ j in atTop, s.h j ≤ r j ^ (ε/2) := by
    filter_upwards [(s.slow s.h (by simp)).2.1 (ε/2) hHalf] with j hj
    exact (le_abs_self _).trans (by simpa only [zero_add] using hj)
  have hLate := PhysicalNumberWindow.relevant_stage_eventually (L := 4) (by norm_num) hStage
  filter_upwards [hLate, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hHalf).eventually_ge_atTop (100 * (4 : ℝ) ^ (ε/2))] with R hJ hR hLarge
  let T := s.h '' {j | active R j}
  have hUpper : ∀ x ∈ T, x ≤ (4 * R) ^ (ε/2) := by
    rintro _ ⟨j,hj,rfl⟩
    exact (hJ j hj.1).trans (Real.rpow_le_rpow (by unfold r; positivity) hj.2 hHalf.le)
  have hSup : 0 ≤ sSup T ∧ sSup T ≤ (4 * R) ^ (ε/2) := by
    by_cases hNonempty : T.Nonempty
    · obtain ⟨_,⟨j,hj,rfl⟩⟩ := hNonempty
      refine ⟨((s.slow s.h (by simp)).2.2 j).le.trans ?_,
        csSup_le ⟨_,⟨j,hj,rfl⟩⟩ hUpper⟩
      exact le_csSup ⟨_,hUpper⟩ ⟨j,hj,rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hNonempty, Real.sSup_empty]
      exact ⟨le_rfl, Real.rpow_nonneg (by positivity) _⟩
  change |100 * R * sSup T| ≤ R ^ (1 + ε)
  rw [abs_of_nonneg (mul_nonneg (by positivity) hSup.1)]
  calc
    _ ≤ 100 * R * (4 * R) ^ (ε/2) :=
      mul_le_mul_of_nonneg_left hSup.2 (by positivity)
    _ = (100 * (4 : ℝ) ^ (ε/2)) * (R * R ^ (ε/2)) := by
      rw [Real.mul_rpow (by norm_num) hR.le]
      ring
    _ ≤ R ^ (ε/2) * (R * R ^ (ε/2)) :=
      mul_le_mul_of_nonneg_right hLarge (mul_nonneg hR.le (Real.rpow_nonneg hR.le _))
    _ = _ := by
      nth_rw 2 [← Real.rpow_one R]
      rw [← Real.rpow_add hR, ← Real.rpow_add hR]
      congr 1
      ring

private theorem cap_subpower_shifted (s : Schedule) (k : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    subpower atTop r (fun j =>
      E * ((r (j + k) ^ ScheduleInputs.exponent (s.m (j + k))) + 1)^2 + 1) 0 := by
  intro ε hε
  have hε₂ : 0 < ε/8 := by positivity
  have hTwo : ∀ᶠ j in atTop, ScheduleInputs.exponent (s.m (j+k)) ≤ ε/8 := by
    have hAt : Tendsto (fun j => (s.m (j+k) : ℝ)) atTop atTop :=
      (s.slow (fun j => (s.m j : ℝ)) (by simp)).1.comp (tendsto_add_atTop_nat k)
    filter_upwards [hAt.eventually_ge_atTop (Real.sqrt (8/ε))] with j hj
    unfold ScheduleInputs.exponent
    have hN : 0 ≤ (s.m (j+k) : ℝ) + 16 := by positivity
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg (8/ε))
      (hj.trans (by linarith : (s.m (j+k) : ℝ) ≤ (s.m (j+k) : ℝ) + 16)) 2
    rw [Real.sq_sqrt (by positivity)] at hSq
    apply (div_le_iff₀ (by positivity : 0 < ((s.m (j+k) : ℝ) + 16)^2)).2
    have h := (div_le_iff₀ hε).1 hSq
    linarith only [h]
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  let A := r k ^ (ε/8)
  filter_upwards [hTwo, ((tendsto_rpow_atTop (show 0 < 3*ε/4 by positivity)).comp hr).eventually_ge_atTop
      (E * (A + 1)^2 + 1)] with j hj hLarge
  have hr₁ (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hP := Real.one_le_rpow (hr₁ j) hε₂.le
  have hp (j : ℕ) (a : ℝ) : 0 ≤ r j ^ a :=
    Real.rpow_nonneg ((hr₁ j).trans' zero_le_one) a
  have hN := hp (j+k) (ScheduleInputs.exponent (s.m (j+k)))
  have hPower : r (j+k) ^ ScheduleInputs.exponent (s.m (j+k)) + 1 ≤ (A + 1) * r j ^ (ε/8) := by
    have hShift : r (j+k) = r j * r k := by unfold r; rw [pow_add]
    calc
      _ ≤ r (j+k) ^ (ε/8) + 1 := add_le_add_left
        (Real.rpow_le_rpow_of_exponent_le (hr₁ (j+k)) hj) 1
      _ = A * r j ^ (ε/8) + 1 := by
        rw [hShift, Real.mul_rpow (by unfold r; positivity) (by unfold r; positivity), mul_comm (r j ^ (ε/8))]
      _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add_right hP _
  rw [abs_of_nonneg (by positivity), zero_add]
  have hPow : (r j ^ (ε/8))^2 = r j ^ (ε/4) := by
    rw [← Real.rpow_natCast (r j ^ (ε/8)), ← Real.rpow_mul (by unfold r; positivity)]
    congr 1
    push_cast
    ring
  calc
    _ ≤ E * ((A + 1) * r j ^ (ε/8))^2 + 1 :=
      add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hPower 2) hE) 1
    _ ≤ (E * (A + 1)^2 + 1) * r j ^ (ε/4) := by
      rw [mul_pow, hPow, add_mul, one_mul, mul_assoc]
      exact add_le_add_right (Real.one_le_rpow (hr₁ j) (show 0 ≤ ε/4 by positivity)) _
    _ ≤ r j ^ (3*ε/4) * r j ^ (ε/4) :=
      mul_le_mul_of_nonneg_right hLarge (hp j (ε/4))
    _ = _ := by
      rw [← Real.rpow_add (by unfold r; positivity)]
      congr 1
      ring

/-- The actual subpower energy and occupation caps used for clock window
enlargement. The reference cost is the installed order-ten schedule row.
The fitted ordinary norm may exceed the reference norm by up to one. -/
theorem launchCentres_paid_physical_caps {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (hAmp : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1) :
    ∃ (b : ℝ) (M K : ℕ → ℝ), 0 < b ∧ (∀ j, 0 ≤ M j) ∧
      subpower atTop r (fun j => M j + 1) 0 ∧ subpower atTop r (fun j => K j + 1) 0 ∧
      ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
        Amplitude y ∧ Amplitude (toAmp units y) ∧
        b ≤ e₀ y ∧ ∀ j ≥ s.floor, (active R j ∨ s.χ j (R * e₀ y) ≠ 0) →
          R / r j * e₀ y ≤ M j ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j := by
  obtain ⟨b,hb,hFloor⟩ := launchCentres_clock_energy_floor P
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
  refine ⟨b,M,K,hb,fun j => by dsimp only [M]; positivity,
    cap_subpower_shifted s k hL₀.le, cap_subpower_shifted s k (sq_nonneg _), ?_⟩
  have hPrice := PhysicalNumberWindow.relevant_stage_eventually hL₀
    ((tendsto_add_atTop_nat k).eventually hCost)
  filter_upwards [hFloor,hPrice,hAmp false,hAmp true,P.accuracy false 0 0,P.accuracy true 0 0,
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

end QG.Scalar.Geometry
