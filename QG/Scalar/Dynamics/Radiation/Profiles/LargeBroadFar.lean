import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! The far Newton mask on the broad energy window. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

/-- On far dyads the two charges lie on the low occupation plateau, so
the carrier exclusion is the sole factor in the Newton mask. -/
theorem broad_far_profile (c : Constants) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j : ℝ}, l^(102/100 : ℝ) ≤ s →
      3 ≤ j → j ≤ 1 + Real.log (1+s) →
      ∀ (W : Windows) (Ec B : ℝ) {n : ℕ} (k : Shell n),
        (freeTotal c.hbar k).1 ≤ 2*l^(201/200 : ℝ) →
        (newtonColourGlobal c W Ec δ a B s j).value n k =
          (newtonColourExclusion c W Ec B).value n k := by
  have hm := mass_pos c
  let C := 2/c.mass
  let M := (1+a)*C
  let κ := (δ^2/4)/M
  have hC : 0 < C := div_pos (by norm_num) hm
  have hM : 0 < M := by dsimp only [M]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hCM : C ≤ M := le_mul_of_one_le_left hC.le (by linarith)
  have haCM : a*C ≤ M := mul_le_mul_of_nonneg_right (by linarith) hC.le
  have hκM : κ*M = δ^2/4 := div_mul_cancel₀ _ hM.ne'
  obtain ⟨s₀,hLog⟩ := eventually_atTop.mp
    (broad_radius_log_power 33 (by norm_num : (0 : ℝ) < 1/100) hκ)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 102/100)).eventually_ge_atTop (max s₀ C)]
    with l hl hLarge
  intro s j hs hj hjMax W Ec B n k hEnergy
  have hlpos := zero_lt_one.trans_le hl
  have hsOne : 1 ≤ s := (Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 102/100)).trans hs
  have hspos := zero_lt_one.trans_le hsOne
  have hjOne : 1 ≤ j := (by norm_num : (1 : ℝ) ≤ 3).trans hj
  have hjpos := zero_lt_one.trans_le hjOne
  have hLargeS : max s₀ C ≤ s := hLarge.trans hs
  let E := Canonical.RadialDelay.energy c k
  have hE₀ : 0 ≤ E := Canonical.CellRegion.energy_nonneg c k
  have hE : E ≤ C*s^(99/100 : ℝ) := calc
    _ ≤ C*l^(201/200 : ℝ) := by
      change (freeTotal c.hbar k).1/c.mass ≤ _
      calc
        _ ≤ (2*l^(201/200 : ℝ))/c.mass := div_le_div_of_nonneg_right hEnergy hm.le
        _ = _ := by dsimp only [C]; ring
    _ ≤ C*s^(99/100 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      calc
        _ ≤ l^((102/100)*(99/100) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
        _ = (l^(102/100 : ℝ))^(99/100 : ℝ) := Real.rpow_mul hlpos.le _ _
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hlpos.le _) hs (by norm_num)
  have hGuard : E ≤ s^2 := calc
    _ ≤ C*s^(99/100 : ℝ) := hE
    _ ≤ s*s := mul_le_mul ((le_max_right _ _).trans hLargeS)
      (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hsOne (by norm_num : (99/100 : ℝ) ≤ 1)))
      (Real.rpow_nonneg hspos.le _) hspos.le
    _ = _ := (pow_two _).symm
  have hStage (p : ℝ) (hp : p ≤ 33) : j^p ≤ κ*s^(1/100 : ℝ) := calc
    _ ≤ j^33 := by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hjOne hp
    _ ≤ (2+Real.log (1+s))^33 :=
      pow_le_pow_left₀ hjpos.le (by linarith only [hjMax]) _
    _ ≤ _ := hLog s ((le_max_left _ _).trans hLargeS)
  have hCost (p : ℝ) (hp : p ≤ 33) : (j^p/s)*E ≤ κ*C := calc
    _ ≤ (κ*s^(1/100 : ℝ)/s)*(C*s^(99/100 : ℝ)) :=
      mul_le_mul (div_le_div_of_nonneg_right (hStage p hp) hspos.le) hE hE₀ (by positivity)
    _ = κ*C*((s^(1/100 : ℝ)*s^(99/100 : ℝ))/s) := by ring
    _ = _ := by
      have hPower : s^(1/100 : ℝ)*s^(99/100 : ℝ) = s := by
        rw [← Real.rpow_add hspos]
        norm_num
      rw [hPower, div_self hspos.ne', mul_one]
  let q := (newtonColourCharge c B (1/s)).value n k
  let y := (newtonColourCharge c B (j^32/s)).value n k
  have hq := newtonColourCharge_bound c B (show 0 ≤ 1/s by positivity) n k
  have hy := newtonColourCharge_bound c B (show 0 ≤ j^32/s by positivity) n k
  have hCut : newtonColourCut δ a j q y = 1 := by
    apply newtonColourCut_one δ a j q y hδ ha (by linarith) hq.1
    · rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hjpos.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hjpos _)).2
      calc
        _ ≤ a*((1/s)*E)*j^(1/2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 ha.le) (by positivity)
        _ = a*((j^(1/2 : ℝ)/s)*E) := by ring
        _ ≤ a*(κ*C) := mul_le_mul_of_nonneg_left (hCost _ (by norm_num)) ha.le
        _ = κ*(a*C) := by ring
        _ ≤ κ*M := mul_le_mul_of_nonneg_left haCM hκ.le
        _ = δ^2/4 := hκM
        _ ≤ δ^2 := by nlinarith
    · calc
        _ ≤ j^(1/64 : ℝ)*((j^32/s)*E) := mul_le_mul_of_nonneg_left hy.2 (by positivity)
        _ = (j^(32+1/64 : ℝ)/s)*E := by
          rw [Real.rpow_add hjpos, Real.rpow_ofNat]
          ring
        _ ≤ κ*C := hCost _ (by norm_num)
        _ ≤ κ*M := mul_le_mul_of_nonneg_left hCM hκ.le
        _ = δ^2/4 := hκM
  change (if E ≤ s^2 then
    (newtonColourExclusion c W Ec B).value n k * newtonColourCut δ a j q y else 0) = _
  rw [ite_eq_left hGuard, hCut, mul_one]

/-- The actual far dyad mask on a broad energy-capped column is the
original carrier exclusion. -/
theorem broad_far_profile_wave
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ {j i : ℕ} {v : completedHilbert.E},
      boundedEnergy (base c) (2*l^(201/200 : ℝ)) v →
      l^(102/100 : ℝ) ≤ r (Z.window.d+i) →
      ∀ n, ∀ᵐ k ∂volume,
        completedSectors.wave n (Y.mask j i v) k =
          ((newtonColourExclusion c W₀ Ec (r j)).value n k : ℂ) • completedSectors.wave n v k := by
  filter_upwards [broad_far_profile c hδ ha] with l hFar
  intro j i v he hs n
  have hEnergy := (boundedEnergy_iff (x := base c) (2*l^(201/200 : ℝ)) v).mp he n
  filter_upwards [Y.profiles j i n v, hEnergy] with k hMask hTotal
  rw [hMask]
  by_cases hk : (freeTotal c.hbar k).1 ≤ 2*l^(201/200 : ℝ)
  · rw [hFar hs (Z.window.stage i).1 (Z.window.stage i).2 W₀ Ec (r j) k hk]
  · have hz : completedSectors.wave n v k = 0 := hTotal (lt_of_not_ge hk)
    rw [hz, smul_zero, smul_zero]

end QG.Scalar.Dynamics.Radiation
