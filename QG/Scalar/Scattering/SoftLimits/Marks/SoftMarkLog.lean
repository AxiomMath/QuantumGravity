import QG.Scalar.Scattering.SoftLimits.Packets.SoftIncoming
import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
import QG.Scalar.Scattering.Shifts.SoftShiftTravel

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_direction_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction
open private future_of_cone from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private travelLeg restLeg_eq_travelInput travel_same_spatial travel_same_spatial_mass
  travel_opposite_norm from QG.Scalar.Scattering.Shifts.SoftShiftTravel

private theorem softMark_cone_smul_iff {t : ℝ} (ht : 0 < t) (P : Four) :
    t • P ∈ futureCone ↔ P ∈ futureCone := by
  change ‖t • P.2‖ < t * P.1 ↔ ‖P.2‖ < P.1
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_lt_mul_iff_right₀ ht]

private theorem softMark_energy_smul {t : ℝ} (ht : 0 < t) (k : Shell 3) :
    energy (t • k) = t * energy k := by
  rw [energy, total_smul t ht.le]
  rfl

private theorem softMark_radius_smul {t : ℝ} (ht : 0 < t) (k : Shell 3) :
    radius (t • k) = t * radius k := by
  simp only [radius, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le]

private theorem softMark_log_inv_bound (c : Constants) {t : ℝ} (ht : 1 ≤ t)
    (k : Shell 3) (hk : total k ∈ futureCone) :
    |1 / logFactor c (t • k) - 1 / logFactor c k| ≤ t - 1 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have he : 0 < energy k := (norm_nonneg _).trans_lt hk
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hs : 0 < scale c k := div_pos he hc
  have hst : scale c (t • k) = t * scale c k := by
    simp only [scale, softMark_energy_smul ht0, mul_div_assoc]
  have hdiff : |logFactor c (t • k) - logFactor c k| ≤ t - 1 := by
    rw [logFactor, logFactor, hst, Real.log_mul ht0.ne' hs.ne', add_sub_add_left_eq_sub]
    calc
      _ ≤ |Real.log t + Real.log (scale c k) - Real.log (scale c k)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = Real.log t := by rw [add_sub_cancel_right, abs_of_nonneg (Real.log_nonneg ht)]
      _ ≤ _ := Real.log_le_sub_one_of_pos ht0
  let L := logFactor c (t • k)
  let M := logFactor c k
  have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hM : 1 ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hLM : 1 ≤ L * M := one_le_mul_of_one_le_of_one_le hL hM
  have hLp := zero_lt_one.trans_le hL
  have hMp := zero_lt_one.trans_le hM
  change |1 / L - 1 / M| ≤ _
  rw [show 1 / L - 1 / M = (M - L) / (L * M) by field_simp,
    abs_div, abs_of_pos (mul_pos hLp hMp), abs_sub_comm M L]
  exact (div_le_self (abs_nonneg _) hLM).trans hdiff

private theorem softMark_active_smul {t : ℝ} (ht : 0 < t) {k : Shell 3}
    (hk : total k ∈ futureCone) (hq : total k - nullVec (k 2) ∈ futureCone)
    {z : Sample} (hz : activeSample k z) : activeSample (t • k) z := by
  have hr : Canonical.HardShift.ratio (t • k) = Canonical.HardShift.ratio k := by
    simp only [Canonical.HardShift.ratio, softMark_radius_smul ht, softMark_energy_smul ht]
    exact mul_div_mul_left _ _ ht.ne'
  simpa only [activeSample, hr, hardShift_direction_smul ht k hk hq] using hz

private theorem softMark_time_bound (c : Constants) {t : ℝ} (ht : 1 ≤ t) {k : Shell 3}
    (hk : total k ∈ futureCone) (hq : total k - nullVec (k 2) ∈ futureCone)
    (i : Fin 2) {z : Sample} (hz : activeSample k z) :
    |(shifted c (t • k) i z.1).1 - t * (shifted c k i z.1).1| ≤
      t * radius k * (t - 1) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h := softMark_log_inv_bound c ht k hk
  have heq : (shifted c (t • k) i z.1).1 - t * (shifted c k i z.1).1 =
      (t * radius k * z.1) * (1 / logFactor c (t • k) - 1 / logFactor c k) := by
    simp only [Canonical.HardShift.shifted, softMark_energy_smul ht0, softMark_radius_smul ht0,
      hardShift_emissionAngle_smul ht0 k hk hq]
    ring
  have hr : 0 ≤ radius k := norm_nonneg _
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg ht0.le hr)]
  calc
    _ ≤ t * radius k * 1 * (t-1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hz.1.le.trans (by norm_num))
        (mul_nonneg ht0.le hr)) h (abs_nonneg _) (mul_nonneg (mul_nonneg ht0.le hr) zero_le_one)
    _ = _ := by ring

private theorem softMark_travel_smul {t : ℝ} (ht : 0 < t) (P : Four) (hP : P ∈ futureCone)
    (v : Space3) : travelLeg (t • P) v = t • travelLeg P v := by
  unfold travelLeg
  rw [boostTo_scale_total ht P hP, invariantMass_smul t ht.le, ← smul_smul, boostTo_smul]

private theorem softMark_incoming_dist (c : Constants) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (k y : Shell 3) (i : Fin 2) (z : Sample)
    (hk : future (shifted c k i z.1)) (hy : future (shifted c y i z.1))
    (hr : ((a⁻¹ : ℝ) • shifted c y i z.1).2 =
      (t • ((a⁻¹ : ℝ) • shifted c k i z.1)).2) :
    let S := (a⁻¹ : ℝ) • shifted c y i z.1
    let R := t • ((a⁻¹ : ℝ) • shifted c k i z.1)
    dist (a⁻¹ • incoming c y i z.1 z.2) (t • (a⁻¹ • incoming c k i z.1 z.2)) ≤
      (1 + 2 * ((S.1 + R.1) / invariantMass R)) * |S.1 - R.1| := by
  dsimp only
  let S := (a⁻¹ : ℝ) • shifted c y i z.1
  let R := t • ((a⁻¹ : ℝ) • shifted c k i z.1)
  have hA := inv_pos.mpr ha
  have hY := hardShift_cone_of_future hy
  have hK := hardShift_cone_of_future hk
  have hS : S ∈ futureCone := (softMark_cone_smul_iff hA _).mpr hY
  have hK' := (softMark_cone_smul_iff hA _).mpr hK
  have hR : R ∈ futureCone := (softMark_cone_smul_iff ht _).mpr hK'
  have hRatio : 0 ≤ (S.1 + R.1) / invariantMass R := by
    apply div_nonneg (add_nonneg _ _) (invariantMass_pos_of_future R hR).le
    · exact (norm_nonneg _).trans hS.le
    · exact (norm_nonneg _).trans hR.le
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))).mpr
  intro j
  let v := opposite 1 z.2.val j
  change ‖a⁻¹ • incoming c y i z.1 z.2 j - t • (a⁻¹ • incoming c k i z.1 z.2 j)‖ ≤ _
  simp only [incoming, restLeg_eq_travelInput]
  change ‖(a⁻¹ • travelLeg (shifted c y i z.1) v).2 -
    (t • (a⁻¹ • travelLeg (shifted c k i z.1) v)).2‖ ≤ _
  rw [← softMark_travel_smul hA _ hY, ← softMark_travel_smul hA _ hK,
    ← softMark_travel_smul ht _ hK']
  change ‖(travelLeg S v).2 - (travelLeg R v).2‖ ≤
    (1 + 2 * ((S.1 + R.1) / invariantMass R)) * |S.1 - R.1|
  have hv : ‖v‖ = 1/2 := travel_opposite_norm (mem_sphere_zero_iff_norm.mp z.2.property) j
  calc
    _ ≤ (|S.1 - R.1| + 2 * |invariantMass S - invariantMass R|) * ‖v‖ :=
      travel_same_spatial R S hR hS hr v
    _ ≤ (|S.1 - R.1| + 2 * (((S.1 + R.1) / invariantMass R) * |S.1 - R.1|)) * ‖v‖ := by
      gcongr
      exact travel_same_spatial_mass R S hR hS hr
    _ = ((1 + 2 * ((S.1 + R.1) / invariantMass R)) * |S.1 - R.1|) * ‖v‖ := by ring
    _ ≤ _ := by
      rw [hv]
      apply mul_le_of_le_one_right (by positivity) (by norm_num)

set_option maxHeartbeats 1800000 in
theorem softMark_log_incoming (c : Constants) {ι : Type*} {d : Filter ι}
    {a T : ι → ℝ} {k : ι → Shell 3} {p : Shell 2} {z : ι → Sample}
    (i : Fin 2) (b : ℝ) (hb : 0 < b) (hT : Tendsto T d atTop)
    (ha : ∀ᶠ n in d, 0 < a n)
    (hk : Tendsto (fun n => (a n)⁻¹ • k n) d (𝓝 (Fin.snoc p 0)))
    (hp : total p ∈ futureCone)
    (hz : ∀ᶠ n in d, markedShell (k n) ∧ activeSample (k n) (z n) ∧
      future (shifted c (k n) i (z n).1)) :
    let t n := 1 + b / T n
    let y n := t n • k n
    (∀ᶠ n in d, activeSample (y n) (z n) ∧ future (shifted c (y n) i (z n).1)) ∧
    Tendsto (fun n => T n * dist ((a n)⁻¹ • incoming c (y n) i (z n).1 (z n).2)
      (t n • ((a n)⁻¹ • incoming c (k n) i (z n).1 (z n).2))) d (𝓝 0) ∧
    Tendsto (fun n => T n * |(a n)⁻¹ * ((shifted c (y n) i (z n).1).1 -
      t n * (shifted c (k n) i (z n).1).1)|) d (𝓝 0) := by
  let t (n : ι) := 1 + b / T n
  let y (n : ι) := t n • k n
  let S (n : ι) := (a n)⁻¹ • shifted c (y n) i (z n).1
  let R (n : ι) := t n • ((a n)⁻¹ • shifted c (k n) i (z n).1)
  have hLarge : ∀ᶠ n in d, 1 ≤ T n := hT.eventually_ge_atTop 1
  have htone : ∀ᶠ n in d, 1 ≤ t n := hLarge.mono fun n hn => by
    exact le_add_of_nonneg_right (div_nonneg hb.le (zero_le_one.trans hn))
  have htl : Tendsto t d (𝓝 1) := by
    have h := ((tendsto_inv_atTop_zero.comp hT).const_mul b).const_add (1 : ℝ)
    simpa only [div_eq_mul_inv, mul_zero, add_zero, Function.comp_apply, t] using h
  obtain ⟨_, _, _, _, hShift, _, _⟩ :=
    hardShift_soft_frames c ha hk hp (hz.mono fun _ hn => ⟨hn.1, hn.2.1⟩) i
  have hR : Tendsto R d (𝓝 (total p)) := by
    simpa only [one_smul, R] using htl.smul hShift
  have hRad : Tendsto (fun n => (a n)⁻¹ * radius (k n)) d (𝓝 0) := by
    have h := (((continuous_apply (Fin.last 2)).continuousAt.tendsto.comp hk).norm)
    rw [Fin.snoc_last, norm_zero] at h
    refine h.congr' (ha.mono fun n hn => ?_)
    simp only [Function.comp_apply, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hn).le, radius]
    rfl
  have hK : ∀ᶠ n in d, total (k n) ∈ futureCone ∧
      total (k n) - nullVec (k n 2) ∈ futureCone := by
    filter_upwards [hz] with n hn
    have hP := future_total_of_massShell hn.1.1
    have hPr : ‖-(total (k n)).2‖ < (total (k n)).1 := by
      simpa only [norm_neg] using (show ‖(total (k n)).2‖ < (total (k n)).1 from hP)
    refine ⟨hP, (lorentz_mem_futureCone_iff (pairBoost
      ((total (k n)).1, -(total (k n)).2) hPr) _).mp ?_⟩
    exact hardShift_cone_of_future hn.1.2.1
  have hactive : ∀ᶠ n in d, activeSample (y n) (z n) := by
    filter_upwards [htone, hz, hK] with n ht hn hkn
    exact softMark_active_smul (zero_lt_one.trans_le ht) hkn.1 hkn.2 hn.2.1
  have hSame : ∀ᶠ n in d, (S n).2 = (R n).2 := by
    filter_upwards [htone] with n hn
    simp only [S, R, y, Prod.smul_snd, Canonical.HardShift.shifted,
      total_smul (t n) (zero_le_one.trans hn), smul_smul, mul_comm (a n)⁻¹ (t n)]
  have hTimeEq (n : ι) : (S n).1 - (R n).1 =
      (a n)⁻¹ * ((shifted c (y n) i (z n).1).1 -
        t n * (shifted c (k n) i (z n).1).1) := by
    simp only [S, R, Prod.smul_fst, smul_eq_mul]
    ring
  have hPrice : ∀ᶠ n in d, T n * |(S n).1 - (R n).1| ≤
      b * t n * ((a n)⁻¹ * radius (k n)) := by
    filter_upwards [ha, hLarge, htone, hz, hK] with n hn hTn htn hzn hkn
    have hTpos : 0 < T n := zero_lt_one.trans_le hTn
    have htpos : 0 < t n := zero_lt_one.trans_le htn
    rw [hTimeEq, abs_mul, abs_of_pos (inv_pos.mpr hn)]
    have hcancel : T n * (t n - 1) = b := by
      dsimp only [t]
      field_simp
      ring
    calc
      _ ≤ T n * ((a n)⁻¹ * (t n * radius (k n) * (t n - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (softMark_time_bound c htn hkn.1 hkn.2 i hzn.2.1) (inv_pos.mpr hn).le) hTpos.le
      _ = (T n * (t n - 1)) * t n * ((a n)⁻¹ * radius (k n)) := by ring
      _ = _ := by rw [hcancel]
  have hScaled : Tendsto (fun n => T n * |(S n).1 - (R n).1|) d (𝓝 0) := by
    refine squeeze_zero' (hLarge.mono fun n hn => mul_nonneg (zero_le_one.trans hn) (abs_nonneg _))
      hPrice ?_
    simpa only [mul_one, mul_zero] using (htl.const_mul b).mul hRad
  have hTimeDelta : Tendsto (fun n => (S n).1 - (R n).1) d (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hLarge.mono fun n hn => le_mul_of_one_le_left (abs_nonneg _) hn) hScaled
  have hS : Tendsto S d (𝓝 (total p)) := by
    have hRtime := continuous_fst.continuousAt.tendsto.comp hR
    have hRspace := continuous_snd.continuousAt.tendsto.comp hR
    have hStime : Tendsto (fun n => (S n).1) d (𝓝 (total p).1) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hTimeDelta.add hRtime
    exact hStime.prodMk_nhds (hRspace.congr' (hSame.mono fun n hn => hn.symm))
  have hYFuture : ∀ᶠ n in d, future (shifted c (y n) i (z n).1) := by
    filter_upwards [ha, hS.eventually (isOpen_futureCone.mem_nhds hp)] with n hn hSn
    exact future_of_cone ((softMark_cone_smul_iff (inv_pos.mpr hn) _).mp hSn)
  refine ⟨hactive.and hYFuture, ?_, by simpa only [hTimeEq] using hScaled⟩
  have hS₁ := continuous_fst.continuousAt.tendsto.comp hS
  have hR₁ := continuous_fst.continuousAt.tendsto.comp hR
  have hmC : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have hRm := hmC.continuousAt.tendsto.comp hR
  let C (n : ι) := 1 + 2 * (((S n).1 + (R n).1) / invariantMass (R n))
  have hCoeff : Tendsto C d
      (𝓝 (1 + 2 * (((total p).1 + (total p).1) / invariantMass (total p)))) :=
    (((hS₁.add hR₁).div hRm (invariantMass_pos_of_future _ hp).ne').const_mul 2).const_add 1
  refine squeeze_zero' (g := fun n => C n * (T n * |(S n).1 - (R n).1|))
    (hLarge.mono fun n hn => mul_nonneg (zero_le_one.trans hn) dist_nonneg) ?_ ?_
  · filter_upwards [ha, hLarge, htone, hz, hYFuture, hSame] with n hn hTn htn hzn hyn hsame
    have h := softMark_incoming_dist c hn (zero_lt_one.trans_le htn)
      (k n) (y n) i (z n) hzn.2.2 hyn hsame
    dsimp only at h
    calc
      _ ≤ T n * (C n * |(S n).1 - (R n).1|) :=
        mul_le_mul_of_nonneg_left h (zero_le_one.trans hTn)
      _ = C n * (T n * |(S n).1 - (R n).1|) := by ring
  · simpa only [mul_zero] using hCoeff.mul hScaled

end QG.Scalar.Scattering
