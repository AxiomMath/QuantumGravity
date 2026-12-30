import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfrared

/-! Cropping to an annulus retains the ordinary and energy normalization estimates. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem flight_frame_crop (c : Constants) {b : ℝ} (hb : 0 < b) :
    ∃ D ≥ (1:ℝ), ∀ {l R : ℝ} {z : Amp}, 1 ≤ l → 1 ≤ R →
      Amplitude z → normAmp z ≤ R →
      let w := fun k : Space3 => (1+b*‖k‖)^8
      Amplitude (weightedAmp z w) → normAmp (weightedAmp z w) ≤ R*l^16 →
      Amplitude (weightedAmp z (fun k => (w k)⁻¹)) →
      normAmp (weightedAmp z (fun k => (w k)⁻¹)) ≤ R*(l⁻¹)^16 →
      let v := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator z
      let f := toEnergy c v
      AmpCore c f ∧ (toAmp c f =ᵐ[volume] v) ∧ normAmp (toAmp c f) ≤ R ∧
      Amplitude (toAmp c (toAmp c f)) ∧ normAmp (toAmp c (toAmp c f)) ≤ D*R ∧
      normAmp (toAmp c f - z) ≤ D*R*(l⁻¹)^16 ∧
      normAmp (f - toEnergy c z) ≤ D*R*(l⁻¹)^14 := by
  let A := (1+b)^8
  let B := (b^8)⁻¹
  let H := Real.sqrt c.hbar
  let D := max 1 (max H⁻¹ (max (A + B) (H * (A + B))))
  have hDA : A + B ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDB : H * (A + B) ≤ D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDI : H⁻¹ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : 0 < H := Real.sqrt_pos.mpr c.quantum
  refine ⟨D, le_max_left _ _, ?_⟩
  intro l R z hl hR hz hzn w hzp hzpn hzm hzmn v f
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hL4 : 1 ≤ l^4 := one_le_pow₀ hl
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let L : Set Space3 := {k | ‖k‖ < 1}
  let U : Set Space3 := {k | l^4 < ‖k‖}
  let root (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hL : MeasurableSet L := measurableSet_lt measurable_norm measurable_const
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_norm
  have hroot : Measurable root := Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)
  have hw : Measurable w := (measurable_const.add (measurable_const.mul measurable_norm)).pow_const _
  have hw₀ (k : Space3) : 0 < w k := by
    change 0 < (1+b*‖k‖)^8
    positivity
  have price {T : Set Space3} {u : Amp} (hT : MeasurableSet T) (hu : Amplitude u)
      {a : Space3 → ℝ} (ha : Measurable a) {C : ℝ} (hC : 0 ≤ C)
      (hbound : ∀ k ∈ T, |a k| ≤ C) :
      Amplitude (weightedAmp (T.indicator u) a) ∧
        normAmp (weightedAmp (T.indicator u) a) ≤ C * normAmp u := by
    have he : weightedAmp (T.indicator u) a = weightAmp (T.indicator a) u := by
      funext k
      by_cases hk : k ∈ T <;> simp [weightedAmp, weightAmp, hk]
    rw [he]
    refine QG.Scalar.Laboratory.faceGreen_bounded_weight (ha.indicator hT) hC (.of_forall fun k => ?_) hu
    by_cases hk : k ∈ T
    · simpa only [indicator_of_mem hk] using hbound k hk
    · simpa only [indicator_of_notMem hk, abs_zero] using hC
  have ratioPrice {T : Set Space3} (hT : MeasurableSet T)
      {d a : Space3 → ℝ} (hd : Measurable d) (ha : Measurable a)
      (hd₀ : ∀ k ∈ T, d k ≠ 0) (hu : Amplitude (weightedAmp z d))
      {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k ∈ T, |a k / d k| ≤ C) :
      Amplitude (weightedAmp (T.indicator z) a) ∧
        normAmp (weightedAmp (T.indicator z) a) ≤ C * normAmp (weightedAmp z d) := by
    have he : weightedAmp (T.indicator (weightedAmp z d)) (fun k => a k / d k) =
        weightedAmp (T.indicator z) a := by
      funext k
      by_cases hk : k ∈ T
      · simp only [weightedAmp, indicator_of_mem hk, smul_smul, div_mul_cancel₀ _ (hd₀ k hk)]
      · simp [weightedAmp, hk]
    rw [← he]
    exact price hT hu (ha.div hd) hC hbound
  have hone (u : Amp) : weightedAmp u (fun _ => 1) = u := by
    funext k
    exact one_smul ℝ (u k)
  have hv : Amplitude v ∧ normAmp v ≤ R := by
    have hclip := price hS hz (a := fun _ => 1) measurable_const zero_le_one (by simp)
    rw [hone, one_mul] at hclip
    exact ⟨hclip.1, hclip.2.trans hzn⟩
  have hround : toAmp c f =ᵐ[volume] v := toAmp_toEnergy c v
  have hcore : AmpCore c f := by
    refine ⟨fun m => ?_, amplitude_congr hround.symm hv.1⟩
    let a (k : Space3) := bracket k ^ m * root k
    let C := Real.sqrt (1 + (l^4)^2) ^ m * Real.sqrt (c.hbar * l^4)
    have he : xWeight m f = weightedAmp v a := by
      funext k
      simp only [xWeight, f, toEnergy, weightedAmp, smul_smul, a, root]
    have ha : Measurable a := ((by unfold bracket; fun_prop : Measurable bracket).pow_const _).mul hroot
    have hbound (k : Space3) (hk : k ∈ S) : |a k| ≤ C := by
      rw [abs_of_nonneg (by dsimp [a, bracket, root]; positivity)]
      have hk₄ : ‖k‖ ≤ l^4 := hk.2
      exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg k) hk₄ 2) 1)) _)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk₄ c.quantum.le))
        (Real.sqrt_nonneg _) (by positivity)
    rw [X, he]
    exact (price hS hz ha (by dsimp [C]; positivity) hbound).1
  have hinv : Amplitude (weightedAmp v (fun k => (root k)⁻¹)) ∧
      normAmp (weightedAmp v (fun k => (root k)⁻¹)) ≤ H⁻¹ * normAmp z := by
    refine price hS hz hroot.inv (inv_nonneg.mpr hH.le) fun k hk => ?_
    change |(root k)⁻¹| ≤ H⁻¹
    rw [abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ root k from Real.sqrt_nonneg _))]
    exact inv_anti₀ hH (Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hk.1))
  have hround₂ : toAmp c (toAmp c f) =ᵐ[volume] weightedAmp v (fun k => (root k)⁻¹) :=
    hround.mono fun k hk => congrArg ((root k)⁻¹ • ·) hk
  have hlow (k : Space3) (hk : k ∈ L) : w k ≤ A := by
    change (1+b*‖k‖)^8 ≤ (1+b)^8
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add_right (mul_le_of_le_one_right hb.le (le_of_lt hk)) 1
  have hroot_low (k : Space3) (hk : k ∈ L) : root k ≤ H :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right c.quantum.le (le_of_lt hk))
  have hhigh (k : Space3) : (b*‖k‖)^8 ≤ w k := by
    change (b*‖k‖)^8 ≤ (1+b*‖k‖)^8
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _
  have hhigh_ord (k : Space3) (hk : k ∈ U) : |1 / w k| ≤ B * (l⁻¹)^32 := by
    have hk₄ : l^4 ≤ ‖k‖ := le_of_lt hk
    have hk₀ : 0 < ‖k‖ := (pow_pos hl₀ 4).trans_le hk₄
    rw [abs_of_nonneg (div_nonneg zero_le_one (hw₀ k).le), one_div]
    calc
      (w k)⁻¹ ≤ ((b*‖k‖)^8)⁻¹ := inv_anti₀ (by positivity) (hhigh k)
      _ = B * (‖k‖^8)⁻¹ := by rw [mul_pow, mul_inv]
      _ ≤ B * (l⁻¹)^32 := by
        rw [inv_pow, show (32 : ℕ) = 4*8 by decide, pow_mul]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (pow_nonneg hl₀.le _) hk₄ _)) hB
  have hhigh_energy (k : Space3) (hk : k ∈ U) : |root k / w k| ≤ H * B * (l⁻¹)^30 := by
    have hk₄ : l^4 ≤ ‖k‖ := le_of_lt hk
    have hk₀ : 0 < ‖k‖ := (pow_pos hl₀ 4).trans_le hk₄
    let s := Real.sqrt ‖k‖
    have hs : 0 < s := Real.sqrt_pos.mpr hk₀
    have hs₂ : s^2 = ‖k‖ := Real.sq_sqrt (norm_nonneg _)
    have hls : l^2 ≤ s := by
      apply le_of_sq_le_sq _ hs.le
      rw [← pow_mul, hs₂]
      exact hk₄
    have hpow : ‖k‖^8 = s^16 := by
      rw [show (16 : ℕ) = 2*8 by decide, pow_mul, hs₂]
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hw₀ k).le)]
    calc
      root k / w k ≤ root k / (b*‖k‖)^8 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (hhigh k)
      _ = H * B * (s^15)⁻¹ := by
        rw [show root k = H * s from Real.sqrt_mul c.quantum.le _, mul_pow, hpow,
          show (16 : ℕ) = 15+1 by decide, pow_succ]
        dsimp only [B]
        field_simp
      _ ≤ H * B * (l⁻¹)^30 := by
        rw [inv_pow, show (30 : ℕ) = 2*15 by decide, pow_mul]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (pow_nonneg hl₀.le _) hls _)) (mul_nonneg hH.le hB)
  have hcancel (n : ℕ) : (l⁻¹)^(16+n) * l^16 = (l⁻¹)^n := by
    rw [pow_add, mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hl₀.ne'), one_mul]
  have hcompare : (l⁻¹)^16 ≤ (l⁻¹)^14 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hl₀.le) (inv_le_one_of_one_le₀ hl) (by decide)
  have hlo : Amplitude (L.indicator z) ∧ normAmp (L.indicator z) ≤ A * R * (l⁻¹)^16 := by
    have hbound (k : Space3) (hk : k ∈ L) : |1 / (w k)⁻¹| ≤ A := by
      rw [one_div, inv_inv, abs_of_pos (hw₀ k)]
      exact hlow k hk
    obtain ⟨hp, hn⟩ := ratioPrice hL hw.inv measurable_const
      (fun k _ => inv_ne_zero (hw₀ k).ne') hzm hA hbound
    rw [hone] at hp hn
    exact ⟨hp, (hn.trans (mul_le_mul_of_nonneg_left hzmn hA)).trans_eq (by ring)⟩
  have hhi : Amplitude (U.indicator z) ∧ normAmp (U.indicator z) ≤ B * R * (l⁻¹)^16 := by
    have hc : 0 ≤ B * (l⁻¹)^32 := mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hl₀.le) _)
    obtain ⟨hp, hn⟩ := ratioPrice hU hw measurable_const (fun k _ => (hw₀ k).ne') hzp hc hhigh_ord
    rw [hone] at hp hn
    refine ⟨hp, (hn.trans (mul_le_mul_of_nonneg_left hzpn hc)).trans_eq ?_⟩
    calc
      _ = B * R * ((l⁻¹)^(16+16) * l^16) := by ring
      _ = _ := by rw [hcancel]
  have helo : Amplitude (toEnergy c (L.indicator z)) ∧
      normAmp (toEnergy c (L.indicator z)) ≤ H * A * R * (l⁻¹)^14 := by
    have hbound (k : Space3) (hk : k ∈ L) : |root k / (w k)⁻¹| ≤ H * A := by
      rw [div_inv_eq_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hw₀ k).le)]
      exact mul_le_mul (hroot_low k hk) (hlow k hk) (hw₀ k).le hH.le
    have hc := mul_nonneg hH.le hA
    obtain ⟨hp, hn⟩ := ratioPrice hL hw.inv hroot (fun k _ => inv_ne_zero (hw₀ k).ne') hzm hc hbound
    refine ⟨hp, (hn.trans (mul_le_mul_of_nonneg_left hzmn hc)).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hcompare (mul_nonneg hc hR₀)
  have hehi : Amplitude (toEnergy c (U.indicator z)) ∧
      normAmp (toEnergy c (U.indicator z)) ≤ H * B * R * (l⁻¹)^14 := by
    have hc : 0 ≤ H * B * (l⁻¹)^30 := mul_nonneg (mul_nonneg hH.le hB)
      (pow_nonneg (inv_nonneg.mpr hl₀.le) _)
    obtain ⟨hp, hn⟩ := ratioPrice hU hw hroot (fun k _ => (hw₀ k).ne') hzp hc hhigh_energy
    refine ⟨hp, (hn.trans (mul_le_mul_of_nonneg_left hzpn hc)).trans_eq ?_⟩
    calc
      _ = H * B * R * ((l⁻¹)^(16+14) * l^16) := by ring
      _ = _ := by rw [hcancel]
  have hsplit : v - z = -(L.indicator z + U.indicator z) := by
    funext k
    by_cases hkL : ‖k‖ < 1
    · have hkU : ¬ l^4 < ‖k‖ := not_lt_of_ge (le_of_lt (hkL.trans_le hL4))
      simp [v, L, U, hkL, hkU, not_le_of_gt hkL]
    · by_cases hkU : l^4 < ‖k‖
      · simp [v, L, U, hkL, hkU, not_le_of_gt hkU]
      · simp [v, L, U, hkL, hkU, le_of_not_gt hkL, le_of_not_gt hkU]
  have hesplit : f - toEnergy c z = -(toEnergy c (L.indicator z) + toEnergy c (U.indicator z)) := by
    funext k
    change root k • v k - root k • z k =
      -(root k • L.indicator z k + root k • U.indicator z k)
    rw [← smul_sub, ← smul_add, ← smul_neg]
    exact congrArg (root k • ·) (congrFun hsplit k)
  have htriangle {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
      normAmp (-(u+v)) ≤ normAmp u + normAmp v := by
    rw [← ampLp_norm (amplitude_neg (amplitude_add hu hv)), ampLp_neg (amplitude_add hu hv),
      norm_neg, ampLp_add hu hv, ← ampLp_norm hu, ← ampLp_norm hv]
    exact norm_add_le _ _
  refine ⟨hcore, hround, (norm_congr hround).trans_le hv.2, amplitude_congr hround₂.symm hinv.1,
    ?_, ?_, ?_⟩
  · rw [norm_congr hround₂]
    exact (hinv.2.trans (mul_le_mul_of_nonneg_left hzn (inv_nonneg.mpr hH.le))).trans
      (mul_le_mul_of_nonneg_right hDI hR₀)
  · rw [norm_congr (hround.sub EventuallyEq.rfl), hsplit]
    calc
      _ ≤ A * R * (l⁻¹)^16 + B * R * (l⁻¹)^16 :=
        (htriangle hlo.1 hhi.1).trans (add_le_add hlo.2 hhi.2)
      _ = (A+B) * R * (l⁻¹)^16 := by ring
      _ ≤ D*R*(l⁻¹)^16 := by gcongr
  · rw [hesplit]
    calc
      _ ≤ H * A * R * (l⁻¹)^14 + H * B * R * (l⁻¹)^14 :=
        (htriangle helo.1 hehi.1).trans (add_le_add helo.2 hehi.2)
      _ = (H*(A+B)) * R * (l⁻¹)^14 := by ring
      _ ≤ D*R*(l⁻¹)^14 := by gcongr

end QG.Scalar.Fields
