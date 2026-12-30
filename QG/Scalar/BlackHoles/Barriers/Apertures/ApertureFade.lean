import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrozenWaveTaper
import QG.Canonical.BlackHoles.Aperture

/-! The radial aperture profile and the switches for static pressure. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Barriers

abbrev apertureFade := taperFade

def apertureProfile (q : ℝ) : ℝ :=
  if 0 < q then apertureFade 1 (1 - 2 / q) else 1

theorem apertureProfile_bounds (q : ℝ) : apertureProfile q ∈ Icc 0 1 := by
  by_cases hq : 0 < q
  · simpa only [apertureProfile, ite_eq_left hq] using taperFade_bounds 1 (1 - 2 / q)
  · rw [apertureProfile, ite_eq_right hq]
    exact ⟨zero_le_one, le_rfl⟩

theorem apertureProfile_one {q : ℝ} (hq : q ≤ 1 / 2) : apertureProfile q = 1 := by
  by_cases hq₀ : 0 < q
  · rw [apertureProfile, ite_eq_left hq₀]
    exact (taperFade_spec zero_lt_one).2.2.1 q ⟨hq₀, hq⟩
  · exact ite_eq_right hq₀

theorem apertureProfile_zero {q : ℝ} (hq : 3 / 4 ≤ q) : apertureProfile q = 0 := by
  have hq₀ : 0 < q := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hq
  rw [apertureProfile, ite_eq_left hq₀]
  exact (taperFade_spec zero_lt_one).2.2.2 q (by simpa only [mul_one] using hq)

theorem apertureProfile_smooth (n : ℕ) : ContDiff ℝ n apertureProfile := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  by_cases hq : 0 < q
  · have harg : ContDiffAt ℝ n (fun t : ℝ => 1 - 2 / t) q :=
      contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hq.ne')
    have hf := ((taperFade_spec zero_lt_one).1 n).contDiffAt.comp q harg
    apply hf.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with t ht
    exact ite_eq_left ht
  · have hleft : q < 1 / 2 := by linarith [le_of_not_gt hq]
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hleft] with t ht
    exact apertureProfile_one (le_of_lt ht)

theorem apertureProfile_antitone : Antitone apertureProfile := by
  intro a b hab
  by_cases ha : 0 < a
  · have hb := ha.trans_le hab
    simp only [apertureProfile, ite_eq_left ha, ite_eq_left hb]
    exact (taperFade_spec zero_lt_one).2.1
      (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) ha hab) _)
  · rw [show apertureProfile a = 1 from ite_eq_right ha]
    exact (apertureProfile_bounds b).2

theorem apertureProfile_cutoff : step (fun y => 1 - apertureProfile y) (1 / 2) (3 / 4) := by
  refine ⟨by norm_num, fun n => contDiff_const.sub (apertureProfile_smooth n),
    fun a b hab => sub_le_sub_left (apertureProfile_antitone hab) _, ?_, ?_⟩
  · intro x hx
    change 1 - apertureProfile x = 0
    rw [apertureProfile_one hx, sub_self]
  · intro x hx
    change 1 - apertureProfile x = 1
    rw [apertureProfile_zero hx, sub_zero]

theorem apertureFade_fixedProfile {D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    apertureFade D (1 - 2 / x) = apertureProfile (x / D) := by
  rw [apertureProfile, ite_eq_left (div_pos hx hD)]
  unfold apertureFade taperFade
  have he : 4 + D * (1 - 2 / x - 1) = 4 + 1 * (1 - 2 / (x / D) - 1) := by
    field_simp
    ring
  rw [he]

theorem apertureFade_joint_smooth (n : ℕ) :
    ContDiff ℝ n (fun p : Plane => apertureFade p.1 p.2) := by
  unfold apertureFade taperFade
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem apertureFade_comp_smooth {n : ℕ} {D : ℝ → ℝ} (hD : ContDiff ℝ n D) :
    ContDiff ℝ n (fun p : Plane => apertureFade (D p.1) p.2) :=
  (apertureFade_joint_smooth n).comp ((hD.comp contDiff_fst).prodMk contDiff_snd)

theorem frozenTaper_fixedProfile (L : Finset Multiplet) (hL : ∀ i ∈ L, validMode i.1 i.2)
    {D x : ℝ} (hD : 12 < D) (hx : 0 < x) :
    (frozenTaper L hL hD).ζ (1-2/x) = apertureProfile (x/(frozenTaper L hL hD).D) :=
  apertureFade_fixedProfile (by linarith) hx

def apertureStep (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

theorem apertureStep_spec {a b : ℝ} (hab : a < b) : step (apertureStep a b) a b := by
  have hwidth := sub_pos.mpr hab
  refine ⟨hab, fun _ => Real.smoothTransition.contDiff.comp (by fun_prop),
    fun x y hxy => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hwidth.le), ?_, ?_⟩
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hwidth.le)
  · intro x hx
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hwidth).mpr (by
      rw [one_mul]; exact sub_le_sub_right hx _))

def aperturePressureSteps : QG.Canonical.Aperture.PressureSteps where
  inner := apertureStep (7 / 2) (9 / 2)
  outer := apertureStep 1 (3 / 2)
  innerMargins := ⟨7 / 2, 9 / 2, by norm_num, by norm_num, apertureStep_spec (by norm_num)⟩
  outerMargin := ⟨3 / 2, by norm_num, apertureStep_spec (by norm_num)⟩

end QG.Scalar.Barriers
