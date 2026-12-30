import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOptics
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFade

/-! The two aperture windows and a local criterion for positive coordinate derivative. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.BH (Barrier Schedule Tag M K last)
open QG.Canonical.Aperture
open scoped Topology

namespace QG.Scalar.Barriers

def apertureOpticsWindow (a b c d x : ℝ) : ℝ :=
  apertureStep a b x * (1 - apertureStep c d x)

theorem apertureOpticsWindow_smooth {a b c d : ℝ} (hab : a < b) (hcd : c < d) (n : ℕ) :
    ContDiff ℝ n (apertureOpticsWindow a b c d) :=
  ((apertureStep_spec hab).2.1 n).mul (contDiff_const.sub ((apertureStep_spec hcd).2.1 n))

theorem apertureOpticsWindow_bounds (a b c d x : ℝ) :
    apertureOpticsWindow a b c d x ∈ Icc 0 1 := by
  have ha₀ : 0 ≤ apertureStep a b x := Real.smoothTransition.nonneg _
  have ha₁ : apertureStep a b x ≤ 1 := Real.smoothTransition.le_one _
  have hc₀ : 0 ≤ apertureStep c d x := Real.smoothTransition.nonneg _
  have hc₁ : apertureStep c d x ≤ 1 := Real.smoothTransition.le_one _
  exact ⟨mul_nonneg ha₀ (sub_nonneg.mpr hc₁),
    (mul_le_of_le_one_right ha₀ (by linarith)).trans ha₁⟩

theorem apertureOpticsWindow_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc b c) : apertureOpticsWindow a b c d x = 1 := by
  rw [apertureOpticsWindow, (apertureStep_spec hab).2.2.2.2 x hx.1,
    (apertureStep_spec hcd).2.2.2.1 x hx.2, sub_zero, one_mul]

theorem apertureOpticsWindow_nonzero {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : apertureOpticsWindow a b c d x ≠ 0) : x ∈ Ioo a d := by
  constructor
  · exact lt_of_not_ge (fun h => hx (by
      rw [apertureOpticsWindow, (apertureStep_spec hab).2.2.2.1 x h, zero_mul]))
  · exact lt_of_not_ge (fun h => hx (by
      rw [apertureOpticsWindow, (apertureStep_spec hcd).2.2.2.2 x h, sub_self, mul_zero]))

theorem apertureOpticsWindow_support {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    tsupport (apertureOpticsWindow a b c d) ⊆ Icc a d :=
  closure_minimal (fun _ hx => Ioo_subset_Icc_self (apertureOpticsWindow_nonzero hab hcd hx))
    isClosed_Icc

def apertureShut (l : Tag) : ℝ → ℝ :=
  apertureOpticsWindow (K l / 8) (K l / 4) ((M l)^(5/2:ℝ) / 2) ((M l)^(5/2:ℝ))

def apertureStage (l : Tag) : ℝ → ℝ :=
  apertureOpticsWindow (K l / 4) (K l / 2) ((M l)^(5/2:ℝ) / 3) ((M l)^(5/2:ℝ) / 2)

variable {F : Barrier} {E : Family F} {s : Schedule} {b : Travel E s} {l : Tag}

def apertureOptics (hK : 0 < K l) (hM : 0 < M l)
    (hslope : ∀ U v, U - v ∈ Ioo (K l / 4) ((M l)^(5/2:ℝ) / 2) →
      1 / (U - v) ≤ lossRate b l U v) : Optics b l := by
  have hQ : 0 < (M l)^(5/2:ℝ) := Real.rpow_pos_of_pos hM _
  have h₁ : K l / 8 < K l / 4 := by linarith
  have h₂ : (M l)^(5/2:ℝ) / 2 < (M l)^(5/2:ℝ) := by linarith
  have h₃ : K l / 4 < K l / 2 := by linarith
  have h₄ : (M l)^(5/2:ℝ) / 3 < (M l)^(5/2:ℝ) / 2 := by linarith
  exact {
    shut := apertureShut l
    stage := apertureStage l
    η := apertureStep 1 2
    smooth := ⟨fun n => ⟨apertureOpticsWindow_smooth h₁ h₂ n,
        apertureOpticsWindow_smooth h₃ h₄ n⟩, apertureStep_spec (by norm_num)⟩
    window := ⟨apertureOpticsWindow_support h₁ h₂, apertureOpticsWindow_support h₃ h₄,
      fun _ => apertureOpticsWindow_one h₁ h₂, fun _ => apertureOpticsWindow_one h₃ h₄⟩
    slope := fun U v hv => hslope U v (apertureOpticsWindow_nonzero h₃ h₄ hv)
  }

theorem aperture_coordinate_deriv (y : Optics b l) {U v : ℝ}
    (hpath : DifferentiableAt ℝ (path b l U) v) :
    deriv (y.coordinate U) v = 1 +
      y.η (U/(M l)^(3/2:ℝ))^2 *
        (deriv y.shut (U-v) * path b l U v + y.shut (U-v) * lossRate b l U v) := by
  have hdiff : DifferentiableAt ℝ y.shut (U-v) :=
    ((y.smooth.1 1).1.differentiable (by norm_num)).differentiableAt
  have hp : HasDerivAt (fun w : ℝ => U-w) (-1) v := (hasDerivAt_id v).const_sub U
  have hshut := hdiff.hasDerivAt.comp v hp
  have h := (hasDerivAt_id v).sub
    ((hshut.mul_const (y.η (U/(M l)^(3/2:ℝ))^2)).mul hpath.hasDerivAt)
  rw [show deriv (y.coordinate U) v = _ from h.deriv]
  simp only [lossRate, Function.comp_apply]
  ring

theorem aperture_coordinate_deriv_outside (y : Optics b l) {U v : ℝ}
    (hv : U - v ∉ tsupport y.shut) : deriv (y.coordinate U) v = 1 := by
  have hc : Continuous (fun w : ℝ => U - w) := continuous_const.sub continuous_id
  have ho : IsOpen {w : ℝ | U - w ∉ tsupport y.shut} :=
    (isClosed_tsupport y.shut).isOpen_compl.preimage hc
  have he : y.coordinate U =ᶠ[𝓝 v] id := by
    filter_upwards [ho.mem_nhds hv] with w hw
    exact aperture_coordinate_eq_of_notMem_support y U w hw
  exact ((hasDerivAt_id v).congr_of_eventuallyEq he).deriv

theorem aperture_coordinate_positive (y : Optics b l) {U v : ℝ}
    (hshut : 0 ≤ y.shut (U - v))
    (hlocal : U-v ∈ tsupport y.shut →
      DifferentiableAt ℝ (path b l U) v ∧
      0 ≤ lossRate b l U v ∧ |deriv y.shut (U-v) * path b l U v| < 1) :
    0 < deriv (y.coordinate U) v := by
  by_cases hv : U - v ∈ tsupport y.shut
  · obtain ⟨hpath, hloss, hsmall⟩ := hlocal hv
    rw [aperture_coordinate_deriv y hpath]
    have he : y.η (U/(M l)^(3/2:ℝ)) ∈ Icc 0 1 := by
      let x := U/(M l)^(3/2:ℝ)
      have hlo : y.η (min x 1) = 0 := y.smooth.2.2.2.2.1 _ (min_le_right _ _)
      have hhi : y.η (max x 2) = 1 := y.smooth.2.2.2.2.2 _ (le_max_right _ _)
      have hmono := y.smooth.2.2.2.1
      exact ⟨by simpa only [hlo] using hmono (min_le_left x 1),
        by simpa only [hhi] using hmono (le_max_left x 2)⟩
    have hη : y.η (U/(M l)^(3/2:ℝ))^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ he.1 he.2 2
    have hprod := mul_nonneg hshut hloss
    have hsum : -1 < deriv y.shut (U-v) * path b l U v + y.shut (U-v) * lossRate b l U v :=
      (neg_lt_of_abs_lt hsmall).trans_le (le_add_of_nonneg_right hprod)
    rcases le_or_gt 0 (deriv y.shut (U-v) * path b l U v + y.shut (U-v) * lossRate b l U v)
      with hnonneg | hneg
    · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hnonneg)
    · have hle := mul_le_mul_of_nonpos_right hη hneg.le
      rw [one_mul] at hle
      linarith
  · rw [aperture_coordinate_deriv_outside y hv]
    norm_num

theorem aperture_timing_of_path (hK : 0 < K l) (hM : 0 < M l)
    (hslope : ∀ U v, U-v ∈ Ioo (K l / 4) ((M l)^(5/2:ℝ) / 2) →
      1 / (U-v) ≤ lossRate b l U v)
    (hpath : ∀ U ∈ Icc (0:ℝ) (last l + 2), ∀ v,
      U-v ∈ Icc (K l / 8) ((M l)^(5/2:ℝ)) →
      DifferentiableAt ℝ (path b l U) v ∧ 0 ≤ lossRate b l U v ∧
        |deriv (apertureShut l) (U-v) * path b l U v| < 1) :
    ∃ y : Optics b l, lossless y := by
  let y := apertureOptics hK hM hslope
  refine ⟨y, aperture_lossless_of_positive y (fun U hU v => ?_)⟩
  exact aperture_coordinate_positive y
    (apertureOpticsWindow_bounds _ _ _ _ _).1 (fun hv => hpath U hU v (y.window.1 hv))

end QG.Scalar.Barriers
