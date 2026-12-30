import QG.Scalar.Dynamics.Einstein.Fluctuations.KickCentre
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! Pulling a prescribed broad entry back through the fitted shear. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- Subtract the configuration contributed by the fitted shear. -/
def responseUndo {c : Constants} (A : Shear c) (l : ℝ) (g : Amp) : Amp :=
  g - (scaleKickCentre A l g - g)

/-- The subtracted configuration has zero shift, so the shear restores it exactly. -/
theorem scale_kick_undo {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    {g : Amp} (hg : Amplitude g) : scaleKickCentre A l (responseUndo A l g) = g := by
  let kick (f : Amp) := dilate l ((l : ℂ) • f)
  let drift := (A.form (shift (kick g))).drift (-1 / c.hbar)
  let q := (l⁻¹ : ℂ) • configuration ((dilationFrame hl).symm drift)
  have hUndo : responseUndo A l g = g - q := by
    rw [responseUndo, scaleKickCentre, dite_eq_left hl, responseLargeKickCenterLabel]
    change g - (g + q - g) = g - q
    rw [add_sub_cancel_left]
  have hKick {f : Amp} (hf : Amplitude f) : Amplitude (kick f) :=
    dilate_valid hl (amplitude_smul _ hf)
  have hConfig : kick q =ᵐ[volume] configuration drift := by
    dsimp only [kick, q]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'), one_smul]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (dilationFrame_configuration hl ((dilationFrame hl).symm drift)).symm
  have hSub : kick (g - q) = kick g - kick q := by
    funext k i
    simp [kick, dilate, mul_sub]
  have hKickUndo : kick (responseUndo A l g) =ᵐ[volume] kick g - configuration drift := by
    rw [hUndo, hSub]
    exact EventuallyEq.rfl.sub hConfig
  have hValidUndo : Amplitude (responseUndo A l g) := by
    rw [hUndo]
    exact amplitude_sub hg (amplitude_smul _ (config_valid _))
  have hShift : shift (kick (responseUndo A l g)) = shift (kick g) := by
    have hDrift := config_valid drift
    rw [shift_congr (hKick hValidUndo) (amplitude_sub (hKick hg) hDrift) hKickUndo,
      shift_sub (hKick hg) hDrift, shift_config, sub_zero]
  rw [scaleKickCentre, dite_eq_left hl, responseLargeKickCenterLabel]
  change responseUndo A l g + (l⁻¹ : ℂ) • configuration ((dilationFrame hl).symm
    ((A.form (shift (kick (responseUndo A l g)))).drift (-1 / c.hbar))) = g
  rw [hShift]
  change responseUndo A l g + q = g
  rw [hUndo, sub_add_cancel]

/-- The physical shear preserves the entry weights and interval bounds. -/
theorem response_shear_entry {c : Constants} (A : Shear c) {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x) :
    BroadEntry c L b (fun n => scaleKickCentre A (L n) (x n)) := by
  let l (n : ℕ) := max 1 (L n)
  have hl (n : ℕ) : 0 < l n := zero_lt_one.trans_le (le_max_left ..)
  let fitted (n : ℕ) := responseLargeKickCenterLabel A (hl n) (x n)
  have hScale : L =ᶠ[atTop] l :=
    (hL.eventually_ge_atTop 1).mono fun _ hn => (max_eq_right hn).symm
  have hFitted : (fun n => scaleKickCentre A (L n) (x n)) =ᶠ[atTop] fitted := by
    filter_upwards [hScale] with n hn
    rw [hn, scaleKickCentre, dite_eq_left (hl n)]
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hb.abs
  have hValid (n : ℕ) : Amplitude (scaleKickCentre A (L n) (x n)) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (scaleKickCentre A (L n) (x n))) := by
    by_cases hn : 0 < L n
    · have hCentre := newtonFittedCenter_amplitudes A hn (hx.input.valid n) (hx.input.weighted n)
      simpa only [scaleKickCentre, dite_eq_left hn] using And.intro hCentre.1 hCentre.2.2.1
    · simpa only [scaleKickCentre, dite_eq_right hn] using
        And.intro (hx.input.valid n) (hx.input.weighted n)
  have hInput : MiddleInput (fun n => |b n|) (fun n => scaleKickCentre A (L n) (x n)) := by
    refine ⟨fun n => (hValid n).1, fun n => (hValid n).2, fun m => ?_⟩
    obtain ⟨D, hD, hBound⟩ := (broad_input_shear A hl hAbs hx.input).size m
    refine ⟨D, hD, ?_⟩
    filter_upwards [hFitted, hBound] with n hn hPrice
    rwa [hn]
  have hIntervals : OpeningIntervals c l x := by
    obtain ⟨D, hD, hBound⟩ := hx.intervals
    refine ⟨D, hD, ?_⟩
    filter_upwards [hScale, hBound] with n hn hPrice
    rwa [← hn]
  obtain ⟨D, hD, hBound⟩ :=
    broad_shear_intervals A hl (hL.congr' hScale) hAbs hx.input hIntervals
  refine ⟨hInput, D, hD, ?_⟩
  filter_upwards [hScale, hFitted, hBound] with n hn hFit hPrice
  rwa [hFit, hn]

/-- The inverse preserves broad entry data and supplies the canonical
energy representative for the prescribed displaced frame. -/
theorem response_undo_entry {c : Constants} (A : Shear c) {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x) :
    let u := fun n => responseUndo A (L n) (x n)
    let y := fun n => toEnergy c (u n)
    BroadEntry c L b u ∧ (∀ n, X 0 (y n) ∧ Amplitude (toAmp c (y n))) ∧
      ∀ᶠ n in atTop, (L n • scaleKickCentre A (L n) (toAmp c (y n))) =ᵐ[volume]
        broadFrameLabel c L x n := by
  intro u y
  have hShear := response_shear_entry A hL hb hx
  have hu : BroadEntry c L b u := hx.sub (hShear.sub hx)
  have hAmp (n : ℕ) : Amplitude (toAmp c (y n)) :=
    (amplitude_congr (toAmp_toEnergy c (u n))).mpr (hu.input.valid n)
  refine ⟨hu, fun n => ⟨?_, hAmp n⟩, ?_⟩
  · exact (QG.Scalar.Laboratory.newton_energy_label c 0 (hu.input.valid n) (hu.input.weighted n 1)).1
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have hC := (scale_kick_congr A hn (hAmp n) (hu.input.valid n) (toAmp_toEnergy c (u n))).1
    rw [show scaleKickCentre A (L n) (u n) = x n from scale_kick_undo A hn (hx.input.valid n)] at hC
    exact (hC.const_smul (L n)).trans ((toAmp_toEnergy c (x n)).symm.const_smul (L n))

end QG.Scalar.Fields
