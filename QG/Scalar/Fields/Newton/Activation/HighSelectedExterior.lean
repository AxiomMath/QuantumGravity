import QG.Scalar.Fields.Newton.Activation.HighExteriorRead
import QG.Scalar.Fields.Newton.Readings.HighReadSelected
import QG.Scalar.Fields.Newton.Activation.HighShellCurve
import QG.Scalar.Fields.Newton.Activation.HighReadingSupport

/-! The eight-coordinate exterior on the selected moving near dyads. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (Profiles scale trialProfiles)
open Canonical.RadialDelay (Design UpperMesh)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open private high_near_radius_top from QG.Scalar.Fields.Newton.Spin.HighRawSelected

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The order price is fixed by the stage, before the choice of dyad or curve. -/
def highProfileExteriorCost (c : Constants) (a : ℝ) (F : Profiles) (j p : ℕ) : ℝ :=
  let κ := max 1 (newtonTaperPrice j / c.mass)
  highReadStagePrice c (highExteriorReadSymbol c a (F.epsilon j))
    ((j + 1 : ℝ)^7 * κ) (4*c.mass*a*κ) (2/a) j p

/-- On the selected shell curve the actual exterior is a smooth reading
with a single high expansion for all fixed precisions. -/
theorem high_profile_exterior {c : Constants} {M : UpperMesh}
    (d : Design c M) {a : ℝ} (ha : 0 < a) (F : Profiles)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) d.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highProfileExteriorCost c a F) j ≤ |rate j|)
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale d.windows (L n) (i n))
    (hI : IsCompact I)
    (hCurve : HighShellCurve c d.windows a I L (fun n => scale (i n)) y) :
    HighJet c I L y
      (fun n => highExteriorRead d F a (i n))
      (fun n f => highExteriorReadSymbol c a
        (F.epsilon (d.windows.stage (scale (i n))))
        (fun q => newtonReading f (L n) (scale (i n))
          (highExteriorReadLeg d F (i n) q))) := by
  let r (n : ℕ) := scale (i n)
  let j (n : ℕ) := d.windows.stage (r n)
  let κ (n : ℕ) := max 1 (newtonTaperPrice (j n) / c.mass)
  let K (n : ℕ) := (j n + 1 : ℝ)^7 * κ n
  let r₀ (n : ℕ) := 4*c.mass*a*κ n
  let B (_ : ℕ) := 2/a
  let g (n : ℕ) := highExteriorReadSymbol c a (F.epsilon (j n))
  let w (n : ℕ) := highExteriorReadLeg d F (i n)
  let T (n : ℕ) := highExteriorRead d F a (i n)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hrTop : Tendsto r atTop atTop := high_near_radius_top hL hNear
  have hPay (p : ℕ) : subpower atTop (Real.log ∘ L)
      (fun n => highReadStagePrice c (g n) (K n) (r₀ n) (B n) (j n) p) 0 :=
    high_stage_price windows hRate hL hrTop (hNear.mono fun _ h => h.band.2) p
  refine high_read_selected (r := r) (κ := κ) (K := K) (r₀ := r₀) (B := B)
    (g := g) (w := w) (T := T) hI hL hPay hCurve.radius ?_ ?_
  · filter_upwards [(d.windows.unbounded.comp hrTop).eventually_ge_atTop 3,
      hL.eventually_gt_atTop 0] with n hj hl
    exact high_exterior_split d F (i n) hj hl
  filter_upwards [hL.eventually_gt_atTop 0, hNear, hCurve.date] with n hl hn hc
  have hr : 0 < r n := by unfold r scale; positivity
  have hκ : 0 ≤ κ n := zero_le_one.trans (le_max_left _ _)
  have hK : L n / r n * κ n ≤ K n :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr hn.reciprocal) hκ
  have hr₀ : 0 ≤ r₀ n := by dsimp only [r₀]; positivity
  have hB : 0 ≤ B n := div_nonneg (by norm_num) ha.le
  obtain ⟨hw, hW⟩ := high_exterior_read_legs d F (i n)
  refine ⟨hr, hκ, hK, hr₀, hB, high_exterior_read_norm d F ha (i n),
    high_exterior_read_smooth c ha _, fun _ _ => high_exterior_read_bound c ha _ _,
    fun z m => high_exterior_read_wave d F ha (i n) m z,
    hw, hW, fun s => (hc.smooth s).2, hc.weighted, hc.continuous.continuousOn,
    fun m => (hc.labels m).continuousOn, ?_⟩
  intro s _
  let f := toAmp c (y n s)
  have hfE : Amplitude (toEnergy c f) :=
    (QG.Scalar.Laboratory.newton_label_lower_amplitudes c (hc.smooth s).2 (hc.weighted s 1)).1
  have hEnergy : L n * normAmp (toEnergy c f)^2 ≤ 2*(c.mass*a)*r n :=
    (hc.energy s).2.2.2
  have hSize : L n / r n * normAmp (toEnergy c f)^2 ≤ 2*(c.mass*a) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    exact hEnergy
  refine (pi_norm_le_iff_of_nonneg hr₀).2 fun q => ?_
  rw [Real.norm_eq_abs]
  refine (newton_reading_bound hfE hl hr (hw q) (hW q)).trans ?_
  calc
    _ = (L n / r n * normAmp (toEnergy c f)^2) * κ n := by ring
    _ ≤ (2*(c.mass*a)) * κ n := mul_le_mul_of_nonneg_right hSize hκ
    _ ≤ r₀ n := mul_le_mul_of_nonneg_right
      (show 2*(c.mass*a) ≤ 4*c.mass*a by nlinarith only [mul_nonneg hm.le ha.le]) hκ

/-- The exterior cost for the standard trial profile. -/
def highExteriorCost (c : Constants) (a : ℝ) (j p : ℕ) : ℝ :=
  highProfileExteriorCost c a trialProfiles j p

/-- The selected exterior at the standard trial profile. -/
theorem high_selected_exterior {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highExteriorCost c S.blocks.a) j ≤ |rate j|)
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hI : IsCompact I)
    (hCurve : HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y) :
    HighJet c I L y
      (fun n => highExteriorRead S.design trialProfiles S.blocks.a (i n))
      (fun n f => highExteriorReadSymbol c S.blocks.a
        (trialProfiles.epsilon (S.design.windows.stage (scale (i n))))
        (fun q => newtonReading f (L n) (scale (i n))
          (highExteriorReadLeg S.design trialProfiles (i n) q))) :=
  high_profile_exterior S.design S.blocks.a_pos trialProfiles windows hRate hL hNear hI hCurve

end QG.Scalar.Fields
