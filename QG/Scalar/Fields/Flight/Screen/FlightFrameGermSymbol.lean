import QG.Scalar.Fields.Flight.Screen.FlightFrameGermAction
import QG.Scalar.Fields.Flight.Screen.FlightFrameGermPrice

/-! The shape of the principal extension off the ray has no effect
on either generator test to the required order. The raw data and
the complete lower matrix are retained. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)

open private grazingIntegrated_temperate grazingIntegrated_action_measurable
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

theorem flight_frame_germ_symbol (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (n k : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i) :
    ∃ M ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {y p : Space3}
    {F D : Phase → ℂ} {G : Component → Component → Phase → ℂ},
    PilotGrazingSymbolBounds l c k 2 m T F →
    PilotGrazingSymbolBounds l c k 2 m T D →
    (∀ a b, PilotGrazingSymbolBounds l c k 0 m T (G a b)) →
    F =ᶠ[nhds 0] D → ∀ {v w : amplitudeSpace}, FlightFrameSymbol n S l y p F G v w →
      ∃ u, FlightFrameSymbol n S l y p D G v u ∧ ‖w-u‖ ≤ M*(l⁻¹)^(k+1) := by
  obtain ⟨B,hB,hAct⟩ := flight_frame_germ_action S hS k hc m T hT
  obtain ⟨C,hC,hPrice⟩ := flight_frame_germ_price n k hB
  refine ⟨‖flightFrameProject‖*C,mul_nonneg (norm_nonneg flightFrameProject) hC,?_⟩
  intro l hl y p F D G hF hD hG he v w hw
  obtain ⟨Z,q,g,u,W,hq,hg,hu,hW,hv,hpw⟩ := hw
  let d (a : Component) (i : ℕ) :=
    pilotGrazingEnvelopeAction l F G (g i) a - pilotGrazingEnvelopeAction l D G (g i) a
  have hd (a i) : Measurable (d a i) := by
    have h (A) (hA : PilotGrazingSymbolBounds l c k 2 m T A) :=
      grazingIntegrated_action_measurable l A G (grazingIntegrated_temperate hl hT A hA)
        (fun i j => grazingIntegrated_temperate hl hT (G i j) (hG i j)) (g i) a
    exact (h F hF).sub (h D hD)
  have hTest (a) := hPrice hl y p (d a) (fun i _ => hd a i) fun i hi =>
    hAct hl (g i) (fun b => (hg i hi b).2) F D G hF hD hG he a
  choose e hbound herr using hTest
  refine ⟨flightFrameProject (W-e),⟨Z,q,g,u,W-e,hq,hg,hu,?_,hv,rfl⟩,?_⟩
  · intro a
    change ⇑(W a - e a) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub (W a) (e a),hW a,herr a] with z h hw' he'
    rw [h,Pi.sub_apply,hw',he',← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    dsimp only [d,Pi.sub_apply]
    rw [sub_sub_cancel]
  have hl₀ := zero_le_one.trans hl
  have hnorm : ‖e‖ ≤ C*(l⁻¹)^(k+1) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hbound
  rw [hpw,← map_sub,sub_sub_cancel,mul_assoc]
  exact (flightFrameProject.le_opNorm e).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg flightFrameProject))

end QG.Scalar.Fields
