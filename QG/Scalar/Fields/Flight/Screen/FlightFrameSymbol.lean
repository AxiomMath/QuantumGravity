import QG.Scalar.Fields.Flight.Columns.FlightFramePacket
import QG.Scalar.Fields.Flight.Screen.FlightFrameZeroJet
import QG.Scalar.Fields.Flight.Screen.FlightFrameOperatorSum
import QG.Scalar.Fields.Flight.Screen.FlightFrameSeriesPrice
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingProject

/-! Projection of the actual Cartesian left symbol. The first power
of the inverse width is gained uniformly for either carrier. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped SchwartzMap
open private grazingIntegrated_temperate grazingIntegrated_action_measurable
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

local notation "Phase" => Space3 × Space3
local notation "Row" => Component → Lp ℂ 2 (volume : Measure Space3)

/-- One complex-linear projection for the initial value, the derivative,
and the left symbol in the moving Cartesian series. -/
def flightFrameProject : Row →L[ℂ] amplitudeSpace :=
  flight_grazing_project.choose

/-- The sum uses the Fourier variable before screening and the same
polynomial coefficients as the propagated series. -/
def FlightFrameSymbol (n : ℕ) (S : ℕ × ℕ → ℝ) (l : ℝ) (y p : Space3)
    (F : Phase → ℂ) (G : Component → Component → Phase → ℂ) (v w : amplitudeSpace) : Prop :=
  ∃ (Z : Matrix (Fin 3) (Fin 3) ℂ) (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
    (g : ℕ → Component → 𝓢(Space3, ℂ)) (u D : Row),
    q 0 sc = 0 ∧
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) ∧
    (∀ a, ⇑(u a) =ᵐ[volume] pilotGrazingSeries l y p Z q n a) ∧
    (∀ a, ⇑(D a) =ᵐ[volume] fun z =>
        ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
          ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i *
            pilotGrazingEnvelopeAction l F G (g i) a (l • (z-y))) ∧
    v = flightFrameProject u ∧ w = flightFrameProject D

theorem flight_frame_symbol (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j)
    {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) :
    ∃ M ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {y p : Space3} {z : Amp},
    FlightFrameSeries n S l y p z → ∀ hz : Amplitude z, ∀ {v : ℝ}
      {F : Phase → ℂ} {G : Component → Component → Phase → ℂ},
    F 0 = (v:ℂ) → PilotGrazingSymbolBounds l c 0 0 m T F →
    (∀ a b, PilotGrazingSymbolBounds l c 0 0 m T (G a b)) →
    ∃ w : amplitudeSpace, FlightFrameSymbol n S l y p F G (amplitudePoint hz) w ∧
      ‖w - (l^2*v) • amplitudePoint hz‖ ≤ M*l := by
  obtain ⟨K,hK,hJet⟩ := flight_frame_zero_jet S hS hc m T hT
  let C := Real.sqrt (Fintype.card Component)
  let J := (1+(Fintype.card Component:ℝ))*K
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) hK
  obtain ⟨H,hH,hPrice⟩ := flight_frame_series_price n hJ
  have hC : ‖flightFrameProject‖ ≤ C := flight_grazing_project.choose_spec.1
  refine ⟨max 1 (C*H),le_max_left ..,?_⟩
  intro l hl y p z hSeries hz v F G hv hF hG
  obtain ⟨_,Z,q,g,f,hq,hg,hf,he⟩ := hSeries
  let u := fun a => (f a).toLp 2 volume
  have hu (a) : ⇑(u a) =ᵐ[volume] pilotGrazingSeries l y p Z q n a :=
    ((f a).coeFn_toLp 2 volume).trans (Eventually.of_forall (hf a))
  have hTest (a : Component) := hPrice hl y p Z q a g F G (fun i hi => (hg i hi a).1)
    (fun i _ => grazingIntegrated_action_measurable l F G (grazingIntegrated_temperate hl hT F hF)
      (fun a b => grazingIntegrated_temperate hl hT (G a b) (hG a b)) (g i) a)
    (fun i hi X => flight_frame_operator_sum hl hK (g i) F G a X (by
      intro b A hA
      refine hJet hl (g i b) (hg i hi b).2 A ?_ X
      rcases Set.mem_insert_iff.mp hA with rfl | h
      · exact hF
      · rw [Set.mem_singleton_iff.mp h]
        exact hG a b)) (u a) (hu a)
  choose D hD hBound using hTest
  have hPoint : amplitudePoint hz = flightFrameProject u := by
    have hScreen := (flight_grazing_project.choose_spec.2.2.2 u f
      (fun a => (f a).coeFn_toLp 2 volume)).1
    refine Subtype.ext (frameRep_ext ((frameRep_ampLp hz).trans ?_))
    filter_upwards [he,hScreen] with k hk hs
    exact hk.trans hs.symm
  refine ⟨flightFrameProject D,⟨Z,q,g,u,D,hq,hg,hu,hD,hPoint,rfl⟩,?_⟩
  have hl₀ := zero_le_one.trans hl
  have hScale : (l:ℂ)^2 * F 0 = ((l^2*v:ℝ):ℂ) := by rw [hv,Complex.ofReal_mul,Complex.ofReal_pow]
  have hNorm : ‖D - ((l:ℂ)^2 * F 0) • u‖ ≤ H*l :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hH) hl₀)).mpr hBound
  have hScalar : (l^2*v) • flightFrameProject u =
      ((l:ℂ)^2 * F 0) • flightFrameProject u := by
    rw [hScale]
    exact (Complex.coe_smul (l^2*v) (flightFrameProject u)).symm
  rw [hPoint,hScalar,← map_smul,← map_sub]
  exact (flightFrameProject.le_opNorm _).trans ((mul_le_mul hC hNorm (norm_nonneg _)
    (Real.sqrt_nonneg _)).trans ((mul_assoc C H l).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hl₀)))

end QG.Scalar.Fields
