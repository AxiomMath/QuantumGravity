import QG.Scalar.Fields.Flight.Screen.FlightFramePhysicalRecovery
import QG.Scalar.Fields.Flight.Screen.FlightFrameVelocityGraph
import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbolNorm

/-! On the projected series the loss in testing a physical approximation
against its own defect is fixed, independent of the requested order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection
open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

local notation "Phase" => Space3 × Space3
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

/-- One price works for either quadrature and any smooth moving
inverse. At order eight the two weak errors need order 36. -/
theorem flight_frame_weak_velocity {c : Constants} {B : StationaryEnergy c} (F : PhaseGradient B) :
    ∃ δ > (0:ℝ), ∀ {R M : ℝ}, 1 ≤ R → 1 ≤ M →
    ∀ n k : ℕ, ∀ {d : ℝ}, 0 < d → ∀ (order : ℕ → ℕ) (U : ℕ → ℝ), (∀ j, 0 ≤ U j) →
    ∀ S : ℕ × ℕ → ℝ, (∀ j, 0 ≤ S j) →
    ∃ K ≥ (1:ℝ), ∀ r : ℕ, ∀ {l b : ℝ}, 1 ≤ l →
    ∀ {y : Amp}, inBall F.radius y → SmoothEnergy y → xNorm 4 y ≤ δ →
    ∀ {p q : Space3} {m A : amplitudeSpace} {D : Phase → ℂ} {G : Component → Component → Phase → ℂ},
    PilotGrazingSymbolBounds l d k 2 order U D →
    (∀ i j, PilotGrazingSymbolBounds l d k 0 order U (G i j)) →
    FlightFrameSymbol n S l p q D G m A →
    ∀ {Y P' : FrameOp} {Q : List (Factor)} {T : Tangent}, FlightFrameAt b R Y Q T → ‖P'‖ ≤ R →
    ∀ e : ℂ, ‖e‖ = 1 → ∀ {z : Amp} (hz : Amplitude z), amplitudePoint hz = m →
    let v := flightFrameSeed c T l (e • z)
    let W := flightFrameVelocity c l (flightFrameInverse Y Q) P' e m A
    let L := M * (l⁻¹)^(2*r+20)
    (∃ a : Auxiliary 2, let H := flightFrameResponse c y (B.lift y) v (realizeAux a)
      (∀ d : TestAux, compactAux d → |∫ x, H 0 (testAux d) x| ≤ L * dirichlet (testAux d)) ∧
      (∀ w : Amp, SmoothEnergy w → let z := vectorField w
        |∫ x, flightFramePairing W z x + H z 0 x| ≤ L * (xNorm 2 z + xNorm 3 w))) →
    normAmp (W - vectorField (F.linearization y v)) ≤ K * (l⁻¹)^r := by
  obtain ⟨δ,hδ,C,hC,recover⟩ := flight_frame_physical_recovery F
  refine ⟨δ,hδ,?_⟩
  intro R M hR hM n k d hd order U hU S hS
  obtain ⟨R',_,symbol⟩ := flight_frame_symbol_norm n k hd order U hU S hS
  obtain ⟨J,hJ,graph⟩ := flight_frame_velocity_graph c (hR.trans (le_max_left R R'))
  let K := C*M*J
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hM) hJ
  refine ⟨K,hK,?_⟩
  intro r l b hl y hy hs hSmall p q m A D G hD hG hSym Y P' Q T hFrame hP' e he z hz heq v W L hWeak
  obtain ⟨a,hAux,hFree⟩ := hWeak
  have hl₀ := zero_lt_one.trans_le hl
  have hL := mul_nonneg (zero_le_one.trans hM) (pow_nonneg (inv_nonneg.mpr hl₀.le) (2*r+20))
  obtain ⟨hm,hA⟩ := symbol hl hD hG hSym
  have hP := (hFrame.inverse (zero_le_one.trans hR)).1
  have hInv : ∃ h : Amplitude (T.inverse (e • z)),
      amplitudePoint h = flightFrameInverse Y Q (e • m) := by
    obtain ⟨h,hi⟩ := (hFrame.2.2 (amplitude_smul e hz)).2
    refine ⟨h,?_⟩
    rw [frame_inverse_apply,hi,frame_point_smul e hz,heq]
  obtain ⟨hv,hW,hGraph⟩ := graph hl he (hm.trans (le_max_right ..))
    (hA.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
    (hP.trans (le_max_left ..)) (hP'.trans (le_max_left ..)) hInv
  have hGap (k : Space3) (hk : ‖k‖ < 1) : W k = 0 := by
    have hOut : k ∉ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4} := fun h => hk.not_ge h.1
    simp only [W,flightFrameVelocity,flightFrameRestore,toEnergy,weightedAmp,
      indicator_of_notMem hOut,smul_zero]
  have hBound := recover hy hs hSmall hv hW hGap a hL hAux hFree
  have hKn := zero_le_one.trans hK
  apply le_of_sq_le_sq _ (mul_nonneg hKn (by positivity))
  calc
    _ ≤ C * L * (J*l^20) :=
      hBound.trans (mul_le_mul_of_nonneg_left hGraph (mul_nonneg (zero_le_one.trans hC) hL))
    _ = K*((l⁻¹)^r)^2 := by
      dsimp only [K,L]
      rw [pow_add, mul_comm 2 r, pow_mul]
      field_simp [hl₀.ne']
    _ ≤ K^2*((l⁻¹)^r)^2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by decide)) (sq_nonneg _)
    _ = _ := (mul_pow ..).symm

end QG.Scalar.Fields
