import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJet
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeModulate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScalar
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTaylor

/-! Unscaled window symbols on one translated polynomial Gaussian.
The constant term and the first inverse power of l are separated
so that the same formula applies to every order in the generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap InnerProductSpace Matrix

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Z₀" => (Complex.I • (1 : Matrix Axis Axis ℂ))
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Slots" => Component → FourierLp
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

open private time_carrier_envelope time_carrier_profile from QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier

def flightFrameTimeWords (k : ℕ) (l : ℝ) (y p : Space3) (P : Poly) (H : Phase → ℂ) : FourierLp :=
  ∑ i ∈ Finset.range k, ∑ v : Fin (i+1) → PilotGrazingCoordinate,
    (((l⁻¹:ℝ):ℂ)^i * pilotGrazingJet H (i+1) v) •
      flightFrameTimeCarrier l y p (pilotGrazingWord Z₀ (pilotGrazingXWord v) (pilotGrazingPWord v) P)

theorem FlightFrameSeparable.time_words {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I K : Set E} {F : E → Symbol} {b : Space3 → ℂ}
    (h : FlightFrameSeparable I F b) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (P : Poly) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ t ∈ K, ∀ y p : Space3,
      let z := flightFrameTimeCarrier l y p P
      let H := flightFrameWindowAt (F t) (y,p)
      ‖flightFrameWindowOp (F t) l z -
        (H 0 • z + ((l⁻¹:ℝ):ℂ) • flightFrameTimeWords k l y p P H)‖ ≤ C*(l⁻¹)^(k+1) := by
  obtain ⟨hW,hC,h₀,_⟩ := flight_frame_window
  obtain ⟨T,hT,bound⟩ := (h.translated hI hK hKI hW hC h₀).2
  obtain ⟨g,hg⟩ := time_carrier_envelope P
  have hZ : (Z₀)ᵀ = Z₀ := by simp
  obtain ⟨D,hD,taylor⟩ := flight_frame_time_taylor hZ hg k 3 hT
  obtain ⟨L,hL,price⟩ := flight_frame_time_modulate
  refine ⟨L*D,mul_nonneg (zero_le_one.trans hL) hD,?_⟩
  intro l hl t ht y p z H
  have hl₀ := zero_lt_one.trans_le hl
  have hH : PilotGrazingSymbolBounds l 1 k 0 0 T H := bound t ht (y,p) l 1 k
  obtain ⟨f,hf,he⟩ := pilotGrazingWave_fourier hl₀ y (l^2 • p) _ g hg
  obtain ⟨w,hw,hw'⟩ := flight_frame_time_scalar hl he hT hH (h.window_at hI (hKI ht) l y p)
  let Q := fun (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) =>
    pilotGrazingWord Z₀ (pilotGrazingXWord v) (pilotGrazingPWord v) P
  let u := fun (i : ℕ) v => (time_carrier_profile hl₀ y p (Q i v)).choose
  have hu (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) (x) : u i v x =
      pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z₀ (Q i v)) x :=
    (time_carrier_profile hl₀ y p (Q i v)).choose_spec x
  let a := fun (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) =>
    ((l⁻¹:ℝ):ℂ)^(i+1) * pilotGrazingJet H (i+1) v
  have hTerm : ((l⁻¹:ℝ):ℂ) • flightFrameTimeWords k l y p P H =
      ∑ i ∈ Finset.range k, ∑ v, a i v • (faceFlatComplexFourier (u i v)).toLp 2 volume := by
    simp only [flightFrameTimeWords,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← flight_frame_time_carrier hl₀ (hu i v),smul_smul,← mul_assoc,← pow_succ']
  rw [hTerm,show z = _ from flight_frame_time_carrier hl₀ hf,← hw',mul_assoc]
  refine price hl₀ (by positivity) y (k := k) w f u (H 0) a ?_
  intro x
  let X := l • (x-y)
  let A := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (x-y)
  let S := fun ξ : Space3 => H (l⁻¹ • (X,ξ))
  let G := faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ S (faceFlatComplexFourier g)) (-X)
  let T := ∑ i ∈ Finset.range k, ∑ v, a i v * pilotGrazingEval Z₀ (Q i v) (fun j => X j)
  have hDiff : w x - (H 0 * f x + ∑ i ∈ Finset.range k, ∑ v, a i v * u i v x) =
      A * (G - (H 0 * g X + T)) := by
    rw [hw,hf,hg X,mul_sub,mul_add A]
    change A * G - (H 0 * (A * pilotGrazingEval Z₀ P (fun j => X j)) + _) = _
    rw [mul_left_comm (H 0)]
    congr 2
    unfold T
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hu,pilotGrazingWave]
    exact mul_left_comm _ _ _
  have hNorm : ‖A‖ = l * Real.sqrt l := by
    have he : ‖grazingCarrierPhase (l^2 • p) (x-y)‖ = 1 :=
      Complex.norm_exp_I_mul_ofReal _
    dsimp only [A]
    rw [norm_mul,he,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [hDiff,norm_mul,hNorm,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (taylor hl hH X) (by positivity)

end QG.Scalar.Fields
