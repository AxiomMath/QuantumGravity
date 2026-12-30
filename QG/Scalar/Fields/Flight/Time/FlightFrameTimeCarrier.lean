import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMoving
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEnvelope

/-! One Fourier packet for each fixed polynomial. Strong translation
differentiation closes on the same family with a single power of l
after removing the carrier frequency. -/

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

open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

private theorem time_carrier_coeff (P : Poly) :
    ∃ R ≥ (1:ℝ), ∀ h, ‖coeff h P‖ ≤ R := by
  refine ⟨max 1 (∑ h ∈ P.support, ‖coeff h P‖),le_max_left ..,?_⟩
  intro h
  by_cases hh : h ∈ P.support
  · exact (Finset.single_le_sum (f := fun i => ‖coeff i P‖)
      (fun _ _ => norm_nonneg _) hh).trans (le_max_right ..)
  rw [MvPolynomial.notMem_support_iff.mp hh,norm_zero]
  exact zero_le_one.trans (le_max_left ..)

private theorem time_carrier_envelope (P : Poly) :
    ∃ g : Env, ∀ x, g x = pilotGrazingEval Z₀ P (fun i => x i) := by
  obtain ⟨R,hR,h⟩ := time_carrier_coeff P
  obtain ⟨_,_,make⟩ := pilotGrazingSchwartz P.totalDegree hR
  have hZ : (Z₀)ᵀ = Z₀ := by simp
  have entries (i j : Axis) : ‖Z₀ i j‖ ≤ R := by
    apply le_trans _ hR
    by_cases hij : i = j <;> simp [Matrix.smul_apply,hij,smul_eq_mul]
  have imag (x : Space3) : (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag Z₀ x := by
    rw [grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  obtain ⟨g,hg,_⟩ := make _ _ hZ entries imag le_rfl h
  exact ⟨g,hg⟩

private theorem time_carrier_profile {l : ℝ} (hl : 0 < l) (y p : Space3) (P : Poly) :
    ∃ f : Env, ∀ x, f x = pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z₀ P) x := by
  obtain ⟨g,hg⟩ := time_carrier_envelope P
  obtain ⟨f,hf,_⟩ := pilotGrazingWave_fourier hl y (l^2 • p) _ _ hg
  exact ⟨f,hf⟩

def flightFrameTimeCarrier (l : ℝ) (y p : Space3) (P : Poly) : FourierLp :=
  if h : 0 < l then
    (faceFlatComplexFourier (time_carrier_profile h y p P).choose).toLp 2 volume
  else 0

theorem flight_frame_time_carrier {l : ℝ} (hl : 0 < l) {y p : Space3} {P : Poly}
    {f : Env} (hf : ∀ x, f x = pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z₀ P) x) :
    flightFrameTimeCarrier l y p P = (faceFlatComplexFourier f).toLp 2 volume := by
  have he : (time_carrier_profile hl y p P).choose = f :=
    SchwartzMap.ext fun x => ((time_carrier_profile hl y p P).choose_spec x).trans (hf x).symm
  rw [flightFrameTimeCarrier,dite_eq_left hl,he]

theorem flight_frame_time_carrier_moment (P : Poly) (N : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3,
      FlightFrameMoment l p N (flightFrameTimeCarrier l y p P) C := by
  obtain ⟨R,hR,h⟩ := time_carrier_coeff P
  obtain ⟨C,hC,bound⟩ := flight_frame_time_envelope N P.totalDegree hR
  refine ⟨C,hC,?_⟩
  intro l hl y p
  obtain ⟨f,hf⟩ := time_carrier_profile (zero_lt_one.trans_le hl) y p P
  obtain ⟨u,hu,hM⟩ := bound hl y p P le_rfl h f hf
  rw [flight_frame_time_carrier (zero_lt_one.trans_le hl) hf,
    show (faceFlatComplexFourier f).toLp 2 volume = u from
      Lp.ext (((faceFlatComplexFourier f).coeFn_toLp 2 volume).trans hu.symm)]
  exact hM

theorem flight_frame_time_carrier_deriv {l : ℝ} (hl : 0 < l) (P : Poly)
    {y : ℝ → Space3} {v : Space3} {s : ℝ} (hy : HasDerivAt y v s) (p : Space3) :
    HasDerivAt (fun t => flightFrameTimeCarrier l (y t) p P)
      ((-Complex.I * (⟪l^2 • p,v⟫_ℝ : ℂ)) • flightFrameTimeCarrier l (y s) p P +
       ∑ i, (-Complex.I * (l:ℂ) * (v i:ℂ)) •
         flightFrameTimeCarrier l (y s) p (pilotGrazingD Z₀ i P)) s := by
  obtain ⟨g,hg⟩ := time_carrier_envelope P
  have hZ : (Z₀)ᵀ = Z₀ := by simp
  have h := flight_frame_time_moving hl hZ hg hy
    (f := fun t => (time_carrier_profile hl (y t) p P).choose)
    (fun t => (time_carrier_profile hl (y t) p P).choose_spec)
    (u := fun i => (time_carrier_profile hl (y s) p (pilotGrazingD Z₀ i P)).choose)
    (fun i => (time_carrier_profile hl (y s) p (pilotGrazingD Z₀ i P)).choose_spec)
  simpa only [flightFrameTimeCarrier,dite_eq_left hl] using h

end QG.Scalar.Fields
