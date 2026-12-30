import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry
open scoped Matrix SchwartzMap ENNReal

open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

set_option autoImplicit false

local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

theorem flight_frame_time_envelope (m n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3, ∀ P : MvPolynomial Axis ℂ,
      P.totalDegree ≤ n → (∀ h, ‖coeff h P‖ ≤ R) →
      ∀ f : 𝓢(Space3, ℂ),
        (∀ z, f z = pilotGrazingWave l y (l^2 • p)
          (pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) P) z) →
        ∃ u : FourierLp, ⇑u =ᵐ[volume] faceFlatComplexFourier f ∧ FlightFrameMoment l p m u C := by
  obtain ⟨S, _, hSchwartz⟩ := pilotGrazingSchwartz n hR
  obtain ⟨C, hC, hOffset⟩ := flight_frame_offset_price S m
  refine ⟨C, hC, ?_⟩
  intro l hl y p P hDegree hCoeff f hf
  let Z := Complex.I • (1 : Matrix Axis Axis ℂ)
  have hSymm : Zᵀ = Z := by simp [Z]
  have hEntry (i j : Axis) : ‖Z i j‖ ≤ R := by
    apply le_trans _ hR
    by_cases hij : i = j <;> simp [Z, Matrix.smul_apply, hij, smul_eq_mul]
  have hImag (x : Space3) : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ grazingGaussianImag Z x := by
    rw [show grazingGaussianImag Z x = ‖x‖ ^ 2 from grazingGaussianImag_initial x]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  obtain ⟨g, hg, hSeminorm⟩ := hSchwartz Z P hSymm hEntry hImag hDegree hCoeff
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨w, hw, hFourier⟩ := pilotGrazingWave_fourier hlPos y (l ^ 2 • p) _ g hg
  have hWave : f = w := by
    ext z
    exact (hf z).trans (hw z).symm
  subst w
  let u : FourierLp := (faceFlatComplexFourier f).toLp 2 volume
  have hu : ⇑u =ᵐ[volume] faceFlatComplexFourier f :=
    (faceFlatComplexFourier f).coeFn_toLp 2 volume
  refine ⟨u, hu, (FlightFrameMoment.coe_iff hu).2 ?_⟩
  rw [funext hFourier]
  exact (hOffset hl y p g hSeminorm).2

end QG.Scalar.Fields
