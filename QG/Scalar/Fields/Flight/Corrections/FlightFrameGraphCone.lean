import QG.Scalar.Fields.Flight.Columns.FlightFrameDegree
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphRoots

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flightFrameCone (H : DensityValues) (k : Space3) : ℂ :=
  (((1+H.lapseCorrection)/(flightFrameRoot H)^2 * ‖k‖ -
    ∑ i, H.shift i*k i : ℝ) : ℂ)

theorem flight_frame_graph_cone {c : Constants} (B : StationaryEnergy c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp},
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      FlightFrameDegree I 1
        (fun t x => flightFrameCone (baseDensityValues c (y t) (B.lift (y t)) x))
        (fun k => (‖k‖ : ℂ)) := by
  classical
  have hLapse := flight_frame_graph_coefficient (E := E) B DensityValues.lapseCorrection
    continuous_snd.fst.continuousAt (fieldValueFamily c).lapse
  have hShift (i : Axis) := flight_frame_graph_coefficient (E := E) B (fun H => H.shift i)
    ((continuous_apply i).comp continuous_snd.snd).continuousAt ((fieldValueFamily c).shift i)
  filter_upwards [flight_frame_graph_roots (E := E) B, hLapse, eventually_all.2 hShift]
    with r hRoots hLapseAt hShiftAt
  intro I y hy hySmooth
  let H (t : E) (x : Space3) := baseDensityValues c (y t) (B.lift (y t)) x
  let ψ (t : E) (x : Space3) := flightFrameRoot (H t x)
  have hLapseCoefficient : FlightFrameAtInfinity I (fun t x => 1 + (H t x).lapseCorrection) 1 := by
    refine (hLapseAt hy hySmooth).congr fun t _ => funext fun x => ?_
    change 1 + (H t x).lapseCorrection - 1 = (H t x).lapseCorrection - 0
    simp
  have hInv : FlightFrameAtInfinity I (fun t x => (ψ t x)⁻¹) 1 :=
    (hRoots hy hySmooth).2.1
  have hSpeed : FlightFrameAtInfinity I (fun t x => (1 + (H t x).lapseCorrection) / (ψ t x)^2) 1 := by
    refine (hLapseCoefficient.mul (hInv.mul hInv)).congr ?_ (by norm_num)
    intro t _
    funext x
    dsimp only
    rw [div_eq_mul_inv, ← inv_pow, pow_two]
  have hShiftCoefficient (i : Axis) : FlightFrameAtInfinity I (fun t x => (H t x).shift i) 0 :=
    hShiftAt i hy hySmooth
  have hNormSmooth : ContDiffOn ℝ ∞ (fun k : Space3 => (‖k‖ : ℂ)) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn fun k hk =>
      (contDiffAt_norm ℝ (show k ≠ 0 from hk)).contDiffWithinAt
  have hNormHom : FlightFrameHomogeneous 1 (fun k : Space3 => (‖k‖ : ℂ)) := by
    intro r hr k _
    simp only [norm_smul, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
      Real.rpow_one, Complex.real_smul]
  let axisSymbol (i : Axis) (k : Space3) : ℂ := ((-(k i) : ℝ) : ℂ)
  have hAxisSmooth (i : Axis) : ContDiffOn ℝ ∞ (axisSymbol i) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.neg.contDiffOn)
  have hAxisHom (i : Axis) : FlightFrameHomogeneous 1 (axisSymbol i) := by
    intro r hr k _
    simp only [axisSymbol, PiLp.smul_apply, smul_eq_mul, Real.rpow_one, Complex.real_smul,
      Complex.ofReal_neg, Complex.ofReal_mul, mul_neg]
  have hShiftDegree := FlightFrameDegree.sum Finset.univ fun i _ =>
    FlightFrameDegree.single (hShiftCoefficient i) (hAxisSmooth i) (hAxisHom i)
  refine ((FlightFrameDegree.single hSpeed hNormSmooth hNormHom).add hShiftDegree).congr ?_ ?_
  · intro t ht x k hk
    simp only [flightFrameCone, sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib, H, ψ, axisSymbol]
  · intro k hk
    simp

end QG.Scalar.Fields
