import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapTensor
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSignedModes
import QG.Scalar.Fields.Returns.Gap.RareReturnBareProjection

/-! Screen the mixed rows against their tensor fibre and keep the sign
of the two creation momenta. -/

noncomputable section
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Boson.TensorTests Fields
open private pulseScalarIncident pulseTensorIncident from QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapTensor
open private screen_sum_left from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private tensorSplitMomenta tensorSplitNormalization tensorSplitRadialFactor
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private wickVertexWeight wickVertexInput from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexChart
open private wickVertexMixedNorm wickVertexScalarContraction wickVertexScalarIncident
  wickVertexTensorIncident wickVertexPlane_amp wickVertexPlane_gap wickVertexPlane_perimeter
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical
open private tensorTest from QG.Scalar.Fields.Returns.Gap.RareReturnBareProjection

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private theorem pulse_screen_tensorTest (k x y : Space3) (hk : k ≠ 0) {u : Fibre} (hu : Screen k u) :
    (∑ ij : Axis × Axis, u (tt ij.1 ij.2) * ∑ i, ∑ j,
      ((x i * y j : ℝ) : ℂ) * screenCoordinate (tt ij.1 ij.2) k (tt i j)) =
      tensorTest u x y := by
  have hh (i j : Axis) : (∑ ij : Axis × Axis, u (tt ij.1 ij.2) *
      screenCoordinate (tt ij.1 ij.2) k (tt i j)) = u (tt i j) := by
    simpa [Fintype.sum_sum_type,tt,screenCoordinate] using screen_sum_left hk hu (tt i j)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_left_comm (u _) ((x i * y j : ℝ) : ℂ), ← Finset.mul_sum, hh, mul_comm]

private theorem pulseFactor_plane (c : Constants) (p : Space3 × Space3) :
    pulseModeFactor c (tensorSplitMomenta p) =
      ((c.kappa * (2 * Real.pi)^(-3/2 : ℝ) * Real.sqrt (c.hbar/2)^3 /
        Real.sqrt (‖p.1‖ * ‖p.2‖ * ‖p.1+p.2‖) : ℝ) : ℂ) := by
  rw [Real.sqrt_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),Real.sqrt_mul (norm_nonneg _)]
  simp [pulseModeFactor,pulseAngular,pulseLegScale,tensorSplitMomenta,Fin.prod_univ_three]
  ring

theorem pulseFactor_tensor (c : Constants) (p : Space3 × Space3) :
    let k := tensorSplitMomenta p
    (c.hbar : ℂ) * ((tensorSplitNormalization c * tensorSplitRadialFactor p : ℝ) : ℂ) =
      pulseModeFactor c k * (momentumRadius k : ℂ)^2 / 12 := by
  intro k
  rw [pulseFactor_plane]
  have hh := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  simp only [tensorSplitNormalization,tensorSplitRadialFactor,k,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp [hh]

private theorem pulseFactor_mixed (c : Constants) (p : Space3 × Space3) :
    ((∏ j, wickVertexWeight (wickVertexMomenta (wickVertexPlane p) j) : ℝ) : ℂ) *
      ((c.hbar * wickVertexMixedNorm c : ℝ) : ℂ) = -pulseModeFactor c (tensorSplitMomenta p) := by
  have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [pulseFactor_plane,wickVertexPlane_amp,← Complex.ofReal_mul,← Complex.ofReal_neg]
  apply congrArg Complex.ofReal
  rw [wickVertexMixedNorm,show (-3/2:ℝ) = -(3/2) by ring,Real.rpow_neg (by positivity),
    htwo,Real.sqrt_div c.quantum.le, div_pow, pow_succ (Real.sqrt c.hbar),Real.sq_sqrt c.quantum.le]
  ring

theorem pulseScalarIncident_pair (c : Constants) (p : Space3 × Space3) (h₀ : p.1 ≠ 0)
    {u : Fibre} (hu : Screen p.1 u) (v w : Fibre) :
    let k := tensorSplitMomenta p
    pulseScalarIncident c p u v w =
      -pulseModeFactor c k * (1 - ((rareSplitGap p / momentumRadius k : ℝ) : ℂ)) *
      (tensorTest u p.2 (p.1+p.2) * v sc * w sc) := by
  intro k
  let A := wickVertexInput (wickVertexPlane p)
  have h : (∑ ij : Axis × Axis, u (tt ij.1 ij.2) *
      wickVertexScalarContraction A 0 1 2 ij.1 ij.2) = tensorTest u p.2 (p.1+p.2) :=
    pulse_screen_tensorTest p.1 p.2 (p.1+p.2) h₀ hu
  rw [← h,← pulseFactor_mixed]
  simp only [pulseScalarIncident,relativeEntry_wickShell_physicalVertex,relativeEntry_wickShell_vertex,
    tt,sc,wickVertexPhysicalNumerator,wickVertexScalarIncident,wickVertexPlane_perimeter,
    wickVertexPlane_gap,A,k,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  ring

theorem pulseTensorIncident_pair (c : Constants) (p : Space3 × Space3) (h₂ : p.1+p.2 ≠ 0)
    (u v : Fibre) {w : Fibre} (hw : Screen (p.1+p.2) w) :
    let k := tensorSplitMomenta p
    pulseTensorIncident c p u v w =
      pulseModeFactor c k / 2 * (1 + ((rareSplitGap p / momentumRadius k : ℝ) : ℂ)) *
      (tensorTest w p.1 p.2 * u sc * v sc) := by
  intro k
  let A := wickVertexInput (wickVertexPlane p)
  have h : (∑ ij : Axis × Axis, w (tt ij.1 ij.2) *
      wickVertexScalarContraction A 2 0 1 ij.1 ij.2) = tensorTest w p.1 p.2 :=
    pulse_screen_tensorTest (p.1+p.2) p.1 p.2 h₂ hw
  rw [← h,← neg_eq_iff_eq_neg.mpr (pulseFactor_mixed c p)]
  simp only [pulseTensorIncident,relativeEntry_wickShell_physicalVertex,relativeEntry_wickShell_vertex,
    tt,sc,wickVertexPhysicalNumerator,wickVertexTensorIncident,wickVertexPlane_perimeter,
    wickVertexPlane_gap,A,k,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_ofNat,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  ring

end QG.Scalar.Dynamics.Radiation
