import QG.Scalar.Fields.Returns.Closing.RareReturnWickStone
import QG.Scalar.Fields.Operators.Lines
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Spectral.SparseDisplacement

/-! Exact tangent action of the centered Wick quadratic on ordinary
displacements and its maximal-graph derivative. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Boson.WickForm

open ScalarModel Recognition QG.Spectral
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

variable {H : Hilbert} (P : WickForm) (S : Sectors H) (B : WhiteBasis)

/-- The velocity of the ordinary Weyl label under the centered quadratic action.
Its configuration part is the Riesz representative of the translated linear
coefficient with the Stone convention of the ordinary displacement. -/
def quadraticVelocity (f : Amp) : Amp :=
  configuration ((P.quadraticPart.translated (shift f)).drift 1)

theorem quadraticVelocity_valid (f : Amp) : Amplitude (P.quadraticVelocity f) :=
  config_valid _

/-- The Weyl phase of the quadratic label velocity is exactly the real
scalar of the translated quadratic. -/
theorem quadraticVelocity_im {f : Amp} (hf : Amplitude f) :
    (pairAmp f (P.quadraticVelocity f)).im = (P.quadraticPart.translated (shift f)).r := by
  let R := P.quadraticPart.translated (shift f)
  let u := R.drift 1
  let q : realFrameSpace := riesz (R.L : realFrameSpace →L[ℝ] ℝ)
  have hq : ⟪q, shift f⟫_ℝ = R.L (shift f) :=
    riesz_apply (R.L : realFrameSpace →L[ℝ] ℝ) (shift f)
  have hu : ⟪u, shift f⟫_ℝ = -R.L (shift f) := by
    change ⟪(-1 : ℝ) • q, shift f⟫_ℝ = _
    exact (real_inner_smul_left q (shift f) (-1)).trans (by rw [hq, neg_one_mul])
  have hR : R.L (shift f) = 2 * R.r := by
    simp [R, translated, quadraticPart]
  change (pairAmp f (configuration u)).im = R.r
  rw [← pair_conj (configuration u) f, Complex.conj_im]
  linarith [shift_inner u hf]

private theorem quadratic_drift_line (f : Amp) (t : ℝ) :
    configuration ((P.quadraticPart.translated (shift f)).drift t) =ᵐ[MeasureTheory.volume]
      t • P.quadraticVelocity f := by
  let R := P.quadraticPart.translated (shift f)
  have he : R.drift t = t • R.drift 1 := by
    simp only [drift, smul_smul, mul_neg, mul_one]
  change configuration (R.drift t) =ᵐ[MeasureTheory.volume] _
  rw [he]
  exact (config_smul t _).trans (EventuallyEq.of_eq (by
    funext k i; simp [quadraticVelocity, R, Complex.real_smul]))

open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

/-- Differentiate the exact covariance on the actual Stone domains.
The translated quadratic therefore has a graph on the displaced input
whose linear term uses the same velocity as the Weyl-label action. -/
theorem quadratic_graph_displacement {f : Amp} (hf : Amplitude f)
    {v y z : H.E} {A : Spectrum H}
    (hA : Stone A (fun t => S.displacement (t • P.quadraticVelocity f)))
    (hy : Graph (P.quadraticPart.stoneSpectrum S B).operator v y)
    (hz : Graph A.operator v z) :
    Graph (P.quadraticPart.stoneSpectrum S B).operator (S.displacement f v)
      (S.displacement f
        (y + z + (P.quadraticPart.translated (shift f)).r • v)) := by
  let Q := P.quadraticPart
  let R := Q.translated (shift f)
  let a := P.quadraticVelocity f
  have hdQ := ((Q.stone_action S B).2 v y).mpr hy
  have hdA := (hA.2 v z).mpr hz
  have hProd := response_moving_clock_deriv (fun t => S.displacement (t • a))
    (fun w => (QG.Scalar.Fields.ordinary_continuous S (P.quadraticVelocity_valid f) w).continuousAt)
    hdQ (by simpa only [Q.action_zero S B] using hdA)
  simp only [zero_smul, S.displacement_zero] at hProd
  have hDisp := ((unitaryOp (S.displacement f)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hProd
  change HasDerivAt (fun t => S.displacement f (S.displacement (t • a) (Q.action S B t v)))
    (S.displacement f (Complex.I • z + Complex.I • y)) 0 at hDisp
  have hPhase : HasDerivAt (fun t => wave t R.r) (Complex.I * (R.r : ℂ)) 0 := by
    simpa only [wave, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      mul_comm] using ((hasDerivAt_id' (0 : ℝ)).mul_const R.r).ofReal_comp.const_mul Complex.I |>.cexp
  have hD := hPhase.smul hDisp
  simp only [wave, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    zero_smul, S.displacement_zero, Q.action_zero S B] at hD
  apply ((Q.stone_action S B).2 _ _).mp
  convert hD using 1
  · funext t
    change Q.action S B t (S.displacement f v) =
      wave t R.r • S.displacement f (S.displacement (t • a) (Q.action S B t v))
    rw [Q.action_translate S B hf, R.action_split, map_smul]
    change wave t R.r • S.displacement f
      (S.displacement (configuration (R.drift t)) (Q.action S B t v)) = _
    rw [S.displacement_congr (config_valid _)
      (QG.Scalar.Fields.line_valid (P.quadraticVelocity_valid f) t) (P.quadratic_drift_line f t)]
  · have he : (R.r : ℝ) • v = (R.r : ℂ) • v := (Complex.coe_smul _ _).symm
    change Complex.I • S.displacement f (y + z + R.r • v) = _
    rw [he]
    simp only [map_add, map_smul, smul_add, smul_smul]
    abel

end QG.Boson.WickForm
