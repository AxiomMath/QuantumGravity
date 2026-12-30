import QG.Scalar.Fields.Returns.Closing.RareReturnWickStone
import QG.Boson.PhaseCalculus
import QG.Cutoffs.Differentiate

/-! Graph identities for the sum, translation and constant part of stationary Wick forms. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} (S : Sectors H) (b : WhiteBasis)

private theorem stationWickStone_pair_action (P Q R : WickForm) (a d : ℝ)
    (hPoly : ∀ n x, R.poly b n x = a * P.poly b n x + d * Q.poly b n x)
    (t : ℝ) (v : H.E) :
    P.action S b (t * a) (Q.action S b (t * d) v) = R.action S b t v := by
  refine tendsto_nhds_unique ((unitary_tendsto_apply (P.tendsto S b (t * a))
    (Q.tendsto S b (t * d) v)).congr ?_) (R.tendsto S b t v)
  intro n
  simp only [WickForm.step, S.cylinder_apply]
  rw [boundedMul _ (bb_comp (waveBB (t * a)) (P.measurable b n))
    (bb_comp (waveBB (t * d)) (Q.measurable b n))]
  congr 2
  funext x
  simp only [Pi.mul_apply, Function.comp_apply, hPoly n x, Recognition.wave,
    ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_mul]
  congr 1
  ring

private theorem stationWickStone_scaled_derivative (P : WickForm) {v y : H.E}
    (h : Graph (P.stoneSpectrum S b).operator v y) (a : ℝ) :
    HasDerivAt (fun t => P.action S b (t * a) v) (a • (Complex.I • y)) 0 := by
  have hLine := ((P.stone_action S b).2 v y).mpr h
  have hTime := (hasDerivAt_id' (0 : ℝ)).mul_const a
  rw [one_mul] at hTime
  exact hLine.scomp_of_eq 0 hTime (by simp)

/-- A real linear combination of two Wick polynomials has the corresponding
Stone graph on the common input domain. -/
theorem stationWickStone_pair (P Q R : WickForm) (a d : ℝ)
    (hPoly : ∀ n x, R.poly b n x = a * P.poly b n x + d * Q.poly b n x)
    {v y z : H.E} (hP : Graph (P.stoneSpectrum S b).operator v y)
    (hQ : Graph (Q.stoneSpectrum S b).operator v z) :
    Graph (R.stoneSpectrum S b).operator v (a • y + d • z) := by
  let U (t : ℝ) := P.action S b (t * a)
  have hZero (w : H.E) : U 0 w = w := by simp only [U, zero_mul, P.action_zero]
  have hU (w : H.E) : Tendsto (fun t => U t w) (𝓝 0) (𝓝 w) := by
    have hc : Continuous (fun t => U t w) :=
      (P.continuous_action S b w).comp (continuous_id.mul continuous_const)
    have hAt : ContinuousAt (fun t => U t w) 0 := hc.continuousAt
    simpa only [hZero] using hAt.tendsto
  have hV := stationWickStone_scaled_derivative S b Q hQ d
  have hLeft : HasDerivAt (fun t => U t (Q.action S b (0 * d) v))
      (a • (Complex.I • y)) 0 := by
    simpa only [zero_mul, Q.action_zero] using stationWickStone_scaled_derivative S b P hP a
  have hProd := QG.Cutoffs.unitaryDerivative U hZero hU hV hLeft
  have hDeriv : d • (Complex.I • z) + a • (Complex.I • y) = Complex.I • (a • y + d • z) := by
    rw [smul_add, smul_comm Complex.I a, smul_comm Complex.I d, add_comm]
  rw [hDeriv] at hProd
  apply ((R.stone_action S b).2 v (a • y + d • z)).mp
  simpa only [U, stationWickStone_pair_action S b P Q R a d hPoly] using hProd

/-- Translating the Wick polynomial pulls its Stone graph back by the
ordinary displacement. -/
theorem stationWickStone_translate (P : WickForm) {g : Amp} (hg : Amplitude g)
    {v y : H.E} (hP : Graph (P.stoneSpectrum S b).operator (S.displacement g v) y) :
    Graph ((P.translated (shift g)).stoneSpectrum S b).operator v ((S.displacement g).symm y) := by
  have h := QG.Cutoffs.fixedDerivative (unitaryOp (S.displacement g).symm)
    (((P.stone_action S b).2 (S.displacement g v) y).mpr hP)
  change HasDerivAt (fun t => (S.displacement g).symm (P.action S b t (S.displacement g v)))
    ((S.displacement g).symm (Complex.I • y)) 0 at h
  apply (((P.translated (shift g)).stone_action S b).2 v ((S.displacement g).symm y)).mp
  simpa only [P.action_translate S b hg, LinearIsometryEquiv.symm_apply_apply, map_smul] using h

/-- A constant Wick polynomial acts by that scalar on every input of its
Stone generator. -/
theorem stationWickStone_scalar (P : WickForm) (r : ℝ)
    (hPoly : ∀ n x, P.poly b n x = r) (v : H.E) :
    Graph (P.stoneSpectrum S b).operator v (r • v) := by
  have hAction (t : ℝ) : P.action S b t v = Recognition.wave t r • v := by
    refine tendsto_nhds_unique (P.tendsto S b t v) (tendsto_const_nhds.congr ?_)
    intro n
    symm
    rw [WickForm.step, S.cylinder_apply,
      show Recognition.wave t ∘ P.poly b n = fun _ => Recognition.wave t r from
        funext fun x => congrArg (Recognition.wave t) (hPoly n x)]
    exact graphUnique (graphBounded _ (bbConst (Recognition.wave t r)) v)
      (graphConst (S.joint b n) v (Recognition.wave t r))
  apply ((P.stone_action S b).2 v (r • v)).mp
  simp only [hAction]
  have h := (((((hasDerivAt_id' (0 : ℝ)).mul_const r).ofReal_comp).const_mul Complex.I).cexp).smul_const v
  change HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ↑(t * r)) • v)
    (Complex.I • r • v) 0
  rw [← Complex.coe_smul, ← mul_smul]
  convert h using 1
  simp

end QG.Scalar.Measurements.Stations
