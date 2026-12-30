import QG.Scalar.Measurements.Area.Exterior.Generators
import QG.Scalar.Measurements.Area.Exterior.Legs
import QG.Scalar.Measurements.Area.Exterior.ScreenPairs
import QG.Scalar.Measurements.Area.LowBlock.PairWeight

/-! The two species of the unit-scale shell profile in generator and
marked momentum coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson QG.Boson.TensorTests
open QG.Boson.Removal QG.Scalar.Barriers QG.Scalar.Measurements.Area.LowBlock
open scoped Topology

namespace QG.Scalar.Measurements.Area.Exterior

def shellScreen (j : ModeIndex) (i : Component) (k x : Space3) : ℂ :=
  match i with
  | .inr _ => (tensorQuadratic j k x : ℂ)
  | .inl (a,b) =>
    let y := -k-x
    ((angularFiber modes j (‖k‖⁻¹ • k) sc * ‖y‖^4 : ℝ) : ℂ) *
      ∑ q : Axis, ∑ l : Axis, ((x q * x l : ℝ) : ℂ) * screenCoordinate (tt a b) y (tt q l)

def shellProfile (j : ModeIndex) (s : ℕ) (i : Component) {d : ℕ}
    (m n : CartIndex d) (p : MomentumPair) : ℂ :=
  let (k,x) := p
  ((pairWeight k x * (‖k‖^s / ‖k‖) : ℝ) : ℂ) * (Complex.I * whiteSlotAxis j) *
    fourierMonomial m x * fourierMonomial n (-k-x) * shellScreen j i k x

open private plane momentumSquare momentumSquare_ne tensorCoeff
  from QG.Boson.TensorTests.Screen

private theorem shellAngular_continuousAt (j : ModeIndex) (i : Component)
    {k : Space3} (hk : k ≠ 0) :
    ContinuousAt (fun q => angularFiber modes j (‖q‖⁻¹ • q) i) k := by
  have hDir : ContinuousOn (fun q : Space3 => ‖q‖⁻¹ • q) {q | q ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun q hq => norm_ne_zero_iff.mpr hq).smul continuousOn_id
  have hAng : ContinuousOn (fun q => angularFiber modes j (‖q‖⁻¹ • q) i) {q | q ≠ 0} :=
    (QG.Scalar.Evaporation.angularFiber_continuousOn modes j i).comp hDir fun q hq =>
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hq)) hq
  have hOpen : IsOpen {q : Space3 | q ≠ 0} := isOpen_compl_singleton
  exact hAng.continuousAt (hOpen.mem_nhds hk)

private theorem shellScreenCoordinate_continuousAt (a b i l : Axis)
    {y : Space3} (hy : y ≠ 0) :
    ContinuousAt (fun q => screenCoordinate (tt a b) q (tt i l)) y := by
  have hcoord (v : Axis) : Continuous (fun q : Space3 => q v) := PiLp.continuous_apply 2 _ v
  have hSquare : Continuous momentumSquare := by unfold momentumSquare; fun_prop
  have hPlane (a b : Axis) : ContinuousAt (fun q => plane q a b) y :=
    continuousAt_const.sub ((hcoord b).continuousAt.mul
      ((hcoord a).continuousAt.div hSquare.continuousAt (momentumSquare_ne hy)))
  have hTensor : ContinuousAt (fun q => (tensorCoeff q a b i l : ℂ)) y := by
    unfold tensorCoeff
    fun_prop
  refine hTensor.congr ?_
  filter_upwards [(isOpen_compl_singleton (x := 0)).mem_nhds hy] with q hq
  simp [screenCoordinate, tt, show q ≠ 0 from hq]

private theorem shellProfile_zero_of_weight {j : ModeIndex} {s : ℕ} {i : Component} {d : ℕ}
    {m n : CartIndex d} {p : MomentumPair} (h : pairWeight p.1 p.2 = 0) :
    shellProfile j s i m n p = 0 := by
  simp [shellProfile, h]

private theorem shellProfile_continuous (j : ModeIndex) (s : ℕ) (i : Component) {d : ℕ}
    (m n : CartIndex d) : Continuous (shellProfile j s i m n) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let y : MomentumPair → Space3 := fun q => -q.1-q.2
  have hy : Continuous y := continuous_fst.neg.sub continuous_snd
  by_cases hk : p.1 = 0
  · have h : ∀ᶠ q in 𝓝 p, ‖q.1‖ < (1/4 : ℝ) :=
      ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const)
        (by simp [hk])
    refine (show ContinuousAt (fun _ : MomentumPair => (0 : ℂ)) p from continuousAt_const).congr ?_
    filter_upwards [h] with q hq
    exact (shellProfile_zero_of_weight (pairWeight_eq_zero_of_not_bandCore_left
      (fun hc => (not_le_of_gt hq) hc.1))).symm
  by_cases ht : y p = 0
  · have h : ∀ᶠ q in 𝓝 p, ‖y q‖ < (3/7 : ℝ) :=
      ((continuous_norm.comp hy).continuousAt.eventually_lt continuousAt_const) (by simp [ht])
    refine (show ContinuousAt (fun _ : MomentumPair => (0 : ℂ)) p from continuousAt_const).congr ?_
    filter_upwards [h] with q hq
    have hw : secondWindow (y q) = 0 := by
      by_contra hw
      exact (not_le_of_gt (secondWindow_ring hw).1) hq.le
    exact (shellProfile_zero_of_weight (by simp [pairWeight, show -q.1-q.2 = y q from rfl, hw])).symm
  have hOrd : ContinuousAt (fun q : MomentumPair => ‖q.1‖^s / ‖q.1‖) p :=
    ((continuous_norm.comp continuous_fst).continuousAt.pow s).div
      (continuous_norm.comp continuous_fst).continuousAt (norm_ne_zero_iff.mpr hk)
  have hx (a : Axis) : Continuous (fun q : MomentumPair => q.2 a) :=
    (PiLp.continuous_apply 2 _ a).comp continuous_snd
  have hAng (a : Component) :
      ContinuousAt (fun q : MomentumPair => angularFiber modes j (‖q.1‖⁻¹ • q.1) a) p :=
    (shellAngular_continuousAt j a hk).comp continuous_fst.continuousAt
  have hScreen : ContinuousAt (fun q : MomentumPair => shellScreen j i q.1 q.2) p := by
    rcases i with ⟨a,b⟩ | ⟨⟩
    · have hCoord (q l : Axis) : ContinuousAt
          (fun p : MomentumPair => screenCoordinate (tt a b) (y p) (tt q l)) p :=
        (shellScreenCoordinate_continuousAt a b q l ht).comp hy.continuousAt
      change ContinuousAt (fun p : MomentumPair =>
        ((angularFiber modes j (‖p.1‖⁻¹ • p.1) sc * ‖y p‖^4 : ℝ) : ℂ) *
          ∑ q : Axis, ∑ l : Axis, ((p.2 q * p.2 l : ℝ) : ℂ) *
            screenCoordinate (tt a b) (y p) (tt q l)) p
      fun_prop
    · change ContinuousAt (fun q : MomentumPair => (tensorQuadratic j q.1 q.2 : ℂ)) p
      unfold tensorQuadratic
      fun_prop
  exact ((((Complex.continuous_ofReal.continuousAt.comp
    (pairWeight_continuous.continuousAt.mul hOrd)).mul continuousAt_const).mul
    ((fourierMonomial_continuous m).comp continuous_snd).continuousAt).mul
    ((fourierMonomial_continuous n).comp hy).continuousAt).mul hScreen

theorem shellProfile_integrable (j : ModeIndex) (s : ℕ) (i : Component) {d : ℕ}
    (m n : CartIndex d) : Integrable (shellProfile j s i m n) := by
  apply (shellProfile_continuous j s i m n).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Space3) 2).prod (isCompact_closedBall (0 : Space3) 2))
  intro p hp
  have hw : pairWeight p.1 p.2 ≠ 0 :=
    fun h => (Function.mem_support.mp hp) (shellProfile_zero_of_weight h)
  obtain ⟨h₁,h₂⟩ := bandCore_of_pairWeight_ne_zero hw
  simpa [Metric.mem_closedBall, dist_zero_right] using And.intro h₁.2 h₂.2

end QG.Scalar.Measurements.Area.Exterior
