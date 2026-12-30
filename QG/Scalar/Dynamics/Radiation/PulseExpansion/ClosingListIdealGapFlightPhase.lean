import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGapPlane
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Signed-time integration of the uncut ordered physical vertex. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The ordered physical vertex paired with the two daughters and one parent. -/
def pulseGapVertex (c : Constants) (f : Amp) (z : Space3 × Space3) : ℂ :=
  ∑ b : Spins 2, conj (f z.1 (b 0) * f z.2 (b 1)) * ∑ j : Component,
    relativeEntry_wickShell_physicalVertex c (b 0) (b 1) j (wickVertexPlane z) *
      f (z.1 + z.2) j

def pulseGapFlight (c : Constants) (T : ℝ) (f : Amp) (z : Space3 × Space3) : ℂ :=
  ∫ s in 0..T, pulseGapVertex c (freeFlight s f) z

private theorem pulseGapDensity_div (c : Constants) (f : Amp) (z : Space3 × Space3) :
    pulseGapDensity c f z = pulseGapVertex c f z / (rareSplitGap z : ℂ) := by
  simp only [pulseGapDensity, pulseGapVertex, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The total phase of the two conjugated daughters and one parent is the
positive splitting-gap phase. -/
theorem pulseGapVertex_freeFlight (c : Constants) (s : ℝ) (f : Amp) (z : Space3 × Space3) :
    pulseGapVertex c (freeFlight s f) z =
      Complex.exp ((s : ℂ) * (Complex.I * rareSplitGap z)) * pulseGapVertex c f z := by
  have hPhase :
      conj (Complex.exp (-Complex.I * (s * ‖z.1‖ : ℝ))) *
        conj (Complex.exp (-Complex.I * (s * ‖z.2‖ : ℝ))) *
        Complex.exp (-Complex.I * (s * ‖z.1+z.2‖ : ℝ)) =
      Complex.exp ((s : ℂ) * (Complex.I * rareSplitGap z)) := by
    simp only [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [rareSplitGap, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  simp only [pulseGapVertex, freeFlight, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hPhase]
  ring

/-- Integrating the vertex over a signed free flight removes the gap
denominator in the difference of the two endpoint densities. -/
theorem pulseGapFlight_density (c : Constants) (T : ℝ) (f : Amp) (z : Space3 × Space3)
    (hz : rareSplitGap z ≠ 0) :
    Complex.I * (pulseGapDensity c f z - pulseGapDensity c (freeFlight T f) z) =
      pulseGapFlight c T f z := by
  let d : ℂ := rareSplitGap z
  let A := pulseGapVertex c f z
  let p (s : ℝ) := Complex.exp ((s : ℂ) * (Complex.I * d))
  let F (s : ℝ) := -Complex.I * (p s * A / d)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hDer (s : ℝ) : HasDerivAt F (p s * A) s := by
    have hp : HasDerivAt p (p s * (Complex.I * d)) s := by
      simpa only [p, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (Complex.I * d)).cexp
    refine ((hp.mul_const A).div_const d).const_mul (-Complex.I) |>.congr_deriv ?_
    field_simp [hd]
    linear_combination -(p s * A) * Complex.I_sq
  have hp : Continuous p :=
    (Complex.continuous_ofReal.mul continuous_const).cexp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDer s)
    ((hp.mul continuous_const).intervalIntegrable 0 T)
  rw [pulseGapFlight, show (fun s => pulseGapVertex c (freeFlight s f) z) =
    (fun s => p s * A) from funext fun s => pulseGapVertex_freeFlight c s f z, hFTC,
    pulseGapDensity_div, pulseGapDensity_div, pulseGapVertex_freeFlight]
  change Complex.I * (A/d - p T * A/d) = F T - F 0
  have hp₀ : p 0 = 1 := by simp [p]
  simp only [F, hp₀, one_mul]
  ring

end QG.Scalar.Dynamics.Radiation
