import QG.Scalar.Fields.Probes.Moments.ResponseWeightedKernel

/-! Transport of the weighted plane norm through the installed quadratic
real part, leg reflections, and fixed-spin lifts. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open QG.Boson ScalarModel Removal
open private realPlane_memLp realPlane_square_le from QG.Boson.Removal.Pair.Plane
open private castModes spinLift spinSet momenta from QG.Boson.Removal.Pair.Lift

private theorem response_realPlane_comm (L : MomentumPair → ℂ) :
    responseWeightedPlane (realPlane L) = realPlane (responseWeightedPlane L) := by
  funext p
  simp only [responseWeightedPlane, realPlane, map_mul, Complex.conj_ofReal, reflectPair_apply,
    norm_reflectLeg]
  ring

/-- The product of one inverse momentum weight for each mode in a split. -/
def responseModeWeight {n : ℕ} (x : Modes n) : ℝ :=
  ∏ j, ‖x.1 j‖ ^ (-23 / 30 : ℝ)

/-- Multiply the kernel by the inverse momentum weights of all active modes. -/
def responseWeightedModes {d e : ℕ} (K : Modes d × Modes e → ℂ) (p : Modes d × Modes e) : ℂ :=
  K p * (responseModeWeight p.1 : ℂ) * (responseModeWeight p.2 : ℂ)

private theorem responseModeWeight_castModes {n k : ℕ} (h : n = k) (x : Modes n) :
    responseModeWeight (castModes h x) = responseModeWeight x := by
  subst k
  rfl

private theorem responseModeWeight_pairJoin {d e : ℕ} (h : d + e = 2) (p : Modes d × Modes e) :
    responseModeWeight (pairJoin h p) = responseModeWeight p.1 * responseModeWeight p.2 := by
  change responseModeWeight (castModes h (joinEquiv d e p)) = _
  rw [responseModeWeight_castModes, joinEquiv_apply]
  simp only [responseModeWeight, join, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Attaching the weights before the spin lift gives exactly the modewise
    weighted kernel. This covers both equal and unequal bidegrees. -/
theorem responseWeightedModes_pairLift {d e : ℕ} (h : d + e = 2) (a b : Component)
    (L : MomentumPair → ℂ) :
    responseWeightedModes (pairLift h a b L) = pairLift h a b (responseWeightedPlane L) := by
  funext p
  let x := pairJoin h p
  change spinLift a b L x * (responseModeWeight p.1 : ℂ) * (responseModeWeight p.2 : ℂ) =
    spinLift a b (responseWeightedPlane L) x
  rw [mul_assoc, ← Complex.ofReal_mul, ← responseModeWeight_pairJoin h p]
  change spinLift a b L x * (responseModeWeight x : ℂ) = _
  have hw : responseModeWeight x =
      ‖(momenta x.1).1‖ ^ (-23 / 30 : ℝ) * ‖(momenta x.1).2‖ ^ (-23 / 30 : ℝ) := by
    simp only [responseModeWeight, Fin.prod_univ_two]
    rfl
  rw [hw]
  unfold spinLift
  by_cases hx : x ∈ spinSet a b
  · simp only [Set.indicator_of_mem hx, responseWeightedPlane, Complex.ofReal_mul, mul_assoc]
  · simp only [Set.indicator_of_notMem hx, zero_mul]

/-- The inverse weights on the exact real and reflected spin-pair kernels
    preserve the bound on every two-leg split, with the existing mode measure. -/
theorem response_weighted_pairLift {d e : ℕ} (h : d + e = 2) (r s : Bool) (a b : Component)
    {L : MomentumPair → ℂ} (hL : MemLp (responseWeightedPlane L) 2 volume) :
    let P := fun p => realPlane L (reflectPair r s p) * legPhase r a * legPhase s b
    let K := responseWeightedModes (pairLift h a b P)
    MemLp K 2 ((dm d).prod (dm e)) ∧
      (∫ p, ‖K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ ∫ p, ‖responseWeightedPlane L p‖ ^ 2 := by
  dsimp only
  rw [responseWeightedModes_pairLift]
  have hphase : responseWeightedPlane (fun p => realPlane L (reflectPair r s p) * legPhase r a * legPhase s b) =
      fun p => realPlane (responseWeightedPlane L) (reflectPair r s p) * legPhase r a * legPhase s b := by
    funext p
    rw [← response_realPlane_comm]
    simp only [responseWeightedPlane, reflectPair_apply, norm_reflectLeg]
    ring
  rw [hphase]
  refine ⟨pairLift_memLp h a b (((realPlane_memLp hL).comp_measurePreserving
    (reflectPair_preserving r s)).mul_const _ |>.mul_const _), ?_⟩
  rw [pairLift_normSq]
  simp only [norm_mul, norm_legPhase, mul_one]
  rw [(reflectPair_preserving r s).integral_comp' (fun p => ‖realPlane (responseWeightedPlane L) p‖ ^ 2)]
  exact realPlane_square_le hL

end QG.Scalar.Fields
