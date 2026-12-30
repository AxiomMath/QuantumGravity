import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowOperator
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMark
import QG.Boson.White

/-! Polarized position coefficients for the two pairs and the cubic. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering Boson.TensorTests
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier

/-- Each cubic slot is a branch of the real commuting projection. An output
slot uses the reflected conjugate, at the same incident frequency norm. -/
def responseCalibrationCommutingBranch (out : Bool) (f : Amp) : Amp :=
  if out then (Complex.I / (Real.sqrt 2 : ℂ)) • realMate (rotateScalar f)
  else (-Complex.I / (Real.sqrt 2 : ℂ)) • rotateScalar f

/-- The branches sum to the commuting projection when applying the primitive to energy,
rather than amplitude, coordinates. -/
theorem responseCalibration_commutingBranch_sum (f : Amp) :
    responseCalibrationCommutingBranch false f + responseCalibrationCommutingBranch true f =
      ((Real.sqrt 2 : ℂ)⁻¹) • shiftAmp f := by
  funext p a
  simp only [responseCalibrationCommutingBranch, Bool.false_eq_true, ite_false, ite_true,
    shiftAmp, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem responseCalibration_commutingBranch_smul (o : Bool) (z : ℂ) (f : Amp) :
    responseCalibrationCommutingBranch o (z • f) =
      (if o then conj z else z) • responseCalibrationCommutingBranch o f := by
  funext p a
  cases o <;> by_cases h : a = sc <;>
    simp [responseCalibrationCommutingBranch, rotateScalar, undoScalar, signAmp, realMate, h,
      Pi.smul_apply, smul_eq_mul] <;> ring

private theorem commutingBranch_real_smul (o : Bool) (z : ℝ) (f : Amp) :
    responseCalibrationCommutingBranch o ((z : ℂ) • f) =
      (z : ℂ) • responseCalibrationCommutingBranch o f := by
  rw [responseCalibration_commutingBranch_smul, Complex.conj_ofReal, ite_self]

private theorem cubicValue_smul (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (x y z : ℂ) (f g h : Amp) :
    responseCalibrationCubicValue c j ρ μ s (x • f) (y • g) (z • h) =
      (x * y * z) * responseCalibrationCubicValue c j ρ μ s f g h := by
  unfold responseCalibrationCubicValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [spinTriple, Pi.smul_apply, smul_eq_mul]
  ring

/-- The outside column in the unitary Fourier convention and on the
annulus and stage band chosen for the outside pair. -/
def responseCalibrationOutsideColumn (c : Constants) (r a : ℝ) (B : Set Space3)
    (mark : Option Bool) (b q : Space3) : ℂ :=
  (fourierNormalization : ℂ) * cis ⟪q,b⟫_ℝ *
    (responseCalibrationOutsideWeight c.hbar a r B q : ℂ) *
    (responseCalibrationOutsideMark c a mark q : ℂ)

theorem responseCalibration_outsideColumn_mark (c : Constants) (r a : ℝ) (B : Set Space3)
    (mark : Option Bool) (b q : Space3) :
    responseCalibrationOutsideColumn c r a B mark b q =
      responseCalibrationOutsideColumn c r a B none b q *
        (responseCalibrationEnergyMark c mark q : ℂ) := by
  by_cases hq : q ∈ responseCalibrationOutsideAnnulus a
  · simp [responseCalibrationOutsideColumn, responseCalibrationOutsideMark, hq,
      responseCalibrationEnergyMark]
  · have hzero : responseCalibrationOutsideWeight c.hbar a r B q = 0 :=
      indicator_of_notMem (fun h => hq h.1) _
    simp [responseCalibrationOutsideColumn, hzero]

/-- The integral kernel of the screened divided incidence at a fixed centre.
For a pair output, the outer taper supplies the square-root factor for that
half of the localized quadratic pair. -/
def responseCalibrationLocalColumn (c : Constants) (g : Space3 → ℝ) (r s : ℝ)
    (pair : Bool) (mark : Option Bool) (b : Space3) (d : Component) (q : Space3) : Amp :=
  fun p a => ((if pair then responseCalibrationPairTaper s p else responseCalibrationChi s p : ℝ) : ℂ) *
    screenCoordinate d p a * trialWindowKernel g b p q *
    ((responseCalibrationChi s q * responseCalibrationIncident c s r mark q : ℝ) : ℂ)

theorem responseCalibration_localColumn_mark (c : Constants) (g : Space3 → ℝ) (r s : ℝ)
    (pair : Bool) (mark : Option Bool) (b : Space3) (d : Component) (q : Space3) :
    responseCalibrationLocalColumn c g r s pair mark b d q =
      (responseCalibrationEnergyMark c mark q : ℂ) •
        responseCalibrationLocalColumn c g r s pair none b d q := by
  funext p a
  by_cases hq : ‖q‖ ∈ Ico s (2*s)
  · simp only [responseCalibrationLocalColumn, responseCalibrationIncident, mem_preimage,
      hq, indicator_of_mem, responseCalibrationChi, responseCalibrationEnergyMark, mul_one,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  · simp [responseCalibrationLocalColumn, responseCalibrationIncident, hq]

/-- Read the five localized legs in their measured order, with the first
member of the pair outgoing and the second incoming. -/
def responseCalibrationMiddleMode {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (u : Removal.Modes (1+l)) (v : Removal.Modes (1+k)) (i : Fin 5) : Space3 × Component :=
  Sum.elim (fun j => (u.1 (Fin.natAdd 1 j), u.2 (Fin.natAdd 1 j)))
    (fun j => (v.1 (Fin.natAdd 1 j), v.2 (Fin.natAdd 1 j))) (ω.symm i)

/-- Explicit Cartesian position coefficient for one polarization of the
seven-leg calibration. At each position it is the outside Fourier pair,
the localized inside pair and the primitive on three commuting branches.
The orientation is read from the original occupation's slot map. -/
def responseCalibrationPolarizedPositionKernel (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (g : Space3 → ℝ) (r a t : ℝ) (B : Set Space3) (s : Fin 3 → ℝ) {k l : ℕ}
    (ω : Fin l ⊕ Fin k ≃ Fin 5) (mark : ResponseCalibrationSevenSlots → Option Bool) :
    ResponseCalibrationPositionKernel k l := fun b u v =>
  let f (i : Fin 5) := responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s i)
    (decide (i.val < 2)) (mark (.inr i)) b (responseCalibrationMiddleMode ω u v i).2
    (responseCalibrationMiddleMode ω u v i).1
  let y (i : Fin 5) := responseCalibrationCommutingBranch (responseCalibrationRowSigns ω (.inr i)) (f i)
  (if u.2 0 = v.2 0 then
      conj (responseCalibrationOutsideColumn c r a B (mark (.inl 0)) b (u.1 0)) *
        responseCalibrationOutsideColumn c r a B (mark (.inl 1)) b (v.1 0)
    else 0) * pairAmp (f 0) (f 1) * responseCalibrationCubicValue c j ρ μ s (y 2) (y 3) (y 4)

/-- All real incident multipliers can be read directly on the momentum
row, including those inside the conjugate branches. -/
theorem responseCalibration_polarizedPositionKernel_mark
    (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (r a t : ℝ)
    (B : Set Space3) (s : Fin 3 → ℝ) {k l m : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (mark : ResponseCalibrationSevenSlots → Option Bool) (b : Space3)
    (p : ResponseCalibrationRowModes k l m) :
    responseCalibrationPolarizedPositionKernel c j ρ μ g r a t B s ω mark b p.1.1 p.1.2 =
      responseCalibrationPolarizedPositionKernel c j ρ μ g r a t B s ω (fun _ => none) b p.1.1 p.1.2 *
        ∏ i : ResponseCalibrationSevenSlots, (responseCalibrationEnergyMark c (mark i)
          (responseCalibrationRowMomentums ω p i) : ℂ) := by
  let q (i : Fin 5) := (responseCalibrationMiddleMode ω p.1.1 p.1.2 i).1
  let f (mark : ResponseCalibrationSevenSlots → Option Bool) (i : Fin 5) :=
    responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s i)
      (decide (i.val < 2)) (mark (.inr i)) b (responseCalibrationMiddleMode ω p.1.1 p.1.2 i).2 (q i)
  let y (mark : ResponseCalibrationSevenSlots → Option Bool) (i : Fin 5) :=
    responseCalibrationCommutingBranch (responseCalibrationRowSigns ω (.inr i)) (f mark i)
  let E (i : ResponseCalibrationSevenSlots) : ℝ :=
    responseCalibrationEnergyMark c (mark i) (responseCalibrationRowMomentums ω p i)
  have hq (i : Fin 5) : q i = responseCalibrationRowMomentums ω p (.inr i) := by
    dsimp only [q, responseCalibrationMiddleMode, responseCalibrationRowMomentums]
    cases ω.symm i <;> rfl
  have hf (i : Fin 5) : f mark i = (E (.inr i) : ℂ) • f (fun _ => none) i := by
    dsimp only [f, E]
    rw [responseCalibration_localColumn_mark c g r _ _ (mark (.inr i)), hq i]
  have hy (i : Fin 5) : y mark i = (E (.inr i) : ℂ) • y (fun _ => none) i := by
    dsimp only [y]
    rw [hf i, commutingBranch_real_smul]
  by_cases h : p.1.1.2 0 = p.1.2.2 0
  · simp only [responseCalibrationPolarizedPositionKernel, h, ite_true]
    change conj (responseCalibrationOutsideColumn c r a B (mark (.inl 0)) b (p.1.1.1 0)) *
      responseCalibrationOutsideColumn c r a B (mark (.inl 1)) b (p.1.2.1 0) *
      pairAmp (f mark 0) (f mark 1) * responseCalibrationCubicValue c j ρ μ s (y mark 2) (y mark 3) (y mark 4) =
      conj (responseCalibrationOutsideColumn c r a B none b (p.1.1.1 0)) *
      responseCalibrationOutsideColumn c r a B none b (p.1.2.1 0) *
      pairAmp (f (fun _ => none) 0) (f (fun _ => none) 1) *
      responseCalibrationCubicValue c j ρ μ s (y (fun _ => none) 2) (y (fun _ => none) 3) (y (fun _ => none) 4) *
      ∏ i : ResponseCalibrationSevenSlots, (E i : ℂ)
    rw [responseCalibration_outsideColumn_mark c r a B (mark (.inl 0)),
      responseCalibration_outsideColumn_mark c r a B (mark (.inl 1)), hf 0, hf 1, hy 2, hy 3, hy 4,
      pair_smul_left, pair_smul_right, cubicValue_smul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_five]
    have h₀ : E (.inl 0) = responseCalibrationEnergyMark c (mark (.inl 0)) (p.1.1.1 0) := rfl
    have h₁ : E (.inl 1) = responseCalibrationEnergyMark c (mark (.inl 1)) (p.1.2.1 0) := rfl
    rw [h₀, h₁]
    ring
  · simp [responseCalibrationPolarizedPositionKernel, h]

end QG.Scalar.Fields
