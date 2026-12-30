import QG.Scalar.Fields.Newton.Angular.HighDirectionalHeight
import QG.Scalar.Fields.Newton.Angular.HighDirectionalTuple
import QG.Scalar.Fields.Newton.Activation.NewtonGateColumn
import QG.Scalar.Fields.Newton.Readings.NewtonReadSmooth

/-! Directional prices for the measured ordered symbols and the stage slack gate. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

/-- The three height-independent symbols have a common fixed price on
tuples of readings with a fixed directional jet bound. -/
theorem high_directional_ordered_fixed (k : ℕ) (a : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {u : P} {T : P →L[ℝ] ↥freeSpace} {d : ℝ} {f : Fin 5 → ↥freeSpace → ℝ},
      (∀ i, HighDirectionalJets k u T d (f i) B) →
      let z y := newtonOrderedPoint (fun i => f i y)
      HighDirectionalJets k u T d (fun y => trialOrderedSineSymbol a (z y)) C ∧
      HighDirectionalJets k u T d (fun y => trialOrderedCosineSymbol a (z y)) C ∧
      HighDirectionalJets k u T d (fun y => trialOrderedSubtractionSymbol a (z y)) C := by
  obtain ⟨CS, hCS, hSine⟩ := high_directional_compact k B hB (newton_ordered_sine_smooth a)
  obtain ⟨CK, hCK, hCosine⟩ := high_directional_compact k B hB (newton_ordered_cosine_smooth a)
  obtain ⟨CR, hCR, hReserve⟩ := high_directional_compact k B hB (newton_ordered_subtraction_smooth a)
  refine ⟨CS + CK + CR, by positivity, ?_⟩
  intro P _ _ u T d f hf
  exact ⟨(hSine hf).mono (by linarith only [hCK, hCR]),
    (hCosine hf).mono (by linarith only [hCS, hCR]),
    (hReserve hf).mono (by linarith only [hCS, hCK])⟩

/-- The selected slack polynomial and the two measured gate factors
have a polynomial height price over the original parameter map and weak slots. -/
theorem high_directional_gate_height (k : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (C₀ : ℝ) :
    ∃ C > (0 : ℝ), ∃ N : ℕ,
    ∀ {h : ℝ}, 1 ≤ h → ∀ {j : ℕ}, k + 2 ≤ j → ∀ (H : ℝ[X]),
    (∀ i ≤ j, ∀ t ∈ Icc (-C₀) C₀,
      |iteratedDeriv i H.eval t -
        iteratedDeriv i (fun x => Real.smoothTransition (h*x/a^3 - 1)) t| ≤
        Real.exp (-8 * (j : ℝ)^4)) →
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {u : P} {T : P →L[ℝ] ↥freeSpace} {d : ℝ} {f : Fin 5 → ↥freeSpace → ℝ} {m : ↥freeSpace → ℝ},
      (∀ i, HighDirectionalJets k u T d (f i) B) → HighDirectionalJets k u T d m B →
      let z y := newtonOrderedPoint (fun i => f i y)
      |m (T u) + trialOrderedLengthSymbol a h (z (T u))| ≤ C₀ →
      HighDirectionalJets k u T d (fun y => newtonGateValue a h H (z y) (m y)) (C * h^N) := by
  obtain ⟨CF, hCF, hFixed⟩ := high_directional_ordered_fixed k a hB
  obtain ⟨CD, hCD, nD, hRead⟩ := high_directional_ordered_height k ha hB
  obtain ⟨CP, hCP, nP, hPolynomial⟩ := high_directional_slack_height k nD ha (B + CD) C₀
  let Q := 4 * (2 : ℝ)^k
  let CF₂ := Q * CF * CF
  let CD₂ := Q * CD * CD
  let CProduct := Q * CF₂ * (Q * CD₂ * CP)
  have hCF₂ : 0 < CF₂ := by dsimp [CF₂, Q]; positivity
  have hCProduct : 0 < CProduct := by dsimp [CProduct, CF₂, CD₂, Q]; positivity
  refine ⟨CF₂ + CProduct, add_pos hCF₂ hCProduct, nD + nD + nP, ?_⟩
  intro h hh j hj H hSlack P _ _ u T d f m hf hm z hCenter
  obtain ⟨hSine, hCosine, _⟩ := hFixed hf
  obtain ⟨hLength, hDefect⟩ := hRead hh hf
  let input : E → ℝ := fun y => m y + trialOrderedLengthSymbol a h (z y)
  have hInput : HighDirectionalJets k u T d input ((B + CD) * h^nD) := by
    apply (hm.add hLength).mono
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hB (one_le_pow₀ hh)) le_rfl
  have hEval := hPolynomial hh hj H hSlack hInput hCenter
  have hGate : (fun y => newtonGateValue a h H (z y) (m y)) = fun y =>
      trialOrderedSineSymbol a (z y) * trialOrderedSineSymbol a (z y) +
        (trialOrderedCosineSymbol a (z y) * trialOrderedCosineSymbol a (z y)) *
          ((trialOrderedDefectSymbol a h (z y) * trialOrderedDefectSymbol a h (z y)) *
            (H.eval ∘ input) y) := by
    funext y
    simp only [newtonGateValue, Function.comp_apply, input]
    ring
  rw [hGate]
  apply ((hSine.mul hSine).add ((hCosine.mul hCosine).mul ((hDefect.mul hDefect).mul hEval))).mono
  calc
    _ = CF₂ + CProduct * h^(nD + nD + nP) := by
      dsimp only [CF₂, CProduct, CD₂, Q]
      simp only [pow_add]
      ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hCF₂.le (one_le_pow₀ hh)) le_rfl

end QG.Scalar.Fields
