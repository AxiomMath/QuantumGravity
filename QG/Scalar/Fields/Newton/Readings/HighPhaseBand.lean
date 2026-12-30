import QG.Scalar.Fields.Newton.Angular.HighPriceComposite
import QG.Scalar.Fields.Newton.Readings.HighPhaseGate
import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs

/-! The finite part of a signed row depends only on a bounded frequency
band and has a smooth physical gradient. The unrestricted energy will
be kept as a separate coordinate. -/

noncomputable section

open Filter
open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory
open Geometry.Dirichlet (freeSpace)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

/-- A scalar which retains its value on every sufficiently large
frequency ball. The cutoff is uniform over strong phase points. -/
def HighPhaseBand (Z : Set E) (f : E → ℝ) : Prop :=
  HighPhasePrice Z f ∧
    (∀ v z, f (newtonTranslate v z) = f z) ∧
    ∀ᶠ N : ℕ in atTop, ∀ z, f (newtonCut N z) = f z

variable {Z : Set E}

theorem HighPhaseBand.comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {f : ι → E → ℝ} (hf : ∀ i, HighPhaseBand Z (f i)) :
    HighPhaseBand Z (fun z => g (fun i => f i z)) := by
  refine ⟨HighPhasePrice.comp hg (fun i => (hf i).1),?_,?_⟩
  · exact fun v z => congrArg g (funext fun i => (hf i).2.1 v z)
  · filter_upwards [eventually_all.mpr (fun i => (hf i).2.2)] with N hN z
    exact congrArg g (funext fun i => hN i z)

/-- Evaluate one full copy, with all three Gram and Taylor inputs
and every one of the five measurements present. -/
theorem high_phase_copy (c : Constants) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (j : ℕ) (p H : ℝ[X]) {z : Fin 5 → E → ℝ} {w : E → ℝ × ℝ × ℝ}
    (hz : ∀ i, HighPhaseBand Z (z i))
    (hw : HighPhaseBand Z (fun x => (w x).1) ∧ HighPhaseBand Z (fun x => (w x).2.1) ∧
      HighPhaseBand Z (fun x => (w x).2.2)) :
    HighPhaseBand Z (fun x => newtonOrderedCopyValue c a j b p H
      (newtonOrderedPoint (fun i => z i x)) (w x)) := by
  let U : Fin 8 → E → ℝ :=
    ![z 0,z 1,z 2,z 3,z 4,fun x => (w x).1,fun x => (w x).2.1,fun x => (w x).2.2]
  have hU (i : Fin 8) : HighPhaseBand Z (U i) := by
    fin_cases i
    · exact hz 0
    · exact hz 1
    · exact hz 2
    · exact hz 3
    · exact hz 4
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2
  have he (x : E) : (fun i : Fin 5 => U (Fin.castAdd 3 i) x) = fun i => z i x := by
    funext i
    fin_cases i <;> rfl
  have h := HighPhaseBand.comp (high_phase_gate_smooth c ha hb j p H) hU
  simp only [highPhaseGate,he] at h
  exact h

/-- The corrected difference is weighted by the sine at the first
edge and evaluated with the same exterior on the left and right. -/
theorem high_phase_soft (a k : ℝ) {A P Q : E → ℝ} {z : Fin 5 → E → ℝ}
    (hA : HighPhaseBand Z A) (hP : HighPhaseBand Z P) (hQ : HighPhaseBand Z Q)
    (hz : ∀ i, HighPhaseBand Z (z i)) :
    HighPhaseBand Z (fun x => k * A x * (P x + (1/7:ℝ) *
      trialOrderedSineSymbol a (newtonOrderedPoint (fun i => z i x))^2 * (P x - Q x))) := by
  let g := fun u : Fin 4 → ℝ =>
    k * u 0 * (u 1 + (1/7:ℝ) * u 3 ^ 2 * (u 1 - u 2))
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  let U : Fin 4 → E → ℝ :=
    ![A,P,Q,fun x => trialOrderedSineSymbol a (newtonOrderedPoint (fun i => z i x))]
  have hU (i : Fin 4) : HighPhaseBand Z (U i) := by
    fin_cases i
    · exact hA
    · exact hP
    · exact hQ
    · exact HighPhaseBand.comp (newton_ordered_sine_smooth a) hz
  exact HighPhaseBand.comp hg hU

end QG.Scalar.Fields
