import QG.Scalar.Integration.LocalTests.RegisteredColourVisible
import QG.Scalar.Integration.LocalTests.RegisteredMiddleCut
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRaw

/-! Finite evaluation of the raw Newton colour on bounded energy columns. -/

noncomputable section

open ContinuousLinearMap Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide)

set_option autoImplicit false

/-- One common visible operator for the load and all the tested middle columns. -/
def newtonColourVisible (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (d : ℝ) (n : ℕ) : Op completedHilbert :=
  visibleSum c visible stage K (commonIndices c visible (128 * d)) n

/-- The guarded correction with the same finite visible operator on every dyad. -/
def newtonColourDifference (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (d : ℝ) (n j : ℕ) : Op completedHilbert :=
  let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  let M := middle c visible stage j
  P * near j * M * (H n j - newtonColourVisible c visible stage K d n) * M * near j * P

private theorem newton_colour_visible_eq {c : Constants} (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) {d : ℝ} (n : ℕ) {w : completedHilbert.E}
    (hw : boundedEnergy (base c) (128 * d) w) :
    (∑' k, if visible ≤ k then commonTerm c visible stage K n k w else 0) =
      newtonColourVisible c visible stage K d n w := by
  have hFixed : (base c).F.energy.P (Iic (128 * d)) w = w := hw
  have hSum := (common_hasSum visible stage K n (A := Iic (128 * d))
    measurableSet_Iic hw).tsum_eq
  simpa only [hFixed, newtonColourVisible, visibleSum, sum_apply, commonTerm, mul_apply_eq_comp]
    using hSum

/-- On the given energy ceiling, the raw series is the common visible operator
plus the two orientations of the correction on the active dyads. -/
theorem newton_colour_finite {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {d : ℝ} {n : ℕ} {v : completedHilbert.E}
    (hd : 0 < d) (hv : boundedEnergy (base c) (2 * d) v) (I : Finset ℕ)
    (hI : ∀ j ∈ I, first ≤ j ∧ c.mass * r j ≤ 8 * d) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let N (j : ℕ) := E.bounded (fun e => narrow c s j e * narrow c s j e)
    let W (j : ℕ) := E.bounded (wide c j)
    (∀ j ∉ I, N j v = 0 ∧ W j v = 0) →
    let R := newtonColourDifference c visible stage K H near d n
    newtonColourRaw c s visible first stage K H near n v =
      newtonColourVisible c visible stage K d n v +
        ∑ j ∈ I, (1/2 : ℂ) • (N j (R j (W j v)) + W j (R j (N j v))) := by
  intro E N W hOff R
  let common (w : completedHilbert.E) :=
    ∑' k, if visible ≤ k then commonTerm c visible stage K n k w else 0
  let raw (j : ℕ) (w : completedHilbert.E) :=
    let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    let M := middle c visible stage j
    let u := M (near j (P w))
    P (near j (M (H n j u - common u)))
  let f (j : ℕ) := if first ≤ j then
    (1/2 : ℂ) • (N j (raw j (W j v)) + W j (raw j (N j v))) else 0
  change common v + (∑' j, f j) = _
  have hVisible : common v = newtonColourVisible c visible stage K d n v :=
    newton_colour_visible_eq visible stage K n
      (boundedEnergy_mono (by linarith only [hd]) hv)
  have hZero (j : ℕ) : raw j 0 = 0 := by
    simp only [raw, common, map_zero, commonTerm, ite_self, tsum_zero, sub_zero]
  have hOffZero (j : ℕ) (hj : j ∉ I) : f j = 0 := by
    obtain ⟨hN, hW⟩ := hOff j hj
    simp only [f, hN, hW, hZero, map_zero, add_zero, smul_zero, ite_self]
  rw [hVisible, tsum_eq_sum hOffZero]
  apply congrArg (fun w => newtonColourVisible c visible stage K d n v + w)
  apply Finset.sum_congr rfl
  intro j hj
  have hRaw (w : completedHilbert.E) : raw j w = R j w := by
    let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    let M := middle c visible stage j
    let u := M (near j (P w))
    have hu : boundedEnergy (base c) (128 * d) u :=
      boundedEnergy_mono (by nlinarith only [(hI j hj).2])
        (middle_energy c visible stage j (near j (P w)))
    have huVisible : common u = newtonColourVisible c visible stage K d n u :=
      newton_colour_visible_eq visible stage K n hu
    change P (near j (M (H n j u - common u))) = _
    rw [huVisible]
    rfl
  simp only [f, ite_eq_left (hI j hj).1, hRaw]

end QG.Scalar.Laboratory
