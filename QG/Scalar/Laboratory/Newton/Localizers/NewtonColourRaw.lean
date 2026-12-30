import QG.Scalar.Integration.LocalTests.RegisteredRawColours
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRows

/-! The Newton colour series on the original count-local rows. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide narrow_borel wide_borel)
open private guard_count from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards

set_option autoImplicit false

/-- The common series and the two polarized placements of the raw
row after subtracting the common series between the middle guards. -/
def newtonColourRaw (c : Constants) (s : Schedule) (visible first : ℕ)
    (stage : ℕ → ℕ) (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (n : ℕ) (v : completedHilbert.E) : completedHilbert.E :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let common (w : completedHilbert.E) :=
    ∑' k, if visible ≤ k then commonTerm c visible stage K n k w else 0
  common v + ∑' j, if first ≤ j then
    let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    let M := middle c visible stage j
    let R (w : completedHilbert.E) :=
      let u := M (near j (P w))
      P (near j (M (H n j u - common u)))
    (1/2 : ℂ) •
      (E.bounded (fun e => narrow c s j e * narrow c s j e) (R (E.bounded (wide c j) v)) +
        E.bounded (wide c j) (R (E.bounded (fun e => narrow c s j e * narrow c s j e) v)))
  else 0

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
  {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
  {V : Unitary completedHilbert completedHilbert}

/-- Each energy multiplier, subtraction projection and near test preserves
the input count required to read back the installed difference. -/
theorem newton_colour_read (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (i : Bool) {n : ℕ} {v : completedHilbert.E}
    (hv : finiteCount (base c) n v) :
    newtonColourSeries c s visible first stage (K i) near (T i) n v =
      newtonColourRaw c s visible first stage (K i) (H i) near n v := by
  unfold newtonColourSeries newtonColourRaw
  congr 1
  apply tsum_congr
  intro j
  by_cases hj : first ≤ j
  · simp only [ite_eq_left hj, subtractedTerm]
    let E : Spectrum completedHilbert := (base c).F.energy
    let P : Op completedHilbert :=
      outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    have readback (g : ℝ → ℂ) (hg : IsBoundedBorel g) :=
      installed.read i j hj n (near j (P (E.bounded g v)))
        (pos.count j hj n _ (guard_count c visible stage j
          (outer_energy_multiplier_finiteCount (x := base c) hg hv)))
    simp only [difference, mul_apply_eq_comp] at readback
    rw [readback (wide c j) (wide_borel c j),
      readback (fun e => narrow c s j e * narrow c s j e)
        (bbMul (narrow_borel c s j) (narrow_borel c s j))]
  · simp only [ite_eq_right hj]

end QG.Scalar.Laboratory
