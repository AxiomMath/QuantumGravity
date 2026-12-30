import QG.Scalar.Integration.ClockLines.RegisteredLineBandPrice
import QG.Scalar.Integration.ClockLines.RegisteredLineBandSymmetry
import QG.Scalar.Integration.ClockLines.RegisteredLineFractionMotion
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSeedMotion
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTranslationCut

/-! The physical momentum cut reduces both resolutions, before
the label law and the spatial reads have been chosen. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields
open Scattering (RadialMotion)
open Canonical.BH (bandProject)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

/-- The upper momentum price applies on the entire band and on every
analysed row, including the return through the fraction observable. -/
theorem lineMomentum_price (d : Canonical.BH.Compression x J s)
    (events : ∀ y : Space3, ∀ E, MeasurableSet E →
      Function.Commute (d.C.P E) ((RadialMotion.spatial y).act x))
    (terms : ∀ y : Space3, ∀ i ≥ s.floor,
      Function.Commute (d.Z i) ((RadialMotion.spatial y).act x))
    (j : ℕ)
    (cut : Commute (QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100))) (bandProject d j) →
      ∀ u, QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100)) (bandProject d j u) =
        bandProject d j u) :
    let P := bandProject d j
    let Q := QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100))
    (∀ u, Q (P u) = P u) ∧
    ∀ b z, let A := lineAnalyse s j d.C P (lineFractionSpectrum d) b z
      ∀ u, Q (A u) = A u := by
  intro P Q
  have energy (E : Set ℝ) (hE : MeasurableSet E) : Commute Q (d.C.P E) :=
    lineTranslation_cut x _ (fun Y =>
      ContinuousLinearMap.ext (events (c.length • Y) E hE).symm) _ measurableSet_closedBall
  have band : Commute Q P := by
    rw [show P = _ from lineBand_event d j]
    exact energy _ measurableSet_Icc
  have fixed := cut band
  refine ⟨fixed, ?_⟩
  intro b z A u
  have fractions (E : Set ℝ) (hE : MeasurableSet E) :
      Commute Q ((lineFractionSpectrum d b).P E) :=
    lineTranslation_cut x _ (fun Y => ContinuousLinearMap.ext
      (lineFraction_motion d (.spatial (c.length • Y)) (terms _) b E hE).symm)
      _ measurableSet_closedBall
  have comm : Commute Q A := lineAnalyse_commute_of_band d j _ _ b z band energy fractions
  have keep : A (P u) = A u := by
    have hp : P (P u) = P u := DFunLike.congr_fun (lineBand_project d j).isIdempotentElem.eq u
    simp only [A, lineAnalyse, mul_apply_eq_comp, hp]
  calc
    Q (A u) = Q (A (P u)) := congrArg Q keep.symm
    _ = A (Q (P u)) := DFunLike.congr_fun comm.eq (P u)
    _ = A u := (congrArg A (fixed u)).trans keep

/-- Choose one regular compression for the entire schedule. Only
spatial translation is needed at this step. Further symmetries
can be used on these same sandwiches via `lineSeed_motion`. -/
theorem eventually_spatialCompression :
    ∀ᶠ n : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ},
    n ≤ s.floor → 0 < J → ∀ (S : Sectors x.H), x.F = S.fock c.hbar →
    ∀ (baseMin : ℝ) (energy counts : Plateau) (K D Z : ℕ → Op x.H),
    (∀ j, IsSelfAdjoint (K j)) → (∀ j, IsSelfAdjoint (D j)) → (∀ j, IsSelfAdjoint (Z j)) →
    subpower atTop r (fun j => ‖D j‖) 0 →
    (∀ y : Space3, ∀ i ≥ s.floor,
      let U := (RadialMotion.spatial y).act x
      Function.Commute (K i) U ∧ Function.Commute (D i) U ∧ Function.Commute (Z i) U) →
    ∃ d : Canonical.BH.Compression x J s, baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧
      d.guard.w = selectorWeight ∧ GuardInput S d.guard d.P d.G ∧
      d.windows.energy = energy ∧ d.windows.counts = counts ∧
      regularFormPriceBounds d.P d.C ∧
      (∀ j,
        let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
        let U := d.windows.counts.window x.F.number j ((r j) ^ 2)
        (d.windows.fit j).operator = everywhere (T * K j * T) ∧
          d.windows.correction j = T * D j * T ∧ d.Z j = U * Z j * U) ∧
      ∀ j ≥ s.floor,
        let P := bandProject d j
        let Q := QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100))
        (∀ u, Q (P u) = P u) ∧
        ∀ b z, let A := lineAnalyse s j d.C P (lineFractionSpectrum d) b z
          ∀ u, Q (A u) = A u := by
  filter_upwards [eventually_lineCompression] with n choose
  intro c x s J late hJ S hF baseMin energy counts K D Z hK hD hZ hsmall moves
  obtain ⟨d, base, steps, weight, guard, he, hc, price, rows, cut⟩ :=
    choose late hJ S hF baseMin energy counts K D Z hK hD hZ hsmall
  have motion (y : Space3) := (lineSeed_motion d S hF guard (.spatial y) K D Z
    (moves y) (fun i _ => rows i)).2
  exact ⟨d, base, steps, weight, guard, he, hc, price, rows, fun j hj =>
    lineMomentum_price d (fun y => (motion y).1) (fun y => (motion y).2) j (cut j hj)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
