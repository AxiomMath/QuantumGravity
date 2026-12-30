import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialAction

/-! The spatial covariance of the original native read, assembled cell by cell. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson RegisteredLineReference
open ScalarModel.BH hiding spatialRead
open private dyad dyad_measurable spatialCell_measurable spatial_partition
  from QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialRead

set_option autoImplicit false

variable (s : Schedule) (j : ℕ) (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)

/-- The residual action on each eligible cell gives the action on the
original read when the input operator commutes with its analysis. -/
theorem lineOriginal_action
    (U : Unitary completedHilbert completedHilbert)
    (T : Front.Fine → Front.Fine) (hT : MeasurePreserving T μ μ)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3)
    (A : ℝ → ℝ → Op completedHilbert)
    (L : ℝ → ℝ → completedHilbert.E →ₗ[ℂ] (Front.Fine × Space3 → completedHilbert.E))
    (R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν) (V : Op completedHilbert)
    (hR : ∀ u, R u =ᵐ[ν] spatialRead j A L u)
    (hμ : ∀ᵐ q ∂μ, Eligible s q.1.1 (BH.total q.1) q.1.2.2.1)
    (hTag : ∀ q, (T q).1 = q.1)
    (hV : ∀ k : SpatialKey s j, Commute V (A k.val.1 k.val.2))
    (hL : ∀ (k : SpatialKey s j) (u : completedHilbert.E),
      ∀ᵐ q ∂(ν).restrict (spatialCell j k.val.1 k.val.2),
        L k.val.1 k.val.2 (V (A k.val.1 k.val.2 u)) q =
          U (L k.val.1 k.val.2 (A k.val.1 k.val.2 u) (T q.1, B q.2 - Y)))
    (u : completedHilbert.E) :
    lineSpatialAction μ U T hT B Y (R u) = R (V u) := by
  let τ (q : Front.Fine × Space3) := (T q.1, B q.2 - Y)
  have hLabel (q : Front.Fine × Space3) : (τ q).1.1 = q.1.1 := hTag q.1
  have hRead : ∀ᵐ q ∂ν, U (spatialRead j A L u (τ q)) = spatialRead j A L (V u) q := by
    rw [spatial_partition s j μ hμ, ae_add_measure_iff, Measure.ae_sum_iff]
    constructor
    · filter_upwards [ae_restrict_mem (dyad_measurable j).compl] with q hq
      have hj : q.1.1.1 ≠ j := hq
      simp only [spatialRead, hLabel, ite_eq_right hj, map_zero]
    · intro k
      filter_upwards [ae_restrict_mem (spatialCell_measurable j k.val.1 k.val.2), hL k u]
        with q hq hRow
      obtain ⟨hDyad, hMass, hFraction⟩ := hq
      have hComm : V (A k.val.1 k.val.2 u) = A k.val.1 k.val.2 (V u) :=
        DFunLike.congr_fun (hV k).eq u
      simpa only [spatialRead, hLabel, hDyad, hMass, hFraction, ite_true, hComm] using hRow.symm
  apply Lp.ext
  have hPull := (lineSpatialAction_preserving μ T hT B Y).quasiMeasurePreserving.ae (hR u)
  filter_upwards [lineSpatialAction_ae μ U T hT B Y (R u), hPull, hRead, hR (V u)]
    with q hAction hOriginal hSpatial hTarget
  exact hAction.trans ((congrArg U hOriginal).trans (hSpatial.trans hTarget.symm))

end QG.Scalar.Integration.RegisteredClockBlocks
