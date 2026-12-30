import QG.Scalar.Integration.ClockLines.RegisteredLineAddedCut
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreTranslation
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreUnitary

/-! Physical momentum support of a put read from the spatial summand. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ReleasedClockResolution (productCentreMomentum)
open Canonical.SpatialInput (translate)

set_option autoImplicit false

variable (c : Constants) (μ : Measure Front.Fine)

local notation "ν" => (μ.prod (volume : Measure Space3))
local notation "V" => Lp completedHilbert.E 2 ν

/-- The physical cut fixes a put whose translation diagonals come from a
scalar multiple of a read in the dyadic spatial space. -/
theorem linePut_cut [IsFiniteMeasure μ] (j : ℕ) (v : completedHilbert.E)
    (f : V) (hf : f ∈ spatialSpace μ j) (b : ℝ)
    (h : ∀ Y : Space3, ∃ g : V, (∀ᵐ q ∂ν, g q = f (q.1, q.2 - Y)) ∧
      ⟪v, translate (elementaryInputs c).witness Y v⟫_ℂ = ⟪f, g⟫_ℂ * (↑(b ^ 2) : ℂ)) :
    QG.Scalar.Binding.RowMomentum.cut (elementaryInputs c).witness (Metric.closedBall 0 (r j / 50)) v = v := by
  let m : V := productCentreMomentum (H := completedHilbert) f
  let M : V := b • m
  refine lineAdded_cut_fixed (elementaryInputs c).witness v M ?_ measurableSet_closedBall ?_
  · intro Y
    obtain ⟨g, hg, hDiag⟩ := h Y
    have hMove := productCentreMomentum_translation μ Y hg
    refine hDiag.trans ?_
    change ⟪f, g⟫_ℂ * (↑(b ^ 2) : ℂ) =
      ∫ q, cis (-⟪Y, q.2⟫_ℝ) * (↑(‖M q‖ ^ 2) : ℂ) ∂ν
    rw [← (productCentreUnitary μ).inner_map_map f g,
      productCentreUnitary_apply, productCentreUnitary_apply, L2.inner_def, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hMove, Lp.coeFn_smul b m] with q hq hM
    change M q = b • m q at hM
    change ⟪m q, productCentreMomentum (H := completedHilbert) g q⟫_ℂ * (↑(b ^ 2) : ℂ) =
      cis (-⟪Y, q.2⟫_ℝ) * (↑(‖M q‖ ^ 2) : ℂ)
    rw [hq, hM, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ac_rfl
  · have hfSupport : ∀ᵐ q ∂ν, m q ≠ 0 → q.1.1.1 = j ∧ ‖q.2‖ ≤ r j / 50 :=
      (mem_spatialSpace μ j f).mp hf
    filter_upwards [hfSupport, Lp.coeFn_smul b m] with q hq hM hn
    change M q = b • m q at hM
    change M q ≠ 0 at hn
    have hm : m q ≠ 0 := by
      intro hz
      apply hn
      rw [hM, hz, smul_zero]
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hq hm).2

end QG.Scalar.Integration.RegisteredClockBlocks
