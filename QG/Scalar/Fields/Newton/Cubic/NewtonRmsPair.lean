import QG.ScalarModel.Amplitudes
import QG.Spectral.Compact
import QG.Spectral.Calculus
import QG.Spectral.Core

/-! Transfer of an applied RMS estimate using the second graph on the
actual column and only the first graph on a comparison column. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert} {A : Spectrum H}

/-- Move the second insertion to the measured vector. The approximation
is tested only in norm and in the centered first graph. -/
theorem newton_rms_of_pairing {u v g k d : H.E} {b ε : ℝ}
    (hg : Graph A.operator u g) (hk : Graph A.operator g k)
    (hd : Graph A.operator v d) (hε : 0 < ε)
    (hFirst : ‖d - b • v‖ + |b| * ‖u - v‖ < ε / 2)
    (hSecond : (‖k‖ + |b| * ‖g‖) * ‖u - v‖ ≤ ε^2 / 2) :
    rms A u b ε := by
  let z := g - b • u
  have hz : Graph A.operator z (k - b • g) :=
    graphSub hk (graphMem.mpr (A.operator.graph.smul_of_tower_mem b (graphMem.mp hg)))
  have hSwap := symmetricPair (symmetricOfSelfAdjoint (A.real id measurable_id))
    hz (graphSub hg hd)
  have he : z = (g - d) + (d - b • v) - b • (u - v) := by
    dsimp only [z]
    rw [smul_sub]
    abel
  have hPair : ⟪z,z⟫_ℂ = ⟪k - b • g, u - v⟫_ℂ +
      ⟪z,d - b • v⟫_ℂ - ⟪z,b • (u - v)⟫_ℂ := by
    rw [hSwap, ← inner_add_right, ← inner_sub_right, ← he]
  have hCost : ‖k - b • g‖ ≤ ‖k‖ + |b| * ‖g‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le k (b • g)
  have hNorm : ‖z‖^2 ≤ (‖k‖ + |b| * ‖g‖) * ‖u-v‖ +
      ‖z‖ * (‖d-b • v‖ + |b| * ‖u-v‖) := calc
    _ = (⟪z,z⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
    _ ≤ ‖⟪z,z⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ (‖⟪k - b • g, u-v⟫_ℂ‖ + ‖⟪z,d-b • v⟫_ℂ‖) + ‖⟪z,b • (u-v)⟫_ℂ‖ := by
      rw [hPair]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (‖k - b • g‖ * ‖u-v‖ + ‖z‖ * ‖d-b • v‖) + ‖z‖ * ‖b • (u-v)‖ :=
      add_le_add (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        (norm_inner_le_norm _ _)
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, mul_add ‖z‖, ← add_assoc]
      gcongr
  refine ⟨g, hg, ?_⟩
  change ‖z‖ < ε
  by_contra! h
  have hSmall := mul_lt_mul_of_pos_left hFirst (hε.trans_le h)
  nlinarith only [hNorm, hSmall, hSecond, mul_nonneg (sub_nonneg.mpr h) hε.le,
    sq_nonneg (‖z‖ - ε)]

end QG.Scalar.Fields
