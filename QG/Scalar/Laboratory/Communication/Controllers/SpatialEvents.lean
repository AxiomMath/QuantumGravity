import QG.Canonical.CellFrame
import QG.Scalar.Scattering.Products.PoleMultiplier
import QG.Scalar.Measurements.Laboratory.InstallationRequest

/-! Passage from the unit-scale shift law to the spatial event law. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ} {D : Labels x j}

private theorem commute_spatial_events (T : Op x.H)
    (hT : ∀ a, Commute T (shiftOrigin x 1 a)) (B : Set Space3) (hB : MeasurableSet B) :
    Commute T (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  have hTranslate (y : Space3) (v : x.H.E) :
      T (freeTranslation x (0, y) v) = freeTranslation x (0, y) (T v) := by
    have hLen : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
    have hShift : shiftOrigin x 1 (c.length⁻¹ • y) = freeTranslation x (0, y) := by
      rw [shiftOrigin, one_mul, smul_smul, mul_inv_cancel₀ hLen, one_smul]
      rfl
    rw [← hShift]
    exact DFunLike.congr_fun (hT (c.length⁻¹ • y)).eq v
  have hEvent : x.F.charge.bounded (ind B ∘ Prod.snd) = x.F.charge.P (Prod.snd ⁻¹' B) := by
    rw [← marginalBounded x.F.charge measurable_snd (indBB hB), boundedInd _ hB]
    rfl
  exact ContinuousLinearMap.ext fun v => by
    have h := Scattering.spatial_op_commute T hTranslate (indBB hB) v
    rwa [hEvent] at h

/-- A labelled projection commutes with every spatial event and retains its other symmetries. -/
theorem projection_spatial {P : Op x.H} (hP : ScalarModel.Lab.projection D P) :
    Canonical.CellFrame.spatiallyEquivariant x P :=
  ⟨commute_spatial_events P hP.2.2.2.2.1, hP.2.2.2.2.2⟩

/-- The announced kernel has the full spatial event equivariance of the cell frame. -/
theorem Request.Equivariant.spatial {R : Request x.H j} (hR : R.Equivariant D) :
    Canonical.CellFrame.spatiallyEquivariant x R.kernel :=
  ⟨commute_spatial_events R.kernel hR.translations, hR.rotations, hR.parity, hR.reversal⟩

end QG.Scalar.Measurements.Laboratory
