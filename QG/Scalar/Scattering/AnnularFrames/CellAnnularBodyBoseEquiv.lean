import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyBoseNormalization

/-! The normalized body carrier is onto the physical labelled Bose cut. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Boson QG.Scalar.Binding

open private tripleBoseMeasure_eq tripleBoseAE_eq
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyBoseNormalization

/-- The two measures have the same null sets and differ by a factor of six.
Multiplication by the inverse square root is onto the labelled screen. -/
def tripleBoseBodyEquiv (b : Bool) : TripleBodyScreenLp b ≃ₗᵢ[ℂ] TripleBoseBodyLp b := by
  apply LinearIsometryEquiv.ofSurjective (tripleBoseBodyNormalization b)
  intro f
  have hle : tripleCoefficientMeasure b ≤ tripleBoseCoefficientMeasure b := by
    rw [tripleBoseMeasure_eq]
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left' (by norm_num)
  let F := (Lp.memLp f.val).mono_measure hle
  let g := F.toLp _
  have hg : g ∈ TripleBodyScreenLp b := by
    have hf : ∀ᵐ z ∂tripleBoseCoefficientMeasure b,
        SpinScreened (tripleBodyMomentum b z.2) (f.val z).ofLp := f.property
    rw [tripleBoseAE_eq b] at hf
    filter_upwards [hf, F.coeFn_toLp] with z hf hz
    change SpinScreened (tripleBodyMomentum b z.2) (g z).ofLp
    rwa [show g z = f.val z from hz]
  let v : TripleBodyScreenLp b := ⟨g, hg⟩
  refine ⟨(Real.sqrt 6 : ℂ) • v, ?_⟩
  apply Subtype.ext
  apply Lp.ext
  rw [map_smul]
  have hrep := F.coeFn_toLp
  rw [← tripleBoseAE_eq b] at hrep
  filter_upwards [ae_tripleBoseBodyNormalization b v, hrep,
    Lp.coeFn_smul (Real.sqrt 6 : ℂ) (tripleBoseBodyNormalization b v).val] with z h₁ h₂ h₃
  change ((Real.sqrt 6 : ℂ) • (tripleBoseBodyNormalization b v).val) z = f.val z
  rw [h₃, Pi.smul_apply, h₁, show v.val z = f.val z from h₂, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)).ne'

/-- One exact, onto Hilbert identification for each sorted cut, incorporating
the six labelled Bose copies and the physical transverse screen. -/
def tripleBodyPhysicalEquiv (b : Bool) :
    TripleBodyScreenLp b ≃ₗᵢ[ℂ] triplePhysicalBoseSpace b :=
  (tripleBoseBodyEquiv b).trans (triplePhysicalBodyEquiv b)

end QG.Scalar.Scattering.AnnularFrame
