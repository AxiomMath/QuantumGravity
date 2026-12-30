import QG.Scalar.Laboratory.Communication.Apertures.BandLinear
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extend the band read from its dense domain and retain its exact
position representative for every readable vector. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

/-- A contractive momentum read defined on the coherent generators
extends to a contractive position-space operator on the full carrier. -/
theorem exists_bandRead_contraction {c : Constants} (x : Realized c) (j : ℕ) (S : Sectors x.H)
    (hBound : ∀ v u, BandRead x j v u → (∫ p, ‖u p‖ ^ 2) ≤ ‖v‖ ^ 2)
    (hRead : ∀ f : Amp, Amplitude f → ∃ u, BandRead x j (S.expVec f) u) :
    ∃ T : x.H.E →L[ℂ] FrameSpace x.H, ‖T‖ ≤ 1 ∧
      ∀ v u, BandRead x j v u → (⇑(T v)) =ᵐ[volume] bandProfile c j u := by
  let D := bandReadDomain x j
  let L := bandReadLinear x j
  have hSpan : Submodule.span ℂ (S.expVec '' {f | Amplitude f}) ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact hRead f hf
  have hDense : DenseRange D.subtype := by
    apply S.expVec_total.mono
    intro v hv
    exact ⟨⟨v, hSpan hv⟩, rfl⟩
  have hNorm (v : D) : ‖L v‖ ≤ 1 * ‖D.subtype v‖ := by
    change ‖bandReadLinear x j v‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using bandReadLinear_norm_le hBound v
  let T := L.extendOfNorm D.subtype
  refine ⟨T, T.opNorm_le_bound (by norm_num) (LinearMap.norm_extendOfNorm_apply_le hDense 1 hNorm),
    fun v u hu => ?_⟩
  let dv : D := ⟨v, ⟨u, hu⟩⟩
  have hExt : T v = L dv := LinearMap.extendOfNorm_eq hDense ⟨1, hNorm⟩ dv
  rw [hExt]
  exact bandReadLinear_ae_eq dv hu

end QG.Scalar.Measurements.Laboratory
