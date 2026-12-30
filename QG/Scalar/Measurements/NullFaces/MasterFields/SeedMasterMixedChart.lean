import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedChart
import QG.ScalarModel.NullFace

/-! Coefficients of the mixed Cauchy equations in graph-normalized null coordinates. -/

noncomputable section

open Metric Set
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- Transport the inverse frame, framed potential, and rescaled frame to the
target of the tilted chart. The diagonal square is chosen before any data. -/
theorem seedMasterMixedChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {O : Set QuotientPoint} (hO : IsOpen O)
    {d : QuotientPoint → ℝ} {M P Z : QuotientPoint → E →L[ℝ] E}
    (hd : ContDiffOn ℝ ∞ d O) (hM : ContDiffOn ℝ ∞ M O)
    (hP : ContDiffOn ℝ ∞ P O) (hZ : ContDiffOn ℝ ∞ Z O) {s R r₀ : ℝ}
    (hs : 0 < s) (hr₀ : 0 < r₀)
    (hp₀ : (s*(R-r₀),r₀) ∈ O) (hsp : s*d (s*(R-r₀),r₀) < 2) :
    ∃ F : OpenPartialHomeomorph QuotientPoint QuotientPoint,
      (s*(R-r₀),r₀) ∈ F.source ∧ F.source ⊆ O ∩ {p | 0 < p.2} ∧
      (r₀,r₀) ∈ F.target ∧ ContDiffOn ℝ ∞ F F.source ∧
      ContDiffOn ℝ ∞ F.symm F.target ∧
      (∀ p, (F p).1 = R-p.1/s) ∧
      (∀ q ∈ F.target, (F.symm q).1 = s*(R-q.1)) ∧
      ∃ β : QuotientPoint → ℝ, ContDiffOn ℝ ∞ β F.source ∧
        (∀ p ∈ F.source, 0 < β p ∧ fderiv ℝ F p (0,1) = (0,β p) ∧
          fderiv ℝ F p (1,-d p/2) = (-1/s,0)) ∧
        (∀ r, (s*(R-r),r) ∈ F.source →
          F (s*(R-r),r) = (r,r) ∧ β (s*(R-r),r) * (1-s*d (s*(R-r),r)/2) = 1) ∧
        ∃ ε > 0, ball r₀ ε ×ˢ ball r₀ ε ⊆ F.target ∧
          (∀ r ∈ ball r₀ ε, (s*(R-r),r) ∈ F.source ∧
            F.symm (r,r) = (s*(R-r),r)) ∧
          ∃ A B C : QuotientPoint → E →L[ℝ] E,
            ContDiffOn ℝ ∞ A F.target ∧ ContDiffOn ℝ ∞ B F.target ∧
            ContDiffOn ℝ ∞ C F.target ∧
            ∀ p ∈ F.source, A (F p) = P p ∧
              B (F p) = (2*(-1/s)*β p)⁻¹ • ((M p).comp (Z p)) ∧
              C (F p) = (β p)⁻¹ • M p := by
  obtain ⟨F,h₀,hSource,hTarget,hF,hInv,hFirst,hInvFirst,β,hβ,hDer,hDiag⟩ :=
    seedMasterTiltedChart hO hd hs hr₀ hp₀ hsp
  obtain ⟨ε,hε,hSquare,hGraph⟩ :=
    seedMasterTiltedChart_square h₀ hTarget (fun r hr => (hDiag r hr).1)
  have hMaps : MapsTo F.symm F.target O := fun q hq => (hSource (F.map_target hq)).1
  let w (q : QuotientPoint) := β (F.symm q)
  let A (q : QuotientPoint) := P (F.symm q)
  let B (q : QuotientPoint) :=
    (2*(-1/s)*w q)⁻¹ • ((M (F.symm q)).comp (Z (F.symm q)))
  let C (q : QuotientPoint) := (w q)⁻¹ • M (F.symm q)
  have hw : ContDiffOn ℝ ∞ w F.target := hβ.comp hInv (fun q hq => F.map_target hq)
  have hwPos (q : QuotientPoint) (hq : q ∈ F.target) : 0 < w q :=
    (hDer _ (F.map_target hq)).1
  have hMF : ContDiffOn ℝ ∞ (M ∘ F.symm) F.target := hM.comp hInv hMaps
  have hZF : ContDiffOn ℝ ∞ (Z ∘ F.symm) F.target := hZ.comp hInv hMaps
  have hA : ContDiffOn ℝ ∞ A F.target := hP.comp hInv hMaps
  have hScale : ContDiffOn ℝ ∞ (fun q => 2*(-1/s)*w q) F.target :=
    contDiffOn_const.mul hw
  have hScaleNe (q : QuotientPoint) (hq : q ∈ F.target) : 2*(-1/s)*w q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero (by norm_num) hs.ne')) (hwPos q hq).ne'
  have hB : ContDiffOn ℝ ∞ B F.target :=
    (hScale.inv hScaleNe).smul (hMF.clm_comp hZF)
  have hC : ContDiffOn ℝ ∞ C F.target := (hw.inv fun q hq => (hwPos q hq).ne').smul hMF
  refine ⟨F,h₀,hSource,hTarget,hF,hInv,hFirst,hInvFirst,β,hβ,hDer,hDiag,
    ε,hε,hSquare,hGraph,A,B,C,hA,hB,hC,?_⟩
  intro p hp
  simp only [A,B,C,w,F.left_inv hp, and_self]

end QG.Scalar.Laboratory
