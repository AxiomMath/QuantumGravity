import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFreeDirections
import QG.Scalar.Dynamics.Einstein.MarkedWords.ScreenTangent

/-! Restore the free flight in the physical cut tangent. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint tangentComp tangentBound_comp TangentBound)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The direct cut tangent applies the screened map and then the free
flight. The inverse applies the reversed flight before the screened inverse. -/
theorem high_screen_tangent (c : Constants) (p : ℝ)
    (V : Unitary completedHilbert completedHilbert) (T : amplitudeSpace ≃L[ℝ] amplitudeSpace)
    (hT : ∀ u v, (⟪T u, T v⟫_ℂ).im = (⟪u, v⟫_ℂ).im)
    (hCov : let U := V.trans (translations (base c).F.charge c.hbar (-p, 0)).symm
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        T (amplitudePoint hf) = amplitudePoint hg →
        ∀ v, completedSectors.displacement g (U v) =
          U (completedSectors.displacement f v)) :
    ImplementsCut completedSectors V (tangentComp (screenTangent T hT) (freeCutTangent p)) ∧
      (‖T.symm.toContinuousLinearMap‖ ≤ 2 →
        TangentBound 2 (tangentComp (screenTangent T hT) (freeCutTangent p))) := by
  let F : Unitary completedHilbert completedHilbert := translations (base c).F.charge c.hbar (-p, 0)
  let U := V.trans F.symm
  have hU : ImplementsCut completedSectors U (screenTangent T hT) :=
    screenTangent_implements T hT completedSectors U hCov
  have hF : ImplementsCut completedSectors F (freeCutTangent p) := by
    have hFree : F = responseFree (base c) p := by
      apply LinearIsometryEquiv.ext
      intro v
      exact translations_time (base c).F p v
    rw [hFree]
    exact freeCut_implements (x := base c) completedSectors rfl p
  have hRestore : U.trans F = V := by
    apply LinearIsometryEquiv.ext
    intro v
    change F (F.symm (V v)) = V v
    exact F.apply_symm_apply (V v)
  refine ⟨hRestore ▸ hU.trans hF, fun hInv => ?_⟩
  simpa only [mul_one] using tangentBound_comp
    (screenTangent_bound T hT (show (1 : ℝ) ≤ 2 by norm_num) hInv) (freeCutTangent_bound p)

end QG.Scalar.Fields
