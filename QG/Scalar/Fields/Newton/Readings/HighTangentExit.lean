import Mathlib.Topology.MetricSpace.UniformConvergence
import QG.Scalar.Fields.Newton.Readings.HighFreeTangent
import QG.Scalar.Geometry.Flow.CoreTangent
import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadMomentTangent

/-! Fitted tangents from inverse convergence on the smooth amplitude core. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint)
open private ampCore_dense_sequence from QG.Scalar.Geometry.Flow.CoreTangent
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

/-- The bounded inverse maps converge strongly from their smooth-core tests.
Composing the fitted interaction-frame tangent with the convergent free
flight restores the physical endpoint implementer. -/
theorem high_tangent_exit {c : Constants} {V : ℕ → Unitary completedHilbert completedHilbert}
    {p : ℕ → ℝ} {t : ℝ} {T : ℕ → amplitudeSpace ≃L[ℝ] amplitudeSpace}
    (hp : Tendsto p atTop (𝓝 t))
    (hGood : ∀ᶠ n in atTop,
      let U := (V n).trans (translations (base c).F.charge c.hbar (-(p n), 0)).symm
      (∀ u v, (⟪T n u, T n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im) ∧
      (∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        T n (amplitudePoint hf) = amplitudePoint hg →
        ∀ v, completedSectors.displacement g (U v) =
          U (completedSectors.displacement f v)) ∧
      ‖(T n).symm.toContinuousLinearMap‖ ≤ 2)
    (hTest : ∀ y, ∀ hy : AmpCore c y,
      Tendsto (fun n => (T n).symm (amplitudePoint hy.2)) atTop (𝓝 (amplitudePoint hy.2))) :
    FittedTangentAt completedSectors V atTop := by
  classical
  let F (n : ℕ) : Unitary completedHilbert completedHilbert :=
    translations (base c).F.charge c.hbar (-(p n), 0)
  let U (n : ℕ) : Unitary completedHilbert completedHilbert := (V n).trans (F n).symm
  let good (n : ℕ) : Prop :=
    (∀ u v, (⟪T n u, T n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im) ∧
    ‖(T n).symm.toContinuousLinearMap‖ ≤ 2
  let T' (n : ℕ) := if good n then T n else ContinuousLinearEquiv.refl ℝ amplitudeSpace
  have hEq : ∀ᶠ n in atTop, T' n = T n :=
    hGood.mono fun n hn => ite_eq_left (show good n from ⟨hn.1, hn.2.2⟩)
  have hAll (n : ℕ) :
      (∀ u v, (⟪T' n u, T' n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im) ∧
      ‖(T' n).symm.toContinuousLinearMap‖ ≤ 2 := by
    by_cases hn : good n
    · rw [show T' n = T n from ite_eq_left hn]
      exact hn
    · rw [show T' n = ContinuousLinearEquiv.refl ℝ amplitudeSpace from ite_eq_right hn]
      refine ⟨fun _ _ => rfl, ?_⟩
      change ‖ContinuousLinearMap.id ℝ amplitudeSpace‖ ≤ 2
      exact ContinuousLinearMap.norm_id_le.trans (by norm_num)
  have hClosed : IsClosed {u | Tendsto (fun n => (T' n).symm u) atTop (𝓝 u)} := by
    have hLipschitz (n : ℕ) : LipschitzWith 2 ((T' n).symm : amplitudeSpace → amplitudeSpace) := by
      apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
        (f := (T' n).symm.toContinuousLinearMap) (K := 2)
      exact (hAll n).2
    have hEquicont := (LipschitzWith.uniformEquicontinuous _ _ hLipschitz).equicontinuous
    exact hEquicont.isClosed_setOfPred_tendsto continuous_id
  have hInv (u : amplitudeSpace) : Tendsto (fun n => (T' n).symm u) atTop (𝓝 u) := by
    obtain ⟨f, hf, rfl⟩ := point_repr u
    obtain ⟨y, hy, hLimit⟩ := ampCore_dense_sequence (c := c) hf
    have hDense : Tendsto (fun m => amplitudePoint (hy m).2) atTop (𝓝 (amplitudePoint hf)) :=
      tendsto_subtype_rng.mpr ((ampLp_tendsto (fun m => (hy m).2) hf).mpr hLimit.2.2)
    refine hClosed.mem_of_tendsto hDense (.of_forall fun m => ?_)
    refine (hTest (y m) (hy m)).congr' (hEq.mono fun n he => ?_)
    exact congrArg (fun Q : amplitudeSpace ≃L[ℝ] amplitudeSpace =>
      Q.symm (amplitudePoint (hy m).2)) he.symm
  have hU : FittedTangentAt completedSectors U atTop := by
    refine ⟨T', LinearIsometryEquiv.refl ℂ amplitudeSpace, 2, fun n => (hAll n).1,
      hInv, .of_forall fun n => (hAll n).2, ?_⟩
    filter_upwards [hEq, hGood] with n he hn
    intro f g hf hg hPoint v
    exact hn.2.1 hf hg (by simpa only [he] using hPoint) v
  have hF : FittedTangentAt completedSectors F atTop :=
    high_free_tangent (x := base c) completedSectors rfl hp
  have hRestore : (fun n => (U n).trans (F n)) = V := by
    funext n
    apply LinearIsometryEquiv.ext
    intro v
    change F n ((F n).symm (V n v)) = V n v
    exact (F n).apply_symm_apply (V n v)
  rw [← hRestore]
  exact hU.trans hF

end QG.Scalar.Fields
