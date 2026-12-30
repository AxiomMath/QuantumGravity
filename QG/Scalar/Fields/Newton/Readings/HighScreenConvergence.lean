import QG.Scalar.Fields.Newton.Readings.HighScreenFlow
import QG.Scalar.Fields.Newton.Readings.HighScreenLimit
import QG.Scalar.Fields.Newton.Readings.HighTangentExit

/-! Restoration of the measured clock on a shrinking family of signed
flights. Moving dates suffice for the annular response, and convergence
of dates gives the fitted tangent at the corresponding exit. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (screenTangent freeCutTangent)
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint tangentComp TangentBound)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "EndJ[" c "]" => Module.End ℂ (movingEnergyCore J[c])
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The same bounded equation supplies the fitted tangent on the
radiation letter and the direct annular tests on the particle cut. -/
theorem high_screen_convergence {c : Constants} {A : ℕ → ℝ → EndJ[c]}
    {V : ℕ → Auto} {W : ℕ → Tangent} {s ε : ℕ → ℝ}
    (hSmall : Tendsto (fun n => ε n * |s n|) atTop (𝓝 0))
    (hW : ∀ᶠ n in atTop, ∃ H : HighScreenFlow c (s n) (A n) (V n), W n = H.tangent ∧
      ‖H.T.symm.toContinuousLinearMap‖ ≤ 2 ∧ |H.p (s n) - s n| ≤ ε n * |s n| ∧
      ∀ x, ∀ hx : AmpCore c x,
        ‖H.T.symm (amplitudePoint hx.2) - amplitudePoint hx.2‖ ≤
          |s n| * 2 * (|-1/c.hbar| * Real.sqrt c.hbar * (8 * ε n * xNorm 1 x))) :
    (∀ᶠ n in atTop, TangentBound 2 (W n)) ∧
    (∀ g, Annular g → Tendsto (fun n => normAmp ((W n).direct g - freeFlight (s n) g))
      atTop (𝓝 0)) ∧
    ∀ {t : ℝ}, Tendsto s atTop (𝓝 t) → FittedTangentAt completedSectors V atTop := by
  classical
  let good n := ∃ H : HighScreenFlow c (s n) (A n) (V n), W n = H.tangent ∧
    ‖H.T.symm.toContinuousLinearMap‖ ≤ 2 ∧ |H.p (s n) - s n| ≤ ε n * |s n| ∧
    ∀ x, ∀ hx : AmpCore c x,
      ‖H.T.symm (amplitudePoint hx.2) - amplitudePoint hx.2‖ ≤
        |s n| * 2 * (|-1/c.hbar| * Real.sqrt c.hbar * (8 * ε n * xNorm 1 x))
  have select (n : ℕ) : ∃ p : ℝ, ∃ T : amplitudeSpace ≃L[ℝ] amplitudeSpace,
      ∃ hT : ∀ u v, (⟪T u,T v⟫_ℂ).im = (⟪u,v⟫_ℂ).im, good n →
        W n = tangentComp (screenTangent T hT) (freeCutTangent p) ∧
        (let U := (V n).trans (translations (base c).F.charge c.hbar (-p,0)).symm
         ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
           T (amplitudePoint hf) = amplitudePoint hg →
           ∀ v, completedSectors.displacement g (U v) = U (completedSectors.displacement f v)) ∧
        ‖T.symm.toContinuousLinearMap‖ ≤ 2 ∧ |p - s n| ≤ ε n * |s n| ∧
        ∀ x, ∀ hx : AmpCore c x, ‖T.symm (amplitudePoint hx.2) - amplitudePoint hx.2‖ ≤
          |s n| * 2 * (|-1/c.hbar| * Real.sqrt c.hbar * (8 * ε n * xNorm 1 x)) := by
    by_cases hn : good n
    · obtain ⟨H,he,hH⟩ := hn
      exact ⟨H.p (s n),H.T,H.symplectic,fun _ => ⟨he,H.covariance,hH⟩⟩
    · exact ⟨0,ContinuousLinearEquiv.refl ℝ amplitudeSpace,fun _ _ => rfl,fun h => (hn h).elim⟩
  choose p T hT h using select
  have hChoice := hW.mono fun n hn => h n hn
  have hp : Tendsto (fun n => p n - s n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
      (hChoice.mono fun _ hn => hn.2.2.2.1) hSmall
  have hTest (x : Amp) (hx : AmpCore c x) :
      Tendsto (fun n => ‖(T n).symm (amplitudePoint hx.2) - amplitudePoint hx.2‖) atTop (𝓝 0) := by
    let C := 16 * |-1/c.hbar| * Real.sqrt c.hbar * xNorm 1 x
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using hSmall.mul_const C)
    filter_upwards [hChoice] with n hn
    refine (hn.2.2.2.2 x hx).trans_eq ?_
    dsimp only [C]
    ring
  refine ⟨?_,high_screen_limit hT (hChoice.mono fun _ hn => hn.1)
    (hChoice.mono fun _ hn => hn.2.2.1) hp hTest,?_⟩
  · filter_upwards [hW] with n hn
    obtain ⟨H,he,hBound,_⟩ := hn
    exact he.symm ▸ H.bound hBound
  · intro t ht
    have hDate : Tendsto p atTop (𝓝 t) := by
      simpa only [sub_add_cancel,zero_add] using hp.add ht
    apply high_tangent_exit (c := c) (T := T) hDate
    · exact hChoice.mono fun n hn => ⟨hT n,hn.2.1,hn.2.2.1⟩
    · intro x hx
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [dist_eq_norm]
      exact hTest x hx

end QG.Scalar.Fields
