import QG.Boson.AmpSpace
import QG.ScalarModel.PilotSignals

/-! The signed time integral of a pulse in the amplitude Hilbert space. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Canonical.Stations
open ScalarModel QG.Boson

def impulseBound (g : ℝ → Amp) (h : ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ t, Amplitude (g t)) ∧ Integrable (fun t => (h t : ℂ) • ampLp (g t)) ∧
    ∃ f : Amp, Amplitude f ∧ ampLp f = (∫ t, (h t : ℂ) • ampLp (g t)) ∧ normAmp f ≤ M

theorem impulseBound_congr {g g' : ℝ → Amp} {h : ℝ → ℝ} {M : ℝ}
    (he : ∀ t, g t =ᵐ[volume] g' t) : impulseBound g h M ↔ impulseBound g' h M := by
  have transfer {u v : ℝ → Amp} (huv : ∀ t, u t =ᵐ[volume] v t)
      (H : impulseBound u h M) : impulseBound v h M := by
    obtain ⟨hu, hint, f, hf, heq, hM⟩ := H
    have hv (t : ℝ) : Amplitude (v t) := by
      refine ⟨fun j => (memLp_congr_ae ((huv t).mono fun k hk => congrFun hk j)).1 ((hu t).1 j), ?_⟩
      filter_upwards [(hu t).2, huv t] with k hk heq
      simpa only [← heq] using hk
    have heqLp : (fun t => (h t : ℂ) • ampLp (u t)) = fun t => (h t : ℂ) • ampLp (v t) :=
      funext fun t => congrArg ((h t : ℂ) • ·) (ampLp_congr (hu t) (hv t) (huv t))
    rw [heqLp] at hint heq
    exact ⟨hv, hint, f, hf, heq, hM⟩
  exact ⟨transfer he, transfer (fun t => (he t).symm)⟩

theorem impulse_norm {g : ℝ → Amp} {h : ℝ → ℝ} {f : Amp}
    (hf : Amplitude f) (he : ampLp f = (∫ t, (h t : ℂ) • ampLp (g t))) :
    normAmp f = ‖∫ t, (h t : ℂ) • ampLp (g t)‖ := by
  rw [← ampLp_norm hf, he]

theorem impulseBound_norm {g : ℝ → Amp} {h : ℝ → ℝ} {M : ℝ} (H : impulseBound g h M) :
    ‖∫ t, (h t : ℂ) • ampLp (g t)‖ ≤ M := by
  obtain ⟨f, hf, he, hM⟩ := H.2.2
  rwa [← impulse_norm hf he]

theorem impulseBound_pairing {g : ℝ → Amp} {h : ℝ → ℝ} {M : ℝ} {u f : Amp}
    (H : impulseBound g h M) (hu : Amplitude u) (hf : Amplitude f)
    (he : ampLp f = (∫ t, (h t : ℂ) • ampLp (g t))) :
    pairAmp u f = ∫ t, (h t : ℂ) * pairAmp u (g t) := by
  rw [← ampLp_inner hu hf, he]
  simpa only [innerSL_apply_apply, inner_smul_right, ampLp_inner hu (H.1 _)] using
    ((innerSL ℂ (ampLp u)).integral_comp_comm H.2.1).symm

end QG.Canonical.Stations
