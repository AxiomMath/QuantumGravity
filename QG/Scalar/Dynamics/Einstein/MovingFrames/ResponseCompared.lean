import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLocalComparison
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcInsertion
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseEvolutionSteps
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAligned
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveIncrement

/-! `sp:II:scaled-time`. Take both signed differences on a common shell set. The reverse
comparison uses the same propagators from the terminal date back to zero. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1

variable {s : ResponseScale} {I : ℕ → Finset ℕ} {x : ℕ → ℝ → Amp}
    {f : ℕ → ℝ → ℝ → Amp} {b : ℕ → ℝ} {z : Bool} {t : ℝ}

include Y in
theorem ResponseArc.compared_steps (h : ResponseArc cube Z.window W I s.L x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ) (ha : 0 < a)
    (hI : ∀ n, MiddleKeepTo Z.window.d z (s.L n^(W.stage (s.L n))) (I n))
    (ht : t ∈ Icc (-1:ℝ) 1)
    (hb : ∀ᶠ n in atTop, |b n| ≤ responseWidth (responseRoot W (s.L n)) / 2)
    (k : ℕ) (hk : 1 ≤ k) :
    let U := fun n v => responseLocalTurn ((F z).flow ((-1/c.hbar)*t))
      (s.L n) (x n (b n+v)) (f n (b n+v) t)
    let u := fun n => ((s.L n)^k)⁻¹
    ResponseComparedSteps (base c).F.energy s k (fun n => U n 0)
      (fun n => U n (u n)) (fun n => U n (-u n)) := by
  intro U u
  change ResponseComparedSteps Ec₀ s k (fun n => U n 0) (fun n => U n (u n))
    (fun n => U n (-u n))
  have hu : ∀ᶠ n in atTop, 0 ≤ u n ∧
      |b n| + |u n| < responseWidth (responseRoot W (s.L n)) := by
    filter_upwards [hb,response_step_window s hk,
      response_increment_inside (fun n => response_root_one W (s.L n)) s.large
        (response_root_slow W s.large)] with n hn hs hi
    exact ⟨hs.1,hi _ _ hn hs.2⟩
  have h₀ := hu.mono fun n hn => (le_add_of_nonneg_right (abs_nonneg (u n))).trans_lt hn.2
  have h₁ := hu.mono fun n hn => (abs_add_le (b n) (u n)).trans_lt hn.2
  have h₂ := hu.mono fun n hn => (abs_add_le (b n) (-u n)).trans_lt
    (by rw [abs_neg]; exact hn.2 : |b n| + |-u n| < responseWidth (responseRoot W (s.L n)))
  obtain ⟨_,T,V,hV,he,hT⟩ := h.local_comparison Y hF hδ ha hI ht h₀
  obtain ⟨_,A,P,hP,hp,hA⟩ := h.local_comparison Y hF hδ ha hI ht h₁
  obtain ⟨_,B,M,hM,hm,hB⟩ := h.local_comparison Y hF hδ ha hI ht h₂
  let D : ResponseDynamics Ec₀ Jc t := ⟨T,V,hT.mono fun _ hn => hn.1,hV⟩
  let X : ResponseDynamics Ec₀ Jc t := ⟨A,P,hA.mono fun _ hn => hn.1,hP⟩
  let Y' : ResponseDynamics Ec₀ Jc t := ⟨B,M,hB.mono fun _ hn => hn.1,hM⟩
  obtain ⟨hL,hR,hSum⟩ := h.insertions (s := s) Z.scheduled
    (fun n i hi => ((hI n i).mp hi).2) ht hu
    (hT.mono fun _ hn => hn.2) (hA.mono fun _ hn => hn.2) (hB.mono fun _ hn => hn.2)
  simp only [U,add_zero]
  refine ⟨_,_,_,he,hp,hm,fun {v} hv => ⟨?_,?_⟩⟩
  · exact D.steps (s := s) (k := k) X Y' hL hR hSum left_mem_uIcc right_mem_uIcc hv
  · intro ε hε
    have hr := D.steps (s := s) (k := k) X Y' hL hR hSum right_mem_uIcc left_mem_uIcc hv
    filter_upwards [hr ε hε,hT,hA,hB] with n hn hd hx hy
    rw [hd.1.reverse 0 t,hx.1.reverse 0 t,hy.1.reverse 0 t]
    exact hn

end QG.Scalar.Dynamics.Einstein
