import QG.Scalar.Dynamics.Einstein.Response.ResponseColour
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveCuts
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveLinear
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveFree
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveDrift
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveStep
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveSmall
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! A marked addition with both changes of coordinates and the
intervening signed free flight, on the common ball. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation)
open private toEnergy_add toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c} {L : ℕ → ℝ}

private theorem response_step_cuts {w : Realized c} {S : Sectors w.H} {U : Unitary w.H w.H}
    {A : Shear c} {x p g : ℕ → ℝ → Amp} {z : Label} {T : ℝ}
    (hL : Tendsto L atTop atTop)
    (hp : ResponseCurve (responseRoot W ∘ L) p)
    (hg : ResponseCurve (responseRoot W ∘ L) g) :
    let G := responseRoot W ∘ L
    let a := fun n u => x n u + u • amplitude c.hbar z
    let d := fun n u => scaleKickCentre A (L n) (a n u)
    let q := fun n u => freeFlight T (p n u)
    let y := fun n u => responseUndo A (L n) (g n u)
    ResponseCurve G a → ResponseCurve G d → ResponseCurve G q → ResponseCurve G y →
    ResponseQuadratic a p → ResponseQuadratic q y →
    (∀ b : ℕ → ℝ, (∀ᶠ n in atTop, |b n| ≤ responseWidth (G n) / 2) →
      ResponseTurn w S U L (fun n t => d n (b n+t)) (fun n t => p n (b n+t))) →
    (∀ b : ℕ → ℝ, (∀ᶠ n in atTop, |b n| ≤ responseWidth (G n) / 2) →
      ResponseTurn w S U.symm L (fun n t => q n (b n+t)) (fun n t => g n (b n+t))) →
    ResponseCurveStep w A S U L (fun n => responseWidth (G n) / 2) x z T y := by
  intro G a d q y ha hd hq hy hin hout hIn hOut
  obtain ⟨K,hK,hParticle⟩ := hp.particle c hL
  refine ⟨K,hK,fun b hb => ?_⟩
  have hOpen : ∀ᶠ n in atTop, |b n| < responseWidth (G n) :=
    hb.mono fun n hn => hn.trans_lt (half_lt_self (response_width_pos (response_root_one W _)))
  obtain ⟨hSmall,hSize⟩ := hParticle hOpen
  refine ⟨fun n t => toEnergy c (p n (b n+t)),(hp.cut_labels c hL hOpen).1,hSmall,hSize,?_,?_⟩
  · have hStart : (fun n t => toEnergy c (x n (b n+t)) + energyData c ((b n+t) • z)) =
        fun n t => toEnergy c (a n (b n+t)) := by
      funext n t
      simp only [a,energyData,amplitude_smul_label,toEnergy_add]
    rw [hStart]
    exact response_curve_forward (A := A) (L := L) (x := a) (p := p) ha hd hp hin
      hL hOpen (hIn b hb)
  · have hFlight : (fun n t => freeFlight T (toEnergy c (p n (b n+t)))) =
        fun n t => toEnergy c (q n (b n+t)) :=
      funext fun _ => funext fun _ => (toEnergy_flight c T _).symm
    rw [hFlight]
    exact response_curve_backward (A := A) (L := L) (x := g) (p := q) (U := U)
      hq hg hy hout hOpen (hOut b hb)

theorem ResponseColour.step (h : ResponseColour Z F) (hF : NewtonLocalRotation Z F)
    (A : Shear c) (hL : Tendsto L atTop atTop) (x : ℕ → ℝ → Amp)
    (hx : ResponseCurve (responseRoot W ∘ L) x) (z : Label) (T : ℝ) :
    ∃ y, ResponseCurve (responseRoot W ∘ L) y ∧
      ResponseCurveStep (base c) A completedSectors Z.inner.map L
        (fun n => responseWidth (responseRoot W (L n)) / 2) x z T y := by
  let G := responseRoot W ∘ L
  have hG (n) : 1 ≤ G n := response_root_one W (L n)
  let a (n : ℕ) (u : ℝ) := x n u + u • amplitude c.hbar z
  have ha : ResponseCurve G a := hx.kick hG c z
  have hd := ha.shear A hG hL
  have h₁ : ResponseQuadratic a (fun n u => scaleKickCentre A (L n) (a n u)) :=
    ha.shear_quadratic A hG hL
  obtain ⟨p,hp,h₂,hIn⟩ := h.pair hF hL true hd
  have hq := hp.flight T
  obtain ⟨g,hg,h₃,hOut⟩ := h.pair hF hL false hq
  have hy := hg.undo A hG hL
  have h₄ : ResponseQuadratic g (fun n u => responseUndo A (L n) (g n u)) :=
    hg.undo_quadratic A hG hL
  exact ⟨_,hy,response_step_cuts (w := base c) (S := completedSectors) (U := Z.inner.map)
    (A := A) (x := x) (z := z) (T := T) hL hp hg ha hd hq hy
    (h₁.trans h₂ hG ha hd hp) (h₃.trans h₄ hG hq hg hy) hIn hOut⟩

end QG.Scalar.Dynamics.Einstein
