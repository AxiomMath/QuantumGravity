import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabMoment
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitBoundedShear
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuFlight
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCompactDrift

/-! `sp:II:dy:hits`. One compact laboratory extension covers the quadratic drift in both
directions, before taking the energy representative. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096


theorem orbit_menu_drift {c : Constants} (A : Shear c) :
    ∃ G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
    (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
    ∀ {L : ℕ → ℝ} {x : ℕ → Amp}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
      BroadEntry c L (fun _ => 1) x →
      BroadLabImage G L x (fun n => scaleKickCentre A (L n) (x n)) ∧
      BroadLabImage G L x (fun n => toAmp c (toEnergy c (responseUndo A (L n) (x n)))) := by
  let drift (f : Amp) := ampLp (weightAmp (labelWeight 2)
    (responseLargeKickCenterLabel A (show (0:ℝ) < 1 from zero_lt_one) f - f))
  let D (n : ℕ) (H : Set RealFrameAmbient) := {v | ∃ f : Amp, Amplitude f ∧
    (∀ m, Amplitude (weightAmp (labelWeight m) f)) ∧
    ampLp (weightAmp (labelWeight 2) f) ∈ H ∧
    normAmp (weightAmp (labelWeight 6) f) ≤ (n:ℝ)^3 ∧ drift f = v}
  let G (n : ℕ) (H : Set RealFrameAmbient) :=
    {z | ∃ x ∈ H ∪ D n H, ∃ y ∈ H ∪ D n H, z = x + y ∨ z = x - y}
  refine ⟨G,fun n H hH => broad_menu_add (hH.union (broad_compact_drift A hH ((n:ℝ)^3))),?_⟩
  intro L x hL hl hx
  have both : ∀ᶠ n in atTop, ∀ H : Set RealFrameAmbient, broadLabRead (L n) (x n) ∈ H →
      broadLabRead (L n) (scaleKickCentre A (L n) (x n)) ∈ G ⌈L n⌉₊ H ∧
      broadLabRead (L n) (toAmp c (toEnergy c (responseUndo A (L n) (x n)))) ∈ G ⌈L n⌉₊ H := by
    filter_upwards [orbit_lab_moment hL hx,hL.eventually_ge_atTop 1,
      orbit_lab_round hL (orbit_bounded_undo A hL hl hx)] with n h hl₁ he H hH
    let u := dilate (L n) (L n • x n)
    have hD : drift u ∈ D ⌈L n⌉₊ H := ⟨u,h.1,h.2.1,hH,h.2.2,rfl⟩
    have hit := broad_lab_impulse A hl₁ 0 (0:Label) (hx.input.valid n) (hx.input.weighted n)
    have hz : broadLabRead (L n) 0 = 0 := by
      have hZero : weightAmp (labelWeight 2) (dilate (L n) (L n • (0:Amp))) = 0 := by
        funext k i
        simp [dilate, weightAmp]
      rw [broadLabRead,hZero,ampLp_zero]
    rw [he]
    refine ⟨⟨_,Or.inl hH,_,Or.inr hD,Or.inl ?_⟩,⟨_,Or.inl hH,_,Or.inr hD,Or.inr hit.2.1⟩⟩
    have eq : broadLabRead (L n) (scaleKickCentre A (L n) (x n)) =
        broadLabRead (L n) (x n) + broadLabRead (L n) 0 + drift u := by
      simpa only [broadLabRead,drift,u,zero_smul,add_zero] using hit.1
    rwa [hz,add_zero] at eq
  exact ⟨both.mono fun _ h H hh => (h H hh).1,both.mono fun _ h H hh => (h H hh).2⟩

end QG.Scalar.Dynamics.Einstein
