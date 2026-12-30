import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcQuadratic
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTurn
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

/-! `sp:II:dy:local` and `sp:II:dy:scale-comparison`. The single-colour estimate concerns
the actual group, in the two moving frames of the same signed classical path. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation)
open private broad_flat_flow_inverse from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c} {L : ℕ → ℝ}

/-- The retained shells can be chosen once per colour, before the
incident curve, sign, base strength, annulus and graph order. -/
def ResponseColour (Z : Choice c C 25 η j₀ W) (F : Bool → NewtonLocalGroup c) : Prop :=
  ∀ L : ℕ → ℝ, Tendsto L atTop atTop → ∀ z, ∃ I : ℕ → Finset ℕ,
    ∀ {x f}, ResponseArc C Z.window W I L x f →
    ∀ t ∈ Icc (-1:ℝ) 1, ∀ b : ℕ → ℝ,
      (∀ᶠ n in atTop, |b n| ≤ responseWidth (responseRoot W (L n)) / 2) →
        ResponseTurn (base c) completedSectors ((F z).flow ((-1/c.hbar)*t)) L
          (fun n u => x n (b n+u)) (fun n u => f n (b n+u) t)

/-- Use the positive time in the order false, true. Reverse both
the order and the time for the return. -/
theorem ResponseColour.pair (h : ResponseColour Z F) (hF : NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (sign : Bool) {x : ℕ → ℝ → Amp}
    (hx : ResponseCurve (responseRoot W ∘ L) x) :
    ∃ y, ResponseCurve (responseRoot W ∘ L) y ∧ ResponseQuadratic x y ∧
      ∀ b : ℕ → ℝ, (∀ᶠ n in atTop, |b n| ≤ responseWidth (responseRoot W (L n)) / 2) →
        ResponseTurn (base c) completedSectors (if sign then Z.inner.map else Z.inner.map.symm)
          L (fun n u => x n (b n+u)) (fun n u => y n (b n+u)) := by
  let t : ℝ := if sign then 1 else -1
  have ht : t ∈ Icc (-1:ℝ) 1 := by unfold t; split <;> norm_num
  obtain ⟨I,hI⟩ := h L hL (!sign)
  obtain ⟨J,hJ⟩ := h L hL sign
  obtain ⟨f,hf⟩ := response_arc C Z.scheduled I hL hx
  have hy := hf.curve Z.scheduled hL ht
  obtain ⟨g,hg⟩ := response_arc C Z.scheduled J hL hy
  have hz := hg.curve Z.scheduled hL ht
  refine ⟨_,hz,(hf.quadratic Z.scheduled hL ht).trans (hg.quadratic Z.scheduled hL ht)
    (fun _ => response_root_one W _) hx hy hz,fun b hb => ?_⟩
  have hU : ((F (!sign)).flow ((-1/c.hbar)*t)).trans ((F sign).flow ((-1/c.hbar)*t)) =
      if sign then Z.inner.map else Z.inner.map.symm := by
    cases sign
    · change ((F true).flow ((-1/c.hbar)*(-1))).trans ((F false).flow ((-1/c.hbar)*(-1))) =
        Z.inner.map.symm
      rw [mul_neg_one,broad_flat_flow_inverse,broad_flat_flow_inverse,hF.1]
      rfl
    · change ((F false).flow ((-1/c.hbar)*1)).trans ((F true).flow ((-1/c.hbar)*1)) = Z.inner.map
      rw [mul_one,hF.1]
  exact (congrArg (fun U : Unitary completedHilbert completedHilbert =>
    ResponseTurn (base c) completedSectors U L (fun n u => x n (b n+u))
      (fun n u => g n (b n+u) t)) hU).mp ((hI hf t ht b hb).trans (hJ hg t ht b hb))

end QG.Scalar.Dynamics.Einstein
