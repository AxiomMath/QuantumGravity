import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedExit
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingJets
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingUntil

/-! `sp:II:dy:fit-theorem`. Control the signed finite arc until first exit, with the chord
bound supplied on the weak neighbourhood. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel QG.Scalar.Laboratory Geometry.Dirichlet Canonical.BH.RegularFlow
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

variable {c : Constants} {a r T D : ℝ} {u : Amp} {q : ℝ → Amp}

private theorem tracking_continuous (ref : OrbitReference c a r T u q)
    {ρ : ℝ} {grad : Amp → Amp} {y : ℝ → Amp} {z : Amp}
    (sol : solves ρ grad z y T) :
    ContinuousOn (fun t => normAmp (y t - q t)) (Icc (-T) T) := by
  have hy : ContinuousOn (newtonPoint ∘ y) (Icc (-T) T) := by
    intro t ht
    exact (newton_point_derivative (solves_coordinates_hasDerivAt sol 2 t ht)).continuousAt.continuousWithinAt
  have h := (weakHilbert.continuous.comp_continuousOn (hy.sub ref.continuous)).norm
  exact h.congr fun t ht =>
    (newton_point_distance (sol.2 t ht).1.1 (ref.orbit.smooth t (abs_le.mpr ht) 2)).symm

/-- One tolerance for the physical entrance and the error of the
signed gradient along the exact trajectory suffices on the whole
closed interval. The actual equation need only satisfy its order-six
bound and identify the finite gradient on that interval. -/
theorem orbit_tracking (ref : OrbitReference c a r T u q)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {f : E → ℝ}, OrbitTrackingJets r D f → NewtonGradientAccuracy c q T f η →
      ∀ {ρ : ℝ} {grad : Amp → Amp} {y : ℝ → Amp} {z : Amp},
        solves ρ grad z y T → normAmp (y 0 - q 0) ≤ η →
        (∀ s, |s| ≤ T → xNorm 6 (y s) ≤ r/2 ∧ X 2 (grad (y s)) ∧
          newtonPoint (grad (y s)) = newtonPoint (y s) + newtonGradient f (newtonPoint (y s))) →
        ∀ s, |s| ≤ T → normAmp (y s - q s) ≤ ε := by
  obtain ⟨δ,hδ,K,hK,chord⟩ := orbit_tracking_near ref hr hD hSmall
  obtain ⟨η,hη,control⟩ := orbit_tracking_until ref hK hD (lt_min (half_pos hδ) hε)
  refine ⟨min η (δ/2),lt_min hη (half_pos hδ),?_⟩
  intro f jets accuracy ρ grad y z sol initial data
  let d t := normAmp (y t - q t)
  have hAcc : NewtonGradientAccuracy c q T f η :=
    fun t ht => (accuracy t ht).trans (min_le_left _ _)
  have step (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) (close : ∀ s, |s| ≤ t → d s ≤ δ) :
      ∀ s, |s| ≤ t → d s ≤ min (δ/2) ε := by
    have hSol : solves ρ grad z y t :=
      ⟨sol.1, fun s hs => sol.2 s (Icc_subset_Icc (neg_le_neg htT) htT hs)⟩
    apply control jets.pair (jets.regular hD hr₁).gradient hAcc ht htT hSol
      (initial.trans (min_le_left _ _))
    intro s hs
    have hsT := hs.trans htT
    obtain ⟨hSize,hX,hEq⟩ := data s hsT
    exact ⟨hX,hEq,chord jets s hsT (sol.2 s (abs_le.mp hsT)).2.1 hSize (close s hs)⟩
  have h₀ : d 0 < δ := (initial.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hc := tracking_continuous ref sol
  have hStay := newton_signed_exit hc hc ⟨h₀,h₀⟩ (by
    intro t ht htT h s hs
    have hStrict := (step t ht.le htT (fun s hs => (h s hs).1) s hs).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ))
    exact ⟨hStrict,hStrict⟩)
  intro t ht
  exact (step T ref.orbit.time le_rfl (fun s hs => (hStay s hs).1.le) t ht).trans (min_le_right _ _)

end QG.Scalar.Dynamics.Einstein
