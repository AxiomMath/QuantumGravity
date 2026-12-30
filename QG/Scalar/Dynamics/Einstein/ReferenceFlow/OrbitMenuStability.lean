import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedExit
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingJets

/-! Physical stability for two curves of the same conjugated finite equation. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.BH.RegularFlow
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- One physical entrance tolerance suffices for the full signed interval
when both strong-phase curves follow the same finite Hamiltonian. -/
theorem orbit_menu_stability {r d D V τ ε : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) (hV : 0 ≤ V) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {T : ℝ}, 0 ≤ T → T ≤ τ →
      ∀ {f : E → ℝ}, OrbitTrackingJets r D f →
      ∀ {y z : ℝ → Amp},
        (∀ t, |t| ≤ T → SmoothEnergy (y t) ∧ xNorm 6 (y t) ≤ r/2 ∧
          ∃ g : Amp, SmoothEnergy g ∧
            newtonPoint g = newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) ∧
            HasDerivAt (newtonPoint ∘ y) (newtonPoint (vectorField g)) t) →
        (∀ t, |t| ≤ T → SmoothEnergy (z t) ∧ xNorm 6 (z t) ≤ r/2 ∧
          ∃ g : Amp, SmoothEnergy g ∧
            newtonPoint g = newtonPoint (z t) + newtonGradient f (newtonPoint (z t)) ∧
            HasDerivAt (newtonPoint ∘ z) (newtonPoint (vectorField g)) t) →
        (∀ t, |t| ≤ T → d ≤ normAmp (z t)) →
        (∀ t, |t| ≤ T → ‖deriv (newtonPoint ∘ z) t‖ ≤ V) →
        normAmp (y 0 - z 0) ≤ η → ∀ t, |t| ≤ T → normAmp (y t - z t) ≤ ε := by
  obtain ⟨C, hC, segment⟩ := orbit_tracking_segment hr hd
  let δ := d/2
  let K := D * (C * (‖weakHilbert‖ * V) + V)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hδ : 0 < δ := half_pos hd
  let ε' := min (δ/2) ε
  obtain ⟨η, hη, control⟩ := newton_physical_stability_until
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK) hτ (lt_min (half_pos hδ) hε)
  refine ⟨min η (δ/2), lt_min hη (half_pos hδ), ?_⟩
  intro T hT hTτ f jets y z hY hZ hFloor hSpeed hInitial
  let F (x : E) := strongFree x + f x
  let p := newtonPoint ∘ y
  let q := newtonPoint ∘ z
  let dist (t : ℝ) := normAmp (y t - z t)
  have hF (x : E) : HasFDerivAt F (trialWeakPhasePair (x + newtonGradient f x)) x := by
    rw [map_add]
    exact (strongFree_hasFDerivAt x).fun_add (jets.pair x)
  have hDistance (t : ℝ) (ht : |t| ≤ T) : weakNorm (p t - q t) = dist t :=
    newton_point_distance ((hY t ht).1 2) ((hZ t ht).1 2)
  have hEntrance : weakNorm (p 0 - q 0) ≤ η :=
    (hDistance 0 (abs_zero.le.trans hT)).trans_le (hInitial.trans (min_le_left _ _))
  have chord (t : ℝ) (ht : |t| ≤ T) (hNear : dist t ≤ δ) :
      NewtonEnergyChord F (p t) (q t) (deriv q t) (2*K) := by
    let b := deriv q t
    have hV' : ‖b‖ ≤ V := hSpeed t ht
    have hb : weakNorm b ≤ ‖weakHilbert‖ * V := (weakHilbert.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hV' (norm_nonneg _))
    have hSeg := segment (hY t ht).1 (hZ t ht).1 (hY t ht).2.1 (hZ t ht).2.1 hNear (hFloor t ht)
    refine orbit_tracking_chord hK jets.pair jets.smooth ?_
    intro s hs x
    obtain ⟨hw, hBall, hPoint, hR⟩ := hSeg s hs
    obtain ⟨_, hFirst, R, hOne, hEq, hSecond⟩ := jets.estimates hw hBall
    have hx : newtonPoint (z t + s • (y t - z t)) = x := hPoint
    rw [← hx]
    refine ⟨fun v => (hFirst v).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hBall hD).trans hSmall) (weakNorm_nonneg _)), ?_⟩
    intro v
    have hCost := add_le_add (mul_le_mul (hR hOne hEq) hb (weakNorm_nonneg b) hC) hV'
    exact (hSecond b v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost hD)
      (weakNorm_nonneg _))
  have step (S : ℝ) (hS : 0 ≤ S) (hST : S ≤ T) (hNear : ∀ t, |t| ≤ S → dist t ≤ δ) :
      ∀ t, |t| ≤ S → dist t ≤ ε' := by
    suffices hWeak : ∀ t, |t| ≤ S → weakNorm (p t - q t) ≤ ε' by
      exact fun t ht => (hDistance t (ht.trans hST)).symm.trans_le (hWeak t ht)
    refine control hS (hST.trans hTτ) F p q hEntrance ?_
    intro t ht
    have htT := ht.trans hST
    obtain ⟨_, _, g, hg, hgRep, hp⟩ := hY t htT
    obtain ⟨_, _, h, hh, hhRep, hq⟩ := hZ t htT
    refine ⟨g, h, hg 2, hh 2, newton_vector_smooth hg 2, newton_vector_smooth hh 2,
      ?_, ?_, hp, hq.differentiableAt, ?_, chord t htT (hNear t ht)⟩
    · rw [hgRep]
      exact hF (p t)
    · rw [hhRep]
      exact hF (q t)
    · rw [hq.deriv, sub_self]
      simpa only [weakNorm, map_zero, norm_zero] using hη.le
  have hp : ContinuousOn p (Icc (-T) T) := by
    intro t ht
    obtain ⟨_, _, g, _, _, h⟩ := hY t (abs_le.mpr ht)
    exact h.continuousAt.continuousWithinAt
  have hq : ContinuousOn q (Icc (-T) T) := by
    intro t ht
    obtain ⟨_, _, g, _, _, h⟩ := hZ t (abs_le.mpr ht)
    exact h.continuousAt.continuousWithinAt
  have hc : ContinuousOn dist (Icc (-T) T) :=
    (weakHilbert.continuous.comp_continuousOn (hp.sub hq)).norm.congr fun t ht =>
      (hDistance t (abs_le.mpr ht)).symm
  have hZero : dist 0 < δ := (hInitial.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hStay := newton_signed_exit hc hc ⟨hZero, hZero⟩ (by
    intro S hS hST hNear t ht
    have hStrict := (step S hS.le hST (fun t ht => (hNear t ht).1) t ht).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ))
    exact ⟨hStrict, hStrict⟩)
  intro t ht
  exact (step T hT le_rfl (fun s hs => (hStay s hs).1.le) t ht).trans (min_le_right _ _)

end QG.Scalar.Dynamics.Einstein
