import QG.Scalar.Scattering.Trees.Vertices.FastFiveSplice
import QG.Scalar.Scattering.Clustering.FastSixBands
import QG.Scalar.Scattering.Clustering.FastFlowCorrection
import QG.Scalar.Scattering.Clustering.FastShiftChannels
import QG.Scalar.Scattering.Clustering.FastShiftSpectator
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGateIdentity

/-! The insertion between a first shifted column and the opposite
unshifted trial. At count three the spectator would have to be both
a soft and a hard tensor, leaving only the ordinary six-leg form. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- The only two occupation pairs from one hard shift. In the equal
occupation case a common physical radius strictly separates the
possible tensor spectators. -/
def FastSixChannels (x : Realized c) (u v : x.H.E) : Prop :=
  (x.F.number.P {2} u = u ∧ x.F.number.P {4} v = v) ∨
  (x.F.number.P {3} u = u ∧ x.F.number.P {3} v = v ∧
    ∃ r : ℝ, (∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 →
      ∀ j, i j ≠ sc → ‖c.hbar • k j‖ < r) ∧
      (∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 →
        ∀ j, i j ≠ sc ∧ r ≤ ‖c.hbar • k j‖))

private theorem fastSix_free {u v : x.H.E} (h : FastSixChannels x u v) (t : ℝ) :
    FastSixChannels x (x.F.free t u) (x.F.free t v) := by
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv,r,hs,hh⟩
  · exact .inl ⟨fastSharp_free hu t, fastSharp_free hv t⟩
  · exact .inr ⟨fastSharp_free hu t, fastSharp_free hv t, r, fastShift_soft_free x t hs,
      fastShift_hard_free x t hh⟩

private theorem fastSix_cut {E : ℝ} (hEB : E < B)
    (hcap : E ≤ c.mass * Real.exp (-(((4 : ℕ) : ℝ)^2))) {u v : x.H.E}
    (hu : boundedEnergy x E u) (hv : boundedEnergy x E v) (h : FastSixChannels x u v) :
    (finiteCount x 4 u ∧ LowerClock.cut x B 4 u = u) ∧
    (finiteCount x 4 v ∧ LowerClock.cut x B 4 v = v) := by
  have cut (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 4) {w : x.H.E} (he : boundedEnergy x E w)
      (hw : x.F.number.P {(i : ℝ)} w = w) :
      finiteCount x 4 w ∧ LowerClock.cut x B 4 w = w := by
    have hc := finiteCount_mono hi' (fastSharp_finite hw)
    exact ⟨hc,(Fields.rareReturn_lowerGate_eq_of_fixedCount hEB hcap he hc
      (fun _ hn => fastSharp_other hw (by omega))).1⟩
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂,_⟩
  · exact ⟨cut 2 le_rfl (by decide) hu (by simpa using h₁),
      cut 4 (by decide) le_rfl hv (by simpa using h₂)⟩
  · exact ⟨cut 3 (by decide) (by decide) hu (by simpa using h₁),
      cut 3 (by decide) (by decide) hv (by simpa using h₂)⟩

/-- Cubic price at a common energy ceiling, simultaneously for every
free origin, without a loss in the power. -/
theorem fastSix_insertion (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {E : ℝ}, 0 < E → E ≤ η → ∀ {u v : x.H.E},
      boundedEnergy x E u → boundedEnergy x E v → FastSixChannels x u v →
        FastFlowSmallPair L.insert (C * E^3 * ‖u‖ * ‖v‖) u v := by
  obtain ⟨G⟩ := hp.gated
  obtain ⟨C,hC,hprice⟩ := fastSix_bands_bound p A ϑ d G.energy h.ratio_eq h.mark_radius hp.rows
  refine ⟨min (B/2) (c.mass * Real.exp (-(((4 : ℕ) : ℝ)^2))),
    lt_min (half_pos G.energy.1) (mul_pos (planck_pos c) (Real.exp_pos _)), C, hC, ?_⟩
  intro E hE hsmall u v hu hv hchannels t y hy
  have hEB := (hsmall.trans (min_le_left _ _)).trans_lt (half_lt_self G.energy.1)
  have hvertex : c.vertex * E ≤ 1 := by
    have hev := hEB.trans (G.energy.2.trans_le (min_le_right _ _))
    rw [← one_div] at hev
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ (vertex_pos c)).mp hev).le
  have hu' := lowerClock_free_boundedEnergy t hu
  have hv' := lowerClock_free_boundedEnergy t hv
  have hc := fastSix_free hchannels t
  obtain ⟨⟨hnu,hcu⟩,hnv,hcv⟩ := fastSix_cut hEB (hsmall.trans (min_le_right _ _)) hu' hv' hc
  obtain ⟨hdom,hsum⟩ := fastSplice_cut hcu hcv (L.lifted 4 E _ _ y hu' hv' hnu hnv hy)
  rw [← free_norm t u, ← free_norm t v]
  refine hprice hE hvertex _ _ hu' hv' hcu hcv ?_ _ hsum
  rcases hc with hh | ⟨h₁,h₂,r,hs,hh⟩
  · exact .inl hh
  · refine .inr ⟨h₁,h₂,fun j => ?_⟩
    exact fastShift_spectator_zero p ϑ (w := some (ActiveBands.width d j))
      (ActiveBands.width_bounds d j) _ _ _ hs hh
      (hdom j 3 (by decide) 3 (by decide) 1 (by decide))

end QG.Scalar.Scattering
