import QG.Scalar.Scattering.Radial.RadialMotionFlow
import QG.Scalar.Scattering.Radial.RadialMotionUpperCore
import QG.Scalar.Scattering.Radial.RadialMotionSpectator
import QG.Scalar.Scattering.Radial.RadialMotionActiveMask
import QG.Scalar.Scattering.Radial.RadialMotionActive
import QG.Scalar.Scattering.Radial.RadialMotionEntry
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostPair
import QG.Scalar.Scattering.PairComparison.PairBandSupport
import QG.Canonical.RadialPulse

/-! The original quartic occurs in both exponents. In the second
exponent the total transform acts on the entire Fock column, outside
the masked pairing. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical RadialDelay RadialPulse

variable {c : Constants} {x : Realized c} {A : CollisionData} {p : Packets x}
    {ϑ : LogMass.Cutoff} {M : RadialDelay.UpperMesh} {d : Design c M}
    (S : RadialMotion)

private theorem quartic (p : Packets x) (A : CollisionData) :
    S.EntryInvariant p (pairKernel A c false) :=
  S.entry_sum p le_rfl le_rfl _ (pairKernel_reflections A c false)
    (fun L _ k l hk _ => pairKernel_boost A c false L k l
      (ordinary_total_future_of_mass_pos k hk.2))
    (activeBands_offPairPoles p 2 2 le_rfl le_rfl)

private theorem star_motion (k : ℕ) (i : ℤ) {u v : x.H.E} {a b : ℂ}
    (ha : RadialPulse.star A p ϑ d k i u v a)
    (hb : RadialPulse.star A p ϑ d k i (S.act x u) (S.act x v) b) :
    b = S.scalar a := by
  dsimp only [RadialPulse.star] at ha hb
  rw [S.Pna_commute x d (2+k) i u, S.Pna_commute x d (2+k) i v] at hb
  rw [ha.2,hb.2]
  exact S.lifted_motion (masked_invariant d (2+k)
    (active_invariant (S.quartic p A) le_rfl le_rfl ϑ (w := none) trivial)) ha.1 hb.1

private theorem circle_motion (Y : Pulse A p ϑ d) (k : ℕ) (i : ℤ)
    {u v : x.H.E} {a b : ℂ}
    (ha : circle A p d Y.total.op k i u v a)
    (hb : circle A p d Y.total.op k i (S.act x u) (S.act x v) b) :
    b = S.scalar a := by
  let D := Pna x d (2+k) i * (1 - Lna x d (2+k) i)
  have hd (w : x.H.E) : D (S.act x w) = S.act x (D w) := by
    change Pna x d (2+k) i (S.act x w - Lna x d (2+k) i (S.act x w)) =
      S.act x (Pna x d (2+k) i (w - Lna x d (2+k) i w))
    rw [S.Lna_commute x d (2+k) i w, ← S.act_sub, S.Pna_commute]
  dsimp only [circle] at ha hb
  rw [hd u, hd v, S.carrier_commute, S.carrier_commute] at hb
  have hQ : S.PairInvariant c (masked d (2+k) (RadialForms.entry p (pairKernel A c false)))
      (maskedDomain d (2+k) (RadialForms.readable p (pairKernel A c false))) :=
    masked_invariant d (2+k) (entry_invariant (S.quartic p A))
  rw [ha.2.2, hb.2.2, S.lifted_motion hQ ha.1 hb.1,
    S.lifted_motion hQ ha.2.1 hb.2.1, map_div₀, map_sub, map_ofNat]

private theorem pieces_motion {law : ℕ → ℤ → x.H.E → x.H.E → ℂ → Prop}
    (h : ∀ k i {u v : x.H.E} {a b : ℂ}, law k i u v a →
      law k i (S.act x u) (S.act x v) b → b = S.scalar a)
    {N : ℕ} {u v : x.H.E} {a b : ℂ} (ha : pieces law N u v a)
    (hb : pieces law N (S.act x u) (S.act x v) b) : b = S.scalar a := by
  obtain ⟨r,hr,hr'⟩ := ha
  obtain ⟨q,hq,hq'⟩ := hb
  exact hq'.unique ((S.scalar_sum hr').congr_fun fun z => h z.1 z.2 (hr _ _) (hq _ _))

theorem pulse_commute (Y : Pulse A p ϑ d) (v : x.H.E) :
    Y.apply (S.act x v) = S.act x (Y.apply v) := by
  have h₁ := S.flow_commute Y.first Y.activeStar
    (fun _ _ _ _ _ _ _ _ _ _ ha hb =>
      S.pieces_motion (law := RadialPulse.star A p ϑ d) (fun k i => S.star_motion k i) ha hb)
  have h₂ := S.flow_commute Y.second Y.delayed
    (fun _ _ _ _ _ _ _ _ _ _ ha hb =>
      S.pieces_motion (law := circle A p d Y.total.op) (fun k i => S.circle_motion Y k i) ha hb)
  change Y.second.run (-1) (Y.first.run 1 (S.act x v)) = _
  rw [h₁,h₂]
  rfl

end QG.Scalar.Scattering.RadialMotion
