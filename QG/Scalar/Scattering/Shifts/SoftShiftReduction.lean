import QG.Scalar.Scattering.Shifts.SoftShiftDated
import QG.Scalar.Scattering.Shifts.SoftShiftOutgoing
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardMargins
import QG.Scalar.Scattering.Collision.Mixed.MixedCollisionChoice

/-! The only unmarked soft error left is the difference between the
incoming raised quartic and the angular integral of its predicted limit. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start τ : ℝ}
    {w : Field x} {z : Residues p f w} {U V : Set (Shell 2)}

private theorem softShift_insert_error {Z X L H Y T S b : ℂ} {ε : ℝ}
    (hz : ‖Z - (X + (L - H)) / b‖ < ε/3)
    (hx : ‖X/b + T - Y - S‖ < ε/3) (hy : ‖H/b - Y‖ < ε/3) :
    ‖Z - S - (L/b - T)‖ < ε := by
  rw [show Z - S - (L/b - T) =
    (Z - (X + (L - H))/b) + (X/b + T - Y - S) - (H/b - Y) by rw [add_div,sub_div L]; abel]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add ((norm_add_le _ _).trans_lt (add_lt_add hz hx))
    hy).trans_eq (by ring))

/-- On the selected adjusted collision and its own lower clock, the
unmarked hard bound is complete. The soft comparison retains one
incoming spectator term and its predicted angular value. -/
theorem RadialRegistration.Calibrated.soft_incident_reduction
    (D : SmoothMixedCollision c A τ) (h : Calibrated p (adjusted A D.adjustment) f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (P : RadialProduct.Data p (adjusted A D.adjustment) f) (hp : LowerClockPrescription P.low)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (m : Ends z) (hUV : Hard U V) {F} (hF : SmoothPackets c F U)
    {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F,
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        hardError m none none u y (a n) (some (t n)) < ε * a n ^ 2) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        let X := p.trial (a n) u
        let Y := p.inject 3 (softPacket (a n) v)
        let J := delayFreeConjugate x (hardShiftGatedRaising P.low.shifts.small.1 hp.half)
        let Z := transition m none none (rescalePacket (a n) u) (softPacket (a n) v) (some (t n))
        ‖Z / ((a n ^ 3 : ℝ) : ℂ) - softRead v (formed c (a n) (some (t n)) u) -
          (datedInsertion P.low.insert (t n) (J (t n).incoming X) Y / ((a n ^ 3 : ℝ) : ℂ) -
            softRead v (softIncidentShift c (a n) (t n).incoming u))‖ < ε := by
  obtain ⟨δ,hδ,G,Q,hGQ,hG,hQ,_⟩ := softHardMargins hUV
  have huG : U ⊆ G := fun u hu => hG u hu u ((dist_self _).trans_le hδ.le)
  have hHQ : Hard U Q := by
    obtain ⟨_,hc,d,hd,hi,ho,hp⟩ := hGQ
    exact ⟨hUV.1,hc,d,hd,fun u hu => hi u (huG hu),ho,fun u hu => hp u (huG hu)⟩
  have h₃ : 0 < ε/3 := by positivity
  have hz := h.soft_unmarked he P hp hgain D.solution.chargePrice m hUV hF (R := R) hr ht h₃
  have hy := softShift_outgoing P.low hp D.solution.chargePrice hUV hHQ hδ hQ hF hr hR.le ht h₃
  have hx := softRadial_formed P.low hp h.core.mark_radius (softHard_enclosure hHQ) hF hr hR ht h₃
  filter_upwards [hz,hx,hy] with n hprod hform hout u hu
  obtain ⟨hpair,hsoft⟩ := hprod u hu
  constructor
  · intro y hy hy₁
    exact (hpair y hy hy₁).trans_le
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  intro v hv hv₁ X Y J Z
  have hv' : supported {k : Shell 3 | firstTwo k ∈ permutedShellSet Q ∧ ‖k 2‖ ∈ Icc r R} v := by
    refine ⟨hv.1,?_⟩
    filter_upwards [hv.2] with k hk hnot
    exact hk fun hmem => hnot ⟨⟨Equiv.refl _,hQ _ hmem.1 _ ((dist_self _).trans_le hδ.le)⟩,hmem.2⟩
  exact softShift_insert_error (hsoft v hv hv₁) (hform u hu v hv' hv₁) (hout u hu v hv hv₁)

end QG.Scalar.Scattering
