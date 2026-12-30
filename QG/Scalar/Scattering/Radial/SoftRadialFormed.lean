import QG.Scalar.Scattering.Radial.SoftRadialDifference
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds

/-! Combine the dated insertion with the final raising operator applied
to the leading hard output. The remaining incoming term is the predicted
hard angular integral of the first shift. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

theorem softRadial_formed (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (hA : A.Rs ≤ 1/2) {U V : Set (Shell 2)} (hUV : Hard U V)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v,
      supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
      let Y := p.inject 3 (softPacket (a n) v)
      let J := delayFreeConjugate x (hardShiftGatedRaising L.shifts.small.1 hp.half) (t n).outgoing
      ‖datedInsertion L.insert (t n) (p.trial (a n) u) Y / ((a n ^ 3 : ℝ) : ℂ) +
          softRead v (softIncidentShift c (a n) (t n).incoming u) -
          ⟪Y,J (p.trial (a n) (softHardOutput c V u))⟫_ℂ / a n -
          softRead v (formed c (a n) (some (t n)) u)‖ < ε := by
  filter_upwards [softRadial_difference L hA hUV hF hr hR ht (half_pos hε),
    ht.1.eventually (hardShift_soft_outgoing p L.shifts.small.1 hp.half hUV hr hR.le hF
      (half_pos hε))] with n hX hJ u hu v hv hv₁ Y J
  rw [(soft_formed_pair hUV hF hu hr hv (a n)).2.2]
  let X := datedInsertion L.insert (t n) (p.trial (a n) u) Y / ((a n ^ 3 : ℝ) : ℂ)
  let Z := ⟪Y,J (p.trial (a n) (softHardOutput c V u))⟫_ℂ / a n
  let S := softRead v (formed c (a n) none u)
  let T := softRead v (softShiftProfile c (a n) (t n).outgoing (softHardOutput c V u))
  have he : ‖X - S‖ + ‖Z - T‖ < ε :=
    (add_lt_add (hX u hu v hv hv₁) (hJ (t n).outgoing u hu v hv hv₁)).trans_eq (add_halves ε)
  convert (norm_sub_le (X - S) (Z - T)).trans_lt he using 2
  unfold X S Z T
  abel

end QG.Scalar.Scattering
