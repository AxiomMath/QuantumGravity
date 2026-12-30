import QG.Scalar.Scattering.Radial.SoftRadialBand
import QG.Scalar.Scattering.Radial.SoftRadialFinite

/-! Reassemble the two marked angular series before testing the
derivatives. The finite set depends only on the two hard supports,
the soft annulus and the angular partition. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {r : ℝ} {a t : ℕ → ℝ}

private theorem softRadial_nonzero (d : Data) (A : CollisionData) (c : Constants)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ o k, block d A c n 2 3 = weightedMark A c o (d.angular k) := by
  obtain _ | n := n
  · contradiction
  rw [block]
  split
  · exact ⟨true, n/2, rfl⟩
  exact ⟨false, n/2, rfl⟩

theorem softRadial_sum_bound {J : Finset ℕ} {L : ℝ} (hL : 0 < L)
    {f g : ℕ → ℂ} {q : ℂ} (h : ∀ n ∈ J, ‖f n + q * g n‖ < L / (J.card + 1)) :
    ‖(∑ n ∈ J, f n) + q * ∑ n ∈ J, g n‖ < L := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  refine (Finset.sum_le_sum (fun n hn => (h n hn).le)).trans_lt ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

/-- The actual series on the Bose test equals the signed half-entry on
the ordered test, up to o(a³). The error bound holds before division. -/
theorem softRadial_series (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2)
    (d : Data) (ϑ : Cutoff)
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun m => a m * t m) atTop (times out)) {ε : ℝ} (hε : 0 < ε) :
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    let σ := if out then Complex.I else -Complex.I
    ∀ᶠ m in atTop, ∀ u ∈ F, ∀ v : Sector 3, (∀ k ∉ Q, ∀ j, v k j = 0) →
      Ordered (cartesian c v) → normSector (cartesian c v) ≤ 1 →
      let X := rescalePacket (a m) (symmetrize u)
      let Y := softPacket (a m) v
      ∃ y, HasSum (fun j => active p ϑ (some (width d j)) (block d A c j 2 3)
        (labTimedSector (t m) X) (labTimedSector (t m) (symmetrize Y))) y ∧
        ‖y + σ/2 * entry p (prescribedBlock A c true 2 3) X Y‖ < ε * a m ^ 3 := by
  intro Q σ
  obtain ⟨J,hJ,hcut⟩ := softRadial_finite p A d (softInput_enclosure h) hr R
  obtain ⟨_,_,hU⟩ := softAngularInput_smooth h.1 hF
  let η := ε / (J.card + 1)
  have hη : 0 < η := by unfold η; positivity
  let H j := block d A c j 2 3
  have hband (j) (hj : j ∈ J) :
      ∀ᶠ m in atTop, ∀ u ∈ F, ∀ v : Sector 3, (∀ k ∉ Q, ∀ i, v k i = 0) →
        Ordered (cartesian c v) → normSector (cartesian c v) ≤ 1 →
        let X := rescalePacket (a m) (symmetrize u)
        let Y := softPacket (a m) v
        readable p (H j) X Y ∧
          ‖active p ϑ (some (width d j)) (H j) (labTimedSector (t m) X)
            (labTimedSector (t m) (symmetrize Y)) + σ/2 * entry p (H j) X Y‖ < η * a m ^ 3 := by
    obtain ⟨o,k,hK⟩ := softRadial_nonzero d A c (show j ≠ 0 from fun hj' => hJ (hj' ▸ hj))
    unfold H
    rw [hK]
    exact softRadial_band p A hA d o k ϑ (w := width d j) (width_bounds d j) h hF hr R ha out ht hη
  filter_upwards [ha.eventually self_mem_nhdsWithin,ha.eventually hcut,
    (eventually_all_finset J).mpr hband] with m hm hc hb u hu v hv ho hn X Y
  have hterm := fun j hj => hb j hj u hu v hv ho hn
  obtain ⟨he,hs⟩ := hc (hU _ hu).2.2 hv ho
  refine ⟨_,hs ϑ (t m),?_⟩
  rw [he (fun j hj => (hterm j hj).1)]
  apply softRadial_sum_bound (mul_pos hε (pow_pos (show 0 < a m from hm) 3))
  intro j hj
  rw [mul_div_right_comm]
  exact (hterm j hj).2

end QG.Scalar.Scattering
