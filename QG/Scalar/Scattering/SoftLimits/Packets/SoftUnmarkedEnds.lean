import QG.Scalar.Scattering.SoftLimits.Packets.SoftUnmarked
import QG.Scalar.Scattering.SoftLimits.Packets.SoftStationary

/-! Both dates of the unmarked physical experiment, including the
stationary reading recovered on the same unit balls. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialRegistration
open private fastDates_on_tail from QG.Scalar.Scattering.SoftLimits.Packets.SoftStationary
open private opposingDates opposingDates_length from QG.Scalar.Scattering.Products.OrderedStationary

theorem RadialRegistration.Calibrated.soft_formation
    {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start τ : ℝ} {w : Field x} {z : Residues p f w}
    (D : SmoothMixedCollision c A τ) (h : Calibrated p (adjusted A D.adjustment) f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (P : RadialProduct.Data p (adjusted A D.adjustment) f) (hp : LowerClockPrescription P.low)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (m : Ends z) {U V : Set (Shell 2)} (hUV : Hard U V) {F} (hF : SmoothPackets c F U)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) {a : ℕ → ℝ} {t : ℕ → Dates}
    (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ d ∈ [none,some (t n)],
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        hardError m none none u y (a n) d < ε * a n ^ 2) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        ‖transition m none none (rescalePacket (a n) u) (softPacket (a n) v) d /
          ((a n ^ 3 : ℝ) : ℂ) - softRead v (formed c (a n) d u)‖ < ε := by
  obtain ⟨_,_,_,hres,_⟩ := D.installation p
  have hard := h.core.soft_hard_undated h.generator hres D.solution.chargePrice m hUV hF ht.1 ε hε
  let Q (n : ℕ) (s : Dates) := ∀ u ∈ F,
    ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
        ‖transition m none none (rescalePacket (a n) u) (softPacket (a n) v) (some s) /
          (a n ^ 3 : ℝ) - softRead v (formed c (a n) (some s) u)‖ < ε/2
  have htail := fastDates_on_tail (P := Q) ht (fun _ hb =>
    (h.soft_formed D he P hp hgain m hUV hF hr hR hb (half_pos hε)).mono fun _ hn u hu =>
      (hn u hu).2)
  filter_upwards [ht.1.eventually self_mem_nhdsWithin,hard,htail,
    h.soft_formed D he P hp hgain m hUV hF hr hR ht hε] with n ha hh hl hd u hu d hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl
  · refine ⟨fun y hy hy₁ => hh u hu y hy hy₁ none none,?_⟩
    intro v hv hv₁
    have hlim := (softStationary_limit m h.complete hUV hF hr hu hv hv₁ ha none none).norm
    apply lt_of_le_of_lt (le_of_tendsto hlim ?_) (half_lt_self hε)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (t n).length] with l hl'
    exact (hl (opposingDates l) (by rw [opposingDates_length]; exact hl'.trans (le_max_left _ _))
      u hu v hv hv₁).le
  exact hd u hu

end QG.Scalar.Scattering
