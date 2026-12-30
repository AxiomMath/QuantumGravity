import QG.Scalar.Scattering.Shifts.SoftShiftAdjoint
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardBracket
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticDifference
import QG.Scalar.Scattering.Products.OrderedPacketLinear
import QG.Scalar.Scattering.Radial.SoftRadialFormed

/-! The outgoing adjoint tests the actual quartic insertion on an
enlarged hard pair. This recovers the last raising operator in the
formation formula, even for tests approaching the support boundary. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical
open private rescale_packet_linear from QG.Scalar.Scattering.Products.OrderedPacketLinear

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ} {U V Q : Set (Shell 2)}

private theorem softShift_trial_inner (p : Packets x) {a : ℝ} (ha : 0 < a)
    {u v : Sector 2} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    ⟪p.trial a u,p.trial a v⟫_ℂ = ⟪p.inject 2 u,p.inject 2 v⟫_ℂ := by
  have hn (z : ℂ) : ‖p.trial a u + z • p.trial a v‖ = ‖p.inject 2 u + z • p.inject 2 v‖ := by
    rw [add_comm,add_comm (p.inject 2 u),← ordered_inject_linear p hv hu z,
      ← inject_rescale p a ha (ordered_packet_linear c hv hu z),rescale_packet_linear,
      ordered_inject_linear p (ordered_rescale c a ha v hv) (ordered_rescale c a ha u hu)]
    rfl
  have h₁ := hn 1
  simp only [one_smul] at h₁
  have h₂ := hn (-1)
  simp only [neg_one_smul,← sub_eq_add_neg] at h₂
  have h₃ := hn (-RCLike.I)
  simp only [neg_smul,← sub_eq_add_neg] at h₃
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four (p.inject 2 u),
    h₁,h₂,h₃,hn]

private theorem softShift_dated_scale (L : RadialGroup.Flow x) (t : Dates) (X Y : x.H.E)
    (z : ℝ) :
    datedInsertion L t X ((z:ℂ) • Y) = z * datedInsertion L t X Y := by
  simp only [datedInsertion,map_smul,inner_smul_left,Complex.conj_ofReal]
  ring

private theorem softShift_outgoing_cost {a D ε : ℝ} (ha : 0 < a) (hD : 0 < D)
    {X Y : ℂ} (h : ‖X / ((a^2:ℝ):ℂ) - Y‖ < ε / D) :
    ‖((a*D:ℝ):ℂ) * X / ((a^3:ℝ):ℂ) - ((a*D:ℝ):ℂ) * Y / a‖ < ε := by
  have hne := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [show ((a*D:ℝ):ℂ) * X / ((a^3:ℝ):ℂ) - ((a*D:ℝ):ℂ) * Y / a =
    (D:ℂ) * (X / ((a^2:ℝ):ℂ) - Y) by push_cast; field_simp,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hD.le,mul_comm]
  exact (lt_div_iff₀ hD).mp h

theorem softShift_outgoing (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (hHQ : Hard U Q)
    {δ : ℝ} (hδ : 0 < δ) (hQ : ∀ q ∈ V, ∀ y, dist y q ≤ δ → y ∈ Q)
    {F} (hF : SmoothPackets c F U) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v,
      supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
      let Y := p.inject 3 (softPacket (a n) v)
      let J := hardShiftGatedRaising (x := x) L.shifts.small.1 hp.half
      let q := softHardOutput c (permutedShellSet Q) u
      ‖datedInsertion L.insert (t n) (p.trial (a n) u)
          (delayFreeConjugate x J.adjoint (t n).outgoing Y) / ((a n ^ 3:ℝ):ℂ) -
        ⟪Y,delayFreeConjugate x J (t n).outgoing (p.trial (a n) q)⟫_ℂ / a n‖ < ε := by
  obtain ⟨D,hD,hadj⟩ := softShift_adjoint p L.shifts.small.1 hp.half h hr hR hHQ hδ hQ
  have hen := softHard_enclosure hHQ
  have hlim := softQuartic_difference L hc hen (softQuartic_compact p h hF) ht (div_pos hε hD)
  filter_upwards [ht.1.eventually self_mem_nhdsWithin,ht.1.eventually hadj,hlim]
    with n hn hs hl u hu v hv hv₁ Y J q
  have ha : 0 < a n := hn
  obtain ⟨g,hg,hg₁,he⟩ := hs (t n).outgoing v hv hv₁
  have ho := (hard_cartesian c hen (hF.1 u hu).1 hg).2
  have hq := (softHardOutput_ordered hen hF hu).2
  have hX := hl (hF.1 u hu).1 hg (mem_image_of_mem _ hu) hg₁
  rw [← softHardOutput_bracket p hen hF hu hg,← softShift_trial_inner p ha ho hq] at hX
  dsimp only [Y,J]
  rw [softShift_adjoint_inner,he,softShift_dated_scale,inner_smul_left,Complex.conj_ofReal]
  exact softShift_outgoing_cost ha hD hX

end QG.Scalar.Scattering
