import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceLift
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceSplice
import QG.Scalar.Scattering.Shifts.SoftShiftSeparated
import QG.Scalar.Scattering.Radial.SoftRadialInsert
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardMargins

/-! The physical derivative against the ordered soft ball, at arbitrary
and independent shift and insertion dates. The error is uniform before
taking either of the two radial limits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical
open private softPacket_pullback softDilation_symm_qmp from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B r R δ : ℝ}
  {U V P : Set (Shell 2)} {F : Set (Sector 2)}

theorem softSlice_margin (h : Hard U V) :
    ∃ δ > (0:ℝ), ∃ P, Hard P V ∧ ∀ q ∈ U, ∀ y, dist y q ≤ δ → y ∈ P := by
  obtain ⟨δ,hδ,P,Q,hPQ,hP,hQ,_⟩ := softHardMargins h
  have hV : V ⊆ Q := fun q hq => hQ q hq q ((dist_self _).trans_le hδ.le)
  obtain ⟨hc,_,e,he,hl,hr,hb⟩ := hPQ
  exact ⟨δ,hδ,P,⟨hc,h.2.1,e,he,hl,fun q hq => hr q (hV hq),
    fun q hq y hy => hb q hq y (hV hy)⟩,hP⟩

def softSliceDerivative (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (a t s : ℝ) (u : Sector 2) (v : Sector 3) : ℂ :=
  let X := delayFreeConjugate x (hardShiftGatedRaising L.shifts.small.1 hp.half) t (p.trial a u)
  let Y := p.inject 3 (softPacket a v)
  ⟪x.F.free s Y,deriv (fun r => L.insert.run r (x.F.free s X)) 0⟫_ℂ / ((a^3 : ℝ) : ℂ)

/-- A common representative works simultaneously at both dates and for
the predicted reading against every three-particle profile. -/
theorem softSlice_test (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : Hard U V) (hr : 0 < r) {v : Sector 3}
    (hv : supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v)
    (hv₁ : normSector (cartesian c v) ≤ 1) :
    ∃ w, supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} w ∧
      (∀ y ∉ {z : Shell 3 | firstTwo z ∈ V ∧ ‖z 2‖ ∈ Icc r R}, ∀ i, w y i = 0) ∧
      normSector (cartesian c w) ≤ 1 ∧ (∀ g, softRead v g = softRead w g) ∧
      ∀ a > (0:ℝ), ∀ t s u, softSliceDerivative L hp a t s u v =
        softSliceDerivative L hp a t s u w := by
  obtain ⟨w,he,hw,hz,hn⟩ := softTest_supported c hv
  refine ⟨w,hw,hz,hn.trans_le hv₁,fun g => ?_,?_⟩
  · apply integral_congr_ae
    filter_upwards [he] with y hy
    simp only [hy]
  intro a ha t s u
  obtain ⟨hQ,⟨D,hD,hleg⟩,_⟩ := softBand_data (R := R) h hr
  have ho := ordered_cartesian_supported c hQ
    (fun k hk i => norm_pos_iff.mp (hD.trans_le (hleg k hk i))) hv
  have hpack : softPacket a v =ᵐ[volume] softPacket a w := by
    rw [softPacket_pullback ha,softPacket_pullback ha]
    filter_upwards [(softDilation_symm_qmp ha).ae he] with k hk
    simp only [hk]
  dsimp only [softSliceDerivative]
  rw [softTest_inject p (ordered_softPacket c ha v ho) hpack]

private theorem softSlice_divide {a D ε : ℝ} (ha : 0 < a) (hD : 0 < D) {X Z : ℂ}
    (hz : ‖X - Z‖ < ε / D^3 * (D*a)^3) :
    ‖X / ((a^3 : ℝ) : ℂ) - Z / ((a^3 : ℝ) : ℂ)‖ < ε := by
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (pow_pos ha _).le,
    div_lt_iff₀ (pow_pos ha _)]
  rwa [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos hD 3).ne'] at hz

set_option maxHeartbeats 900000 in
theorem softSlice_physical (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (hc : FullCollisionCoreBounds p A) (h : Hard U V) (hP : Hard P V)
    (hδ : 0 < δ) (hU : ∀ q ∈ U, ∀ y, dist y q ≤ δ → y ∈ P)
    (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ u ∈ F, ∀ v,
      supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v →
      (∀ y ∉ {z : Shell 3 | firstTwo z ∈ V ∧ ‖z 2‖ ∈ Icc r R}, ∀ i, v y i = 0) →
      normSector (cartesian c v) ≤ 1 → ∀ t s : ℝ,
      let H := softSliceRead r R (softSlicePair p A d ϑ a s) (softSliceIncoming c B P a t u) v
      (∀ j, Integrable (H j) volume) ∧
        ‖softSliceDerivative L hp a t s u v - ∑ j, ∫ k, H j k‖ < ε := by
  obtain ⟨D,hD,M,hM,hin⟩ := softShift_inputs p h hF hr R
  have hE : Tendsto (fun a : ℝ => D*a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero] using hid.const_mul D
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos hD ha
  have hs := hE.eventually (softSlice_splice L hp hc hM (div_pos hε (pow_pos hD 3)))
  have hl := softSlice_lift p A d ϑ L.shifts.small.1 hp.half h hP hδ hU hr R
  filter_upwards [self_mem_nhdsWithin,hin δ hδ,hs,hl] with a ha hi hsplice hlift u hu v hv hv₀ hv₁ t s H
  have hx := hi.1 u hu
  have hy := hi.2.2 v hv hv₁
  have h₂ : x.F.number.P {2} (p.trial a u) = p.trial a u := by simpa using hx.2.2
  have h₃ : x.F.number.P {3} (p.inject 3 (softPacket a v)) = p.inject 3 (softPacket a v) :=
    by simpa using hy.2.2
  obtain ⟨hdom,z,hz,he⟩ := hsplice (softShiftRegion_energy hx.1) (softShiftRegion_energy hy.1)
    hx.2.1 hy.2.1 h₂ h₃ t s
  obtain ⟨hInt,hread⟩ := hlift (hF.1 u hu).1 hv hv₀ t s hdom hz
  refine ⟨hInt,?_⟩
  rw [← hread]
  exact softSlice_divide ha hD he

end QG.Scalar.Scattering
