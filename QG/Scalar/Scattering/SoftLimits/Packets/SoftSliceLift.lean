import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceSeries
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlicePin
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceRaised
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceOutput
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceImage
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceBracket

/-! Integrate the hard pair with a single invariant spectator. Spatial
conservation fixes the observed leg before the radial limits are taken. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.LogMass Canonical.ActiveBands Canonical.RadialForms
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

variable {c : Constants} {x : Realized c} {B δ r R : ℝ} {U V P : Set (Shell 2)}

def softSliceIncoming (c : Constants) (B : ℝ) (P : Set (Shell 2)) (a t : ℝ)
    (u : Sector 2) (k : Shell 1) (j : Spins 1) : Sector 2 :=
  (permutedShellSet P).indicator (softSlice (softShiftImage c B c.mass a t (symmetrize u)) k j)

theorem softSlice_incoming (hB : 0 < B) (hb : B ≤ c.mass/2) (hP : Hard P V)
    {a : ℝ} (ha : 0 < a) {u : Sector 2} (hu : Ordered (cartesian c u)) (t : ℝ) (j : Spins 1) :
    ∀ᵐ k : Shell 1 ∂volume,
      supported (permutedShellSet P) (softSliceIncoming c B P a t u k j) := by
  have hs : Ordered (cartesian c (symmetrize u)) := by
    rw [fastTimed_cartesian_symmetrize]
    exact ⟨(ordered_symmetrize hu).1,(ordered_symmetrize hu).2.2⟩
  exact softSlice_image_supported c ha hB hb hs t (hard_permutedShellSet hP).1 j

private theorem softSlice_vanish {v : Sector 3}
    (hv : ∀ k ∉ {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R}, ∀ i, v k i = 0)
    (k : Shell 1) (j : Spins 1) (q : Shell 2) (hq : q ∉ V) (i : Spins 2) :
    softSlice v k j q i = 0 := by
  have he : firstTwo (Fin.append q k) = q := by funext l; fin_cases l <;> rfl
  exact hv _ (fun h => hq (he ▸ h.1)) _

set_option maxHeartbeats 1250000 in
theorem softSlice_lift (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (h : Hard U V) (hP : Hard P V) (hδ : 0 < δ)
    (hU : ∀ q ∈ U, ∀ y, dist y q ≤ δ → y ∈ P) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ {u : Sector 2}, supported U u → ∀ {v : Sector 3},
      supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v →
      (∀ k ∉ {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R}, ∀ i, v k i = 0) →
      ∀ t s : ℝ,
      let X := x.F.free s (delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u))
      let Y := x.F.free s (p.inject 3 (softPacket a v))
      let K (n : ℕ) := block d A c n 2 2
      let w (n : ℕ) := some (width d n)
      let L := softSliceRead r R (softSlicePair p A d ϑ a s) (softSliceIncoming c B P a t u) v
      (∀ n, Sections x (active p ϑ (w n) (K n)) (activeDomain p ϑ (w n) (K n)) 1 X Y) →
      ∀ {z : ℂ}, HasSum (fun n => lifted x (active p ϑ (w n) (K n)) 1 X Y) z →
        (∀ j, Integrable (L j) volume) ∧ z / ((a^3 : ℝ) : ℂ) = ∑ j, ∫ k, L j k := by
  have hPV := softInput_enclosure hP
  obtain ⟨N,hN⟩ := softSlice_range p A d hPV
  obtain ⟨d₀,hd₀,hu₀,_,_⟩ := h.2.2
  filter_upwards [self_mem_nhdsWithin,softSlice_pin p hB hb h hP hδ hU hr R,
    softSlice_output p h hr R,softSlice_raised p hB hb h hP hr (R := R)]
    with a ha hpin hout hin u hu v hv hv₀ t s X Y K w L hdom z hsum
  have ha' : 0 < a := ha
  have hu' := ordered_cartesian_supported c h.1
    (fun k hk i => norm_pos_iff.mp (hd₀.trans_le ((hu₀ k hk).1 i))) hu
  let b := c.hbar⁻¹*a^6
  have hb' : 0 < b := by unfold b; positivity [c.quantum]
  let H := softSliceIncoming c B P a t u
  let f (n : ℕ) (j : Spins 1) (k : Shell 1) :=
    active p ϑ (w n) (K n) (spectator x X k j) (spectator x Y k j)
  let g (n : ℕ) := softSliceRead r R (fun u v => softSliceBand p A d ϑ a s u v n) H v
  have he (n : ℕ) (j : Spins 1) : ∀ᵐ k ∂volume,
      (Canonical.RadialForms.coefficient 2 2 1 : ℂ) * ((b^3 : ℝ) : ℂ) * f n j (b • k) /
        ((a^3 : ℝ) : ℂ) = g n j k := by
    have hmeas := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 1)) hb'.ne').ae
      (hdom n j).1
    filter_upwards [hmeas,ae_shell_leg_ne_zero 1,hpin hu hv t s j,hin hu t s j,
      hout hv hv₀ s j,softSlice_incoming hB hb hP ha' hu' t j,softSlice_supported hv j]
      with k hk hleg hp h₁ h₂ h₃ h₄
    have hF := hk.1
    have hG := hk.2.1
    have hw := width_bounds d n
    have hpf : f n j (b • k) = _ := hp hF hG ϑ hw (K n)
    rw [hpf]
    dsimp only [g,softSliceRead]
    split
    · rename_i hk'
      obtain ⟨huo,hvo⟩ := hard_cartesian c hPV h₃ h₄
      exact softSlice_factor_active p ϑ hw (K n) ha' s hleg
        ((hard_permutedShellSet hP).1.measurableSet.preimage (measurable_const_smul _))
        ((hard_permutedShellSet hP).2.1.measurableSet.preimage (measurable_const_smul _))
        hF hG huo hvo (h₁ hk') (h₂ hk')
    simp
  apply softSlice_integrate ha' hb' (Canonical.RadialForms.coefficient 2 2 1)
    (f := f) (fun n j => (hdom n j).2) he hsum (N := N)
  intro j
  refine ae_of_all _ fun k => ?_
  have htail := hN ϑ a ha' s (H k j) (softSlice v k j)
    (fun q hq i => congrFun (indicator_of_notMem hq _) i) (softSlice_vanish hv₀ k j)
  dsimp only [g,L,softSliceRead,softSlicePair,H]
  by_cases hk : ‖k 0‖ ∈ Icc r R
  · simp only [ite_eq_left hk,tsum_mul_left]
    exact ⟨fun n hn => by rw [htail n hn,mul_zero],trivial⟩
  simp [hk]

end QG.Scalar.Scattering
