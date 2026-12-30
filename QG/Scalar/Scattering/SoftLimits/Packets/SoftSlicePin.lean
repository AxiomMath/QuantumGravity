import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceLocal
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlice
import QG.Scalar.Scattering.Shifts.SoftShiftTriple
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSpectatorOnly
import QG.Scalar.Scattering.Shifts.SoftShiftInputs

/-! Spatial conservation pins the common spectator to the observed annulus.
Both orders of the cut principal value respect this localization. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.RadialForms
open private trialWaveSupport_at inject_waveSupported from QG.Scalar.Scattering.Collision.Generators.FullHardStationary
open private softShift_supported_free from QG.Scalar.Scattering.Shifts.SoftShiftReach
open private spectator_of_wave_support from QG.Scalar.Scattering.Radial.CollisionSupportTransfer

variable {c : Constants} {x : Realized c} {a B δ r R : ℝ} {U V P : Set (Shell 2)}

private theorem softSlice_spectator {u : x.H.E} (ha : 0 < a) {Q : Set (Shell 3)}
    (hu : ∀ᵐ k ∂volume, x.F.wave 3 u k ≠ 0 → a⁻¹ • (c.hbar • k) ∈ Q)
    (s : ℝ) (j : Spins 1) :
    ∀ᵐ k : Shell 1 ∂volume, ∀ᵐ q : Shell 2 ∂volume,
      spectator x (x.F.free s u) ((c.hbar⁻¹*a^6) • k) j q ≠ 0 →
        Fin.append (a⁻¹ • q) (a^5 • k) ∈ Q := by
  let S : ∀ n, Set (Shell n) := fun n => {k | ∀ h : n = 3, a⁻¹ • (c.hbar • (h ▸ k)) ∈ Q}
  have hS : CollisionWaveSupported x S u := by
    intro n
    by_cases hn : n = 3
    · subst n
      exact hu.mono fun _ hk h _ => hk h
    exact ae_of_all _ fun _ _ h => (hn h).elim
  have h := spectator_of_wave_support (softShift_supported_free hS s) 2 1 j
  have hscale : c.hbar⁻¹*a^6 ≠ 0 := by positivity [c.quantum]
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 1)) hscale).ae h]
    with k hk
  filter_upwards [hk] with q hq hn
  have he : a⁻¹ • (c.hbar • Fin.append (c.hbar⁻¹ • q) ((c.hbar⁻¹*a^6) • k)) =
      Fin.append (a⁻¹ • q) (a^5 • k) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [Pi.smul_apply,Fin.append_left,smul_inv_smul₀ c.quantum.ne']
    simp only [Pi.smul_apply,Fin.append_right,mul_smul,smul_inv_smul₀ c.quantum.ne']
    rw [smul_smul,show a⁻¹ * a^6 = a^5 by field_simp]
  rw [← he]
  exact hq hn rfl

private theorem softSlice_test_support (p : Packets x)
    (h : Hard U V) (ha : 0 < a) (hr : 0 < r) {v : Sector 3}
    (hv : supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v) :
    ∀ᵐ k ∂volume, x.F.wave 3 (p.inject 3 (softPacket a v)) k ≠ 0 →
      a⁻¹ • (c.hbar • k) ∈ permutedShellSet
        {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc (a^5*r) (a^5*R)} := by
  obtain ⟨hc,⟨d,hd,hl⟩,_⟩ := softBand_data (R := R) h hr
  have ho := ordered_softPacket c ha v (ordered_cartesian_supported c hc
    (fun k hk i => norm_pos_iff.mp (hd.trans_le (hl k hk i))) hv)
  have hs := inject_waveSupported p (supported_softPacket hv ha) ho 3
  rw [trialWaveSupport_at] at hs
  filter_upwards [hs] with k hk hn
  obtain ⟨σ,q,hq,he⟩ := hk hn
  refine ⟨σ,?_⟩
  change a⁻¹ • ((c.hbar • k) ∘ σ) ∈ _
  rw [← he]
  have hq' : firstTwo (a⁻¹ • (![a • q 0,a • q 1,a^6 • q 2] : Shell 3)) = firstTwo q := by
    funext i
    fin_cases i
    · exact inv_smul_smul₀ ha.ne' _
    exact inv_smul_smul₀ ha.ne' _
  refine ⟨hq' ▸ hq.1,?_⟩
  change ‖a⁻¹ • (a^6 • q 2)‖ ∈ _
  rw [smul_smul,show a⁻¹ * a^6 = a^5 by field_simp,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact ⟨mul_le_mul_of_nonneg_left hq.2.1 (by positivity),
    mul_le_mul_of_nonneg_left hq.2.2 (by positivity)⟩

private theorem softSlice_first (q : Shell 2) (k : Shell 1) :
    firstTwo (Fin.append q k) = q := by
  funext i
  fin_cases i <;> rfl

theorem softSlice_pin (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (h : Hard U V) (hP : Hard P V) (hδ : 0 < δ)
    (hU : ∀ q ∈ U, ∀ y, dist y q ≤ δ → y ∈ P) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ {u : Sector 2}, supported U u → ∀ {v : Sector 3},
      supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v →
      ∀ t s : ℝ, ∀ j : Spins 1, ∀ᵐ k : Shell 1 ∂volume,
      let X := delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u)
      let f := spectator (r := 2) x (x.F.free s X) ((c.hbar⁻¹*a^6) • k) j
      let g := spectator (r := 2) x (x.F.free s (p.inject 3 (softPacket a v))) ((c.hbar⁻¹*a^6) • k) j
      Ordered (cartesian c f) → Ordered (cartesian c g) →
      ∀ (ϑ : Cutoff) {w : ℝ}, WidthValid (some w) → ∀ K : KernelRS 2 2,
        active p ϑ (some w) K f g =
          if ‖k 0‖ ∈ Icc r R then active p ϑ (some w) K
            ((softSliceCut a (permutedShellSet P)).indicator f)
            ((softSliceCut a (permutedShellSet V)).indicator g) else 0 := by
  obtain ⟨η,hη,hs⟩ := softSpectator_only hP
  have ht : Tendsto (fun a : ℝ => a^5 * R) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.pow 5).mul_const R
  have hperm := hard_permutedShellSet hP
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const hη,
    softShift_raise_triple p hB hb h hP.1 hδ hU hη] with a ha he haX u hu v hv t s j
  have ha' : 0 < a := ha
  have hX := softSlice_spectator ha' (haX hu t) s j
  have hY := softSlice_spectator ha' (softSlice_test_support p h ha' hr hv) s j
  filter_upwards [hX,hY] with k hk hk' X f g hf hg ϑ w hw K
  let D := Icc (a^5*r) (a^5*R)
  have hD : D ⊆ Iic η := fun _ hn => hn.2.trans he
  let L (Q : Set (Shell 2)) (I : Set ℝ) := {q : Shell 2 |
    Fin.append (a⁻¹ • q) (a^5 • k) ∈ permutedShellSet {y : Shell 3 | firstTwo y ∈ Q ∧ ‖y 2‖ ∈ I}}
  have hcut (q) (hq : q ∈ L P (Iic η)) (z) (hz : z ∈ L V D)
      (hsp : (total q).2 = (total z).2) :
      q ∈ softSliceCut a (permutedShellSet P) ∧
      z ∈ softSliceCut a (permutedShellSet V) ∧ ‖k 0‖ ∈ Icc r R := by
    have heq : (total (Fin.append (a⁻¹ • q) (a^5 • k))).2 =
        (total (Fin.append (a⁻¹ • z) (a^5 • k))).2 := by
      rw [total_append,total_append,total_smul _ (inv_pos.mpr ha').le,
        total_smul _ (inv_pos.mpr ha').le,Prod.snd_add,Prod.snd_add,Prod.smul_snd,Prod.smul_snd,hsp]
    obtain ⟨⟨hl,_⟩,hr',hd⟩ := hs _ _ Subset.rfl hD _ _ hq hz rfl heq
    rw [softSlice_first] at hl hr'
    change ‖a^5 • k 0‖ ∈ D at hd
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hd
    exact ⟨hl,hr',(mul_le_mul_iff_right₀ (pow_pos ha' 5)).mp hd.1,
      (mul_le_mul_iff_right₀ (pow_pos ha' 5)).mp hd.2⟩
  split
  · exact softSlice_local p ϑ hw K
      (hperm.1.measurableSet.preimage (measurable_const_smul _))
      (hperm.2.1.measurableSet.preimage (measurable_const_smul _))
      hf hg hk hk' (fun q hq z hz he => ⟨(hcut q hq z hz he).1,(hcut q hq z hz he).2.1⟩)
  · rename_i hn
    rw [softSlice_local p ϑ hw K MeasurableSet.empty MeasurableSet.empty hf hg hk hk'
      (fun q hq z hz he => (hn (hcut q hq z hz he).2.2).elim)]
    simp [active,entry,contraction]

end QG.Scalar.Scattering
