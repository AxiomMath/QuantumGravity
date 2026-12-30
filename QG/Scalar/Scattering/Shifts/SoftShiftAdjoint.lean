import QG.Scalar.Scattering.Shifts.SoftShiftPair
import QG.Scalar.Scattering.Shifts.SoftShiftDual
import QG.Scalar.Scattering.Shifts.SoftShiftLabel
import QG.Scalar.Scattering.Shifts.SoftShiftSeparated
import QG.Scalar.Scattering.Shifts.SoftShiftInputs
import QG.Scalar.Scattering.Clustering.FastShiftCount
import QG.Scalar.Scattering.Clustering.FastShiftChannels
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardRaising

/-! Restriction of the outgoing adjoint to the enlarged hard pair.
The divided adjoint maps the entire soft test ball to a bounded
hard test ball. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private softShift_supported_free from QG.Scalar.Scattering.Shifts.SoftShiftReach
open private softShift_packet from QG.Scalar.Scattering.Shifts.SoftShiftInputs
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {c : Constants} {x : Realized c} {B r R : ℝ} {U V Q : Set (Shell 2)}

private theorem softShift_adjoint_support (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (h : Hard U V) (hr : 0 < r) (R : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ q ∈ V, ∀ y, dist y q ≤ δ → y ∈ Q) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ v,
      supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
      let Y := p.inject 3 (softPacket a v)
      let Z := delayFreeConjugate x (hardShiftGatedRaising hB hb).adjoint t Y
      x.F.number.P {2} Z = Z ∧
        ∀ᵐ k ∂volume, x.F.wave 2 Z k ≠ 0 → a⁻¹ • (c.hbar • k) ∈ permutedShellSet Q := by
  obtain ⟨η,hη,hnear⟩ := softShift_pair_near h hδ hQ
  obtain ⟨D,hD,hcap⟩ := (softBand_data (R := R) h hr).2.2.2
  have hd : 0 < 2*D := by positivity
  filter_upwards [self_mem_nhdsWithin,softShift_radius c hB hd (half_pos hη),
    softShift_travel c hB hb hd (half_pos hη),
    softShift_packet p h hr R hcap le_rfl (half_pos hη)] with a ha hradius ht hp t v hv hv₁ Y Z
  have hY := hp v hv hv₁
  constructor
  · dsimp only [Z]
    rw [delayFreeConjugate_apply]
    apply fastSharp_free
    simpa using fastShift_lower_sharp hB hb (n := 2) (by simpa using fastSharp_free hY.2.2 t)
  have hZ : CollisionWaveSupported x (softShiftRegion c V a (2*D) (η/2+η/2)) Z := by
    rw [show Z = x.F.free (-t) ((hardShiftGatedRaising hB hb).adjoint (x.F.free t Y)) from rfl]
    apply softShift_supported_free
    apply softShift_adjoint_reach hB hb (softShiftRegion_perm _ _ _ _ _)
      (softShiftRegion_perm _ _ _ _ _) (softShiftRegion_measurable _ _ _ _ _)
      _ (softShift_supported_free hY.1 t)
    exact fun n s k hk hm i z hz =>
      (softShift_move hB hb ha V (η/2) hradius ht n s k hk hm i z hz).2
  rw [add_halves] at hZ
  filter_upwards [hZ 2] with k hk hn
  exact hnear _ (hk hn).2

theorem softShift_adjoint_inner (x : Realized c) (A : Op x.H) (t : ℝ) (u v : x.H.E) :
    ⟪v,delayFreeConjugate x A t u⟫_ℂ = ⟪delayFreeConjugate x A.adjoint t v,u⟫_ℂ := by
  rw [delayFreeConjugate_apply,delayFreeConjugate_apply,← delay_free_adjoint t,
    adjoint_inner_right,adjoint_inner_left,adjoint_inner_left]

/-- The test can be chosen in the unit ball of injected labels, with a
constant independent of the outgoing date and of the two hard momenta. -/
theorem softShift_adjoint (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (h : Hard U V) (hr : 0 < r) (hR : r ≤ R) (hHQ : Hard U Q)
    {δ : ℝ} (hδ : 0 < δ) (hQ : ∀ q ∈ V, ∀ y, dist y q ≤ δ → y ∈ Q) :
    ∃ D > (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ v,
      supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
      ∃ g : Sector 2, supported (permutedShellSet Q) g ∧ ‖p.inject 2 g‖ ≤ 1 ∧
        delayFreeConjugate x (hardShiftGatedRaising hB hb).adjoint t
          (p.inject 3 (softPacket a v)) = ((a*D : ℝ) : ℂ) • p.trial a g := by
  have hen := softHard_enclosure hHQ
  obtain ⟨d,hd,_,hlegs,_⟩ := hen.2.2
  obtain ⟨C,hC,hdual⟩ := softShift_dual p hB hb h hr hR hen.2.1 hd
    (fun k hk => (hlegs k hk).1)
  let D := C+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,softShift_adjoint_support p hB hb h hr R hδ hQ,hdual]
    with a ha hs hd' t v hv hv₁
  have ha' : 0 < a := ha
  let Y := p.inject 3 (softPacket a v)
  let Z := delayFreeConjugate x (hardShiftGatedRaising hB hb).adjoint t Y
  let z := ((a*D : ℝ) : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos ha' hD).ne'
  obtain ⟨hn,hsp⟩ := hs t v hv hv₁
  have hn' : x.F.number.P {2} (z⁻¹ • Z) = z⁻¹ • Z := by rw [map_smul,hn]
  have hsp' : ∀ᵐ k ∂volume, x.F.wave 2 (z⁻¹ • Z) k ≠ 0 →
      a⁻¹ • (c.hbar • k) ∈ permutedShellSet Q := by
    filter_upwards [(fockSectorCoordinates x.F).wave_smul 2 z⁻¹ Z,hsp] with k hk hk' hne
    change x.F.wave 2 (z⁻¹ • Z) k = z⁻¹ • x.F.wave 2 Z k at hk
    exact hk' fun hzero => hne (by rw [hk,hzero,smul_zero])
  obtain ⟨g,hg,ho,he⟩ := softShift_label p ha' hen.2.1 hn' hsp'
  have he' : Z = z • p.trial a g := by rw [he,smul_inv_smul₀ hz]
  refine ⟨g,hg,?_,he'⟩
  have hb' := hd' t hg v hv hv₁
  rw [softShift_adjoint_inner] at hb'
  change ‖⟪Z,p.trial a g⟫_ℂ / a‖ ≤ C * ‖p.inject 2 g‖ at hb'
  rw [he',inner_smul_left,inner_self_eq_norm_sq_to_K,show z = ((a*D:ℝ):ℂ) from rfl,
    norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (mul_pos ha' hD).le,
    norm_pow,RCLike.norm_ofReal,abs_norm,Complex.norm_real,Real.norm_of_nonneg ha'.le] at hb'
  rw [Packets.trial,inject_rescale p a ha' ho] at hb'
  rw [mul_assoc,mul_div_cancel_left₀ _ ha'.ne'] at hb'
  by_contra! hgt
  have hg₀ := one_pos.trans hgt
  have hlt : C < D * ‖p.inject 2 g‖ :=
    (lt_add_one C).trans_le (le_mul_of_one_le_right hD.le hgt.le)
  exact hb'.not_gt (by simpa only [pow_two,mul_assoc] using mul_lt_mul_of_pos_right hlt hg₀)

end QG.Scalar.Scattering
