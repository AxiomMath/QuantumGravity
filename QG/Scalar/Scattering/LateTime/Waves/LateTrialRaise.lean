import QG.Scalar.Scattering.LateTime.Waves.LateMarkedEscape
import QG.Scalar.Scattering.LateTime.Waves.LateWeightNorm
import QG.Scalar.Scattering.SoftLimits.Marks.LateRaiseLift
import QG.Scalar.Scattering.LateTime.Waves.LateRaiseSlice
import QG.Scalar.Scattering.LateTime.Waves.LateSliceSmooth
import QG.Scalar.Scattering.LateTime.Waves.LateHardSymmetrize

/-! The gated raising has inverse-date decay on the whole hard trial.
The spectator weight is integrated with its physical dilation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private raise_smul from QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear
open private cartesian_smul_sector from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private lateRaiseSlice_norm_smul from QG.Scalar.Scattering.LateTime.Waves.LateRaiseSlice

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem late_raise_empty (d : Canonical.HardShift.Data c B) :
    normSector (cartesian c (Canonical.HardShift.raise d 0)) = 0 := by
  have h := lateRaiseSlice_norm_smul (0 : ℂ) (cartesian c (Canonical.HardShift.raise d 0))
  rw [← cartesian_smul_sector, ← raise_smul, zero_smul, norm_zero, zero_mul] at h
  exact h

set_option maxHeartbeats 650000 in
theorem late_trial_raise (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    {r : ℕ} {P : Set (Shell r)} {F : Set (Sector r)}
    (hr : 2 ≤ r) (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ p ∈ P, ∀ j, δ ≤ ‖p j‖) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ t : ℝ, t ≠ 0 →
      ‖hardShiftGatedRaising hB hb (x.F.free t (p.trial a u))‖ ≤
        C / (a^113 * |t/c.hbar|) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hc := compact_permutedShellSet hP
  have hlegs : ∀ q ∈ permutedShellSet P, ∀ i, δ ≤ ‖q i‖ := by
    rintro q ⟨σ,hσ⟩ i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hl _ hσ (σ.symm i)
  let X := (fun q : Shell (2+n) => fun i : Fin 2 => q (Fin.castAdd n i)) '' permutedShellSet P
  let S := (fun q : Shell (2+n) => fun i : Fin n => q (Fin.natAdd 2 i)) '' permutedShellSet P
  have hx : IsCompact X := hc.image (continuous_pi fun i => continuous_apply (Fin.castAdd n i))
  have hs : IsCompact S := hc.image (continuous_pi fun i => continuous_apply (Fin.natAdd 2 i))
  have hx' : ∀ q ∈ X, ∀ i, δ ≤ ‖q i‖ := by
    rintro _ ⟨q,hq,rfl⟩ i
    exact hlegs _ hq _
  have hs' : ∀ z ∈ S, ∀ i, z i ≠ 0 := by
    rintro _ ⟨q,hq,rfl⟩ i
    exact norm_pos_iff.mp (hδ.trans_le (hlegs _ hq _))
  have hsym := late_smooth_symmetrize hP hF
  obtain ⟨G,hG,hg⟩ := late_slice_smooth (r := 2) (n := n) hc hsym
  obtain ⟨C,hC,hpair⟩ := late_pair_raise hx hδ hx' hG
  obtain ⟨M,hM,hm⟩ := late_weight_norm c hs hs'
  obtain ⟨K,hK,hk⟩ := late_raise_lift (x := x) hB hb n
  refine ⟨K * (M*C), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos, fastTrial_free_cut p hr hP hδ hl hB]
    with a ha hcut
  intro u hu t ht
  have ha₀ : 0 < a := ha.1
  have hu' : symmetrize u ∈ symmetrize '' F := mem_image_of_mem _ hu
  obtain ⟨huS,huO,_⟩ := hF.1 u hu
  obtain ⟨_,hoff,hlo⟩ := hcut u huS huO t
  let D := C / (a^113 * |t/c.hbar|)
  obtain ⟨W,hW,hWn,hWe⟩ := hm ha₀ t D (by unfold D; positivity)
  have hsec (j : Spins n) : ∀ᵐ z : Shell n ∂volume,
      normSector (cartesian c (Canonical.HardShift.raise (hardShiftData c hB hb)
        (spectator x (x.F.free t (p.trial a u)) z j))) ≤ W z := by
    let b := c.hbar⁻¹ * a
    have hb' : b ≠ 0 := mul_ne_zero (inv_ne_zero c.quantum.ne') ha₀.ne'
    have hscaled : ∀ᵐ z : Shell n ∂volume,
        normSector (cartesian c (Canonical.HardShift.raise (hardShiftData c hB hb)
          (spectator x (x.F.free t (p.trial a u)) (b • z) j))) ≤ W (b • z) := by
      filter_upwards [hg _ hu', hWe, late_raise_slice p (hardShiftData c hB hb) huO ha₀ t j]
        with z hz hw hread
      unfold b
      rw [hread, hw]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases hS : z ∈ S
      · rw [indicator_of_mem hS]
        exact hpair ha₀ ha.2.le _ (hz j) hB hb t ht
      rw [indicator_of_notMem hS]
      have hzero : lateSlice (symmetrize u) z j = 0 := by
        funext q i
        by_contra hne
        have hmem := fastFive_mem_of_smooth_ne_zero hc.isClosed hsym hu'
          (k := Fin.append q z) (i := Fin.append i j) hne
        exact hS ⟨_,hmem,funext fun l => Fin.append_right _ _ l⟩
      have hz' : hardShiftFreeMultiply c t (rescalePacket a (lateSlice (symmetrize u) z j)) = 0 := by
        funext q i
        simp [hzero, hardShiftFreeMultiply, rescalePacket]
      rw [hz', late_raise_empty]
    have hmap := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
      (inv_ne_zero hb')
    filter_upwards [hmap.ae hscaled] with z hz
    simpa only [smul_inv_smul₀ hb'] using hz
  refine (hk _ (hlo (n+3) (by omega)).2 hoff W hW hsec).trans ?_
  exact (mul_le_mul_of_nonneg_left hWn hK).trans_eq (by unfold D; ring)

end QG.Scalar.Scattering
