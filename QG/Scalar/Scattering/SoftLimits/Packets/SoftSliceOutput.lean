import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlice
import QG.Scalar.Scattering.Shifts.SoftShiftAverage
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardRaising
import QG.Scalar.Scattering.Radial.SoftRadialInsert
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg

/-! On the soft spectator annulus the outgoing test has exactly the
two hard-slot permutations. The free spectator phase factors out. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private softHard_smaller from QG.Scalar.Scattering.Shifts.SoftShiftAverage
open private softDilation softDilation_apply softPacket_pullback from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private fastRadial_lab_phase fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed
open private ae_wave_append_dilate from QG.Scalar.Scattering.PhaseSpace.Spectator
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private forward_energy_add from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

variable {c : Constants} {x : Realized c} {a r R : ℝ} {U V : Set (Shell 2)}

private theorem softSlice_append (ha : 0 < a) (q : Shell 2) (k : Shell 1) :
    softDilation ha (Fin.append (a⁻¹ • q) k) = Fin.append q (a^6 • k) := by
  rw [softDilation_apply]
  funext i
  fin_cases i
  · exact smul_inv_smul₀ ha.ne' (q 0)
  · exact smul_inv_smul₀ ha.ne' (q 1)
  rfl

private theorem softSlice_small (ha : 0 < a) {v : Sector 3}
    (hv : ∀ k ∉ {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R}, ∀ i, v k i = 0)
    (hs : ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      let y := ![a • k 0, a • k 1, a^6 • k 2]
      ∀ i : Fin 2, ‖y 2‖ < ‖y i.castSucc‖)
    (q : Shell 3) (i : Spins 3) (hn : softPacket a v q i ≠ 0) :
    ∀ l : Fin 2, ‖q 2‖ < ‖q l.castSucc‖ := by
  let k := (softDilation ha).symm q
  have hk : firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R := by
    by_contra h
    rw [softPacket_pullback ha] at hn
    exact (right_ne_zero_of_mul hn) (hv k h i)
  have hq := hs k hk.1 hk.2
  rw [← softDilation_apply ha,show softDilation ha k = q from (softDilation ha).apply_symm_apply q]
    at hq
  exact hq

private theorem softSlice_average (ha : 0 < a) (v : Sector 3)
    (hs : ∀ q i, softPacket a v q i ≠ 0 → ∀ l : Fin 2, ‖q 2‖ < ‖q l.castSucc‖)
    (q : Shell 2) (k : Shell 1) (i : Spins 2) (j : Spins 1)
    (hq : let y := Fin.append q (a^6 • k)
          ∀ l : Fin 2, ‖y 2‖ < ‖y l.castSucc‖) :
    symmetrize (softPacket a v) (Fin.append q (a^6 • k)) (Fin.append i j) =
      ((Real.sqrt 3 * a^(-8:ℤ) : ℝ) : ℂ) / 3 * symmetrize (softSlice v k j) (a⁻¹ • q) i := by
  let τ := Equiv.swap (0 : Fin 2) 1
  have he {α : Type} (p : Fin 2 → α) (s : Fin 1 → α) :
      Fin.append p s ∘ Equiv.swap 0 1 = Fin.append (p ∘ τ) s := by
    funext l
    fin_cases l <;> rfl
  rw [softMarked_symmetrize _ hs _ hq,he,he,symmetrize_two_slots,
    softPacket_pullback ha,← softSlice_append ha,← softSlice_append ha (q ∘ τ)]
  simp only [MeasurableEquiv.symm_apply_apply,softSlice]
  change (_ + _ * v (Fin.append ((a⁻¹ • q) ∘ τ) k) (Fin.append (i ∘ τ) j)) / 6 =
    _ / 3 * ((_ + v (Fin.append ((a⁻¹ • q) ∘ τ) k) (Fin.append (i ∘ τ) j)) / 2)
  ring

private theorem softSlice_phase (c : Constants) (a s : ℝ) (q : Shell 2) (k : Shell 1) :
    cis (-(s/c.hbar * (total (Fin.append q (a^6 • k))).1)) =
      forward c.hbar s (total (a^6 • k)).1 * cis (-(s/c.hbar * (total q).1)) := by
  have h (e : ℝ) : cis (-(s/c.hbar * e)) = forward c.hbar s e := by
    rw [← fastRadial_lab_phase c,mul_comm c.hbar,div_mul_cancel₀ _ c.quantum.ne']
  rw [total_append,Prod.fst_add,h,h,forward_energy_add,mul_comm]

private theorem softSlice_factor (c : Constants) {a : ℝ} (ha : 0 < a) (s : ℝ)
    (q : Shell 2) (k : Shell 1) (hq : ∀ i, q i ≠ 0) (z : ℂ) :
    (jac c q : ℂ) *
        (cis (-(s/c.hbar * (total (Fin.append q (a^6 • k))).1)) *
          ((((Real.sqrt 3 * a^(-8:ℤ) : ℝ) : ℂ) / 3) * z) /
          (jac c (Fin.append q (a^6 • k)) : ℂ)) =
      softSliceWeight c a s k * (cis (-(s/c.hbar * (total q).1)) *
        (((a⁻¹^2 : ℝ) : ℂ) * z)) := by
  have hj : jac c (Fin.append q (a^6 • k)) = jac c q * jac c (a^6 • k) := by
    simp only [jac,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  have hq' := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hq).ne'
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [softSlice_phase,hj,softSliceWeight,show a^(-8:ℤ) = (a^8)⁻¹ by norm_num [zpow_neg]]
  push_cast
  by_cases hk : (jac c (a^6 • k) : ℂ) = 0
  · simp [hk]
  field_simp

set_option maxHeartbeats 900000 in
theorem softSlice_output (p : Packets x) (h : Hard U V) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {v : Sector 3},
      supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v →
      (∀ k ∉ {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R}, ∀ i, v k i = 0) →
      ∀ s : ℝ, ∀ j : Spins 1, ∀ᵐ k : Shell 1 ∂volume, ‖k 0‖ ∈ Icc r R →
      (softSliceCut a (permutedShellSet V)).indicator
        (spectator (r := 2) x (x.F.free s (p.inject 3 (softPacket a v))) ((c.hbar⁻¹*a^6) • k) j)
        =ᵐ[volume] softSliceWeight c a s k • softSliceTimed c a s (softSlice v k j) := by
  obtain ⟨hc,⟨δ,hδ,hlegs⟩,_⟩ := softBand_data (R := R) h hr
  filter_upwards [self_mem_nhdsWithin,softHard_smaller (R := R) h hr,
    softHard_smaller (R := R) (softHard_enclosure h) hr] with a ha hs hs' v hv hv₀ s j
  have ha' : 0 < a := ha
  have ho := ordered_softPacket c ha' v
    (ordered_cartesian_supported c hc
      (fun k hk i => norm_pos_iff.mp (hδ.trans_le (hlegs k hk i))) hv)
  have hw : x.F.wave 3 (p.inject 3 (softPacket a v)) =ᵐ[volume]
      cartesian c (symmetrize (softPacket a v)) := by
    rw [fastTimed_cartesian_symmetrize]
    exact p.same 3 _ ho
  have hfree := fastRadial_lab_wave hw (s/c.hbar)
  rw [mul_comm c.hbar,div_mul_cancel₀ _ c.quantum.ne'] at hfree
  have h₀ := ae_wave_append_dilate c (r := 2) (n := 1) hfree
  have hscale : c.hbar⁻¹*a^6 ≠ 0 := by positivity [c.quantum]
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 1)) hscale).ae h₀]
    with k hk hk'
  filter_upwards [hk,ae_shell_leg_ne_zero 2] with q hq hq'
  by_cases hmem : a⁻¹ • q ∈ permutedShellSet V
  · have hqk := hs' (Fin.append (a⁻¹ • q) k) (by
      have he : firstTwo (Fin.append (a⁻¹ • q) k) = a⁻¹ • q := by
        funext i
        fin_cases i <;> rfl
      exact he.symm ▸ hmem) hk'
    rw [← softDilation_apply ha',softSlice_append] at hqk
    have he : c.hbar • Fin.append (c.hbar⁻¹ • q) ((c.hbar⁻¹*a^6) • k) =
        Fin.append q (a^6 • k) := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [Pi.smul_apply,Fin.append_left,smul_inv_smul₀ c.quantum.ne']
      simp only [Pi.smul_apply,Fin.append_right,mul_smul,smul_inv_smul₀ c.quantum.ne']
    rw [indicator_of_mem (show q ∈ softSliceCut a (permutedShellSet V) from hmem)]
    funext i
    simp only [spectator,invariant,hq,cartesian,he,labTimedSector,softSliceTimed,
      Pi.smul_apply,smul_eq_mul,rescalePacket]
    rw [softSlice_average ha' v (softSlice_small ha' hv₀ hs) q k i j hqk]
    exact softSlice_factor c ha' s q k hq' _
  rw [indicator_of_notMem (show q ∉ softSliceCut a (permutedShellSet V) from hmem)]
  funext i
  have hz (σ : Equiv.Perm (Fin 2)) :
      softSlice v k j ((a⁻¹ • q) ∘ σ) (i ∘ σ) = 0 := by
    apply hv₀
    intro hm
    have he : firstTwo (Fin.append ((a⁻¹ • q) ∘ σ) k) = (a⁻¹ • q) ∘ σ := by
      funext l
      fin_cases l <;> rfl
    exact hmem ⟨σ,he ▸ hm.1⟩
  simp only [Pi.zero_apply,Pi.smul_apply,softSliceTimed,labTimedSector,rescalePacket,
    symmetrize,hz,Finset.sum_const_zero,zero_div,mul_zero,smul_zero]

end QG.Scalar.Scattering
