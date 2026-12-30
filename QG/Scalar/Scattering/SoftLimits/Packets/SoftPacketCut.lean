import QG.Scalar.Scattering.PhaseSpace.Invariance
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

/-! The three-particle cut on the anisotropically scaled output packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical

private theorem softPacket_energy_le {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (k : Shell 3) :
    (total (![a • k 0, a • k 1, a ^ 6 • k 2] : Shell 3)).1 ≤ a * (total k).1 := by
  have hPow : a ^ 6 ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one ha ha₁ (show (1 : ℕ) ≤ 6 by decide)
  simp only [total, nullVec, Fin.sum_univ_three]
  change ‖a • k 0‖ + ‖a • k 1‖ + ‖a ^ 6 • k 2‖ ≤ a * (‖k 0‖ + ‖k 1‖ + ‖k 2‖)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (pow_nonneg ha 6)]
  linarith only [mul_le_mul_of_nonneg_right hPow (norm_nonneg (k 2))]

/-- A common threshold from the support's energy ceiling puts every ordered
anisotropic output packet inside the physical three-particle cut. -/
theorem softPacket_cut {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) {P : Set (Shell 3)} {D : ℝ} (hD : 0 < D)
    (hP : ∀ k ∈ P, (total k).1 ≤ D) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ v, supported P v → Ordered (cartesian c v) →
      LowerClock.cut x B 3 (p.inject 3 (softPacket a v)) = p.inject 3 (softPacket a v) := by
  let C := c.mass * Real.exp (-((3 : ℝ) ^ 2))
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos (lt_min hB hC) hD))] with a ha
  have hCap : a * D < min B C := (lt_div_iff₀ hD).mp (ha.2.trans_le (min_le_right _ _))
  have ha₁ : a ≤ 1 := ha.2.le.trans (min_le_left _ _)
  intro v hv hOrd
  let w := softPacket a v
  let V := p.inject 3 w
  let Q := (fun k : Shell 3 => ![a • k 0, a • k 1, a ^ 6 • k 2]) '' P
  have hSupported : supported Q w := supported_softPacket hv ha.1
  have hOrdered : Ordered (cartesian c w) := ordered_softPacket c ha.1 v hOrd
  have hEnergy (q : Shell 3) (hq : q ∈ Q) : (total q).1 ≤ a * D := by
    obtain ⟨k, hk, rfl⟩ := hq
    exact (softPacket_energy_le ha.1.le ha₁ k).trans
      (mul_le_mul_of_nonneg_left (hP k hk) ha.1.le)
  have hOutside (σ : Equiv.Perm (Fin 3)) : ∀ᵐ k ∂volume,
      (c.hbar • k) ∘ σ ∉ Q → w ((c.hbar • k) ∘ σ) = 0 :=
    (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) c.quantum.ne').ae
        hSupported.2)
  have hSupport : ∀ᵐ k ∂volume, (freeTotal c.hbar k).1 ∉ LowerClock.energySlice c B 3 →
      x.F.wave 3 V k = 0 := by
    filter_upwards [p.same 3 w hOrdered, ae_all_iff.mpr hOutside, ae_shell_leg_ne_zero 3]
      with k hk hOut hLeg hMiss
    have hPos : 0 < (freeTotal c.hbar k).1 := by
      rw [freeTotal_eq_total, total, Prod.fst_sum]
      exact Finset.sum_pos (fun j _ => norm_pos_iff.mpr (smul_ne_zero c.quantum.ne' (hLeg j)))
        Finset.univ_nonempty
    have hZero (σ : Equiv.Perm (Fin 3)) : w ((c.hbar • k) ∘ σ) = 0 := by
      apply hOut σ
      intro hMem
      have hE := hEnergy _ hMem
      rw [total_perm, ← freeTotal_eq_total] at hE
      have hSmall := hE.trans_lt hCap
      apply hMiss
      rw [LowerClock.energySlice_eq B 3 (by decide)]
      exact ⟨⟨hPos, hSmall.trans_le (min_le_left _ _)⟩, hSmall.le.trans (min_le_right _ _)⟩
    have hScale (σ : Equiv.Perm (Fin 3)) : c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ := rfl
    change x.F.wave 3 V k = _ at hk
    rw [hk]
    funext j
    simp only [symmetrize, cartesian, hScale, hZero, Pi.zero_apply, zero_div, Finset.sum_const_zero]
  change LowerClock.cut x B 3 V = V
  apply wave_extensionality x.F
  intro n
  by_cases hn : 3 = n
  · subst n
    have hCount : 3 ∈ Finset.Icc (2 : ℕ) 3 := by decide
    filter_upwards [LowerClock.cut_wave x B 3 3 V, hSupport] with k hk hZ
    by_cases he : (freeTotal c.hbar k).1 ∈ LowerClock.energySlice c B 3
    · rw [hk, ite_eq_left ⟨hCount, he⟩]
    · rw [hk, ite_eq_right (fun h => he h.2), hZ he]
  · filter_upwards [LowerClock.cut_wave x B 3 n V, p.others 3 w hOrdered n hn] with k hk hZ
    change x.F.wave n V k = 0 at hZ
    simpa only [hZ, ite_self] using hk

end QG.Scalar.Scattering
