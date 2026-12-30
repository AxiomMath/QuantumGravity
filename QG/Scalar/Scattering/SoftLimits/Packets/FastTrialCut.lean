import QG.Scalar.Scattering.Radial.FastRadialFixed
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Free trial waves and the exact lower-clock cut at small positive dilation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

/-- Compact support and a positive leg floor give a common dilation threshold
for every ordered trial and every time. The free trial lies entirely in the
lower-clock cut at each count bound containing its occupation. -/
theorem fastTrial_free_cut {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} (hn : 2 ≤ n) {P : Set (Shell n)} (hP : IsCompact P)
    {δ : ℝ} (hδ : 0 < δ) (hlegs : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u : Sector n, supported P u →
      Ordered (cartesian c u) → ∀ t : ℝ,
      let U := x.F.free t (p.trial a u)
      (x.F.wave n U =ᵐ[volume]
        cartesian c (labTimedSector (t / c.hbar) (rescalePacket a (symmetrize u)))) ∧
      (∀ m, n ≠ m → x.F.wave m U =ᵐ[volume] 0) ∧
      ∀ N, n ≤ N → finiteCount x N U ∧ LowerClock.cut x B N U = U := by
  classical
  have hContinuous : Continuous (fun q : Shell n => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨D₀, hD₀⟩ := hP.bddAbove_image hContinuous.continuousOn
  let D := max 1 D₀
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hBound (q : Shell n) (hq : q ∈ P) : (total q).1 ≤ D :=
    (hD₀ (mem_image_of_mem _ hq)).trans (le_max_right _ _)
  have hPositive (q : Shell n) (hq : q ∈ P) : 0 < (total q).1 := by
    let j : Fin n := ⟨0, by omega⟩
    have hSum : ‖q j‖ ≤ ∑ i, ‖q i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (q i)) (Finset.mem_univ j)
    simpa only [total, Prod.fst_sum, nullVec] using hδ.trans_le ((hlegs q hq j).trans hSum)
  let C := c.mass * Real.exp (-((n : ℝ) ^ 2))
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hB hC) hD)] with a ha
  obtain ⟨ha, haSmall⟩ := ha
  have hCap : a * D < min B C := (lt_div_iff₀ hD).mp haSmall
  intro u hu hOrd t U
  have hRescaled := ordered_rescale c a ha u hOrd
  have hCommute : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
    funext fun k => funext (symmetrize_rescalePacket a u k)
  have hInitial : x.F.wave n (p.trial a u) =ᵐ[volume]
      cartesian c (rescalePacket a (symmetrize u)) := by
    rw [← hCommute, fastTimed_cartesian_symmetrize]
    exact p.same n _ hRescaled
  have hWave : x.F.wave n U =ᵐ[volume]
      cartesian c (labTimedSector (t / c.hbar) (rescalePacket a (symmetrize u))) := by
    have hTime : c.hbar * (t / c.hbar) = t := by
      rw [mul_comm c.hbar, div_mul_cancel₀ _ c.quantum.ne']
    simpa only [U, hTime] using fastRadial_lab_wave hInitial (t / c.hbar)
  have hOthers (m : ℕ) (hm : n ≠ m) : x.F.wave m U =ᵐ[volume] 0 := by
    filter_upwards [fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar t) m (p.trial a u),
      p.others n _ hRescaled m hm] with k hk hz
    change x.F.wave m U k =
      forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave m (p.trial a u) k at hk
    change x.F.wave m (p.trial a u) k = 0 at hz
    change x.F.wave m U k = 0
    simpa only [hz, smul_zero] using hk
  have hOutside (σ : Equiv.Perm (Fin n)) : ∀ᵐ k ∂volume,
      (a⁻¹ • (c.hbar • k)) ∘ σ ∉ P → u ((a⁻¹ • (c.hbar • k)) ∘ σ) = 0 := by
    have hScale :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) (inv_ne_zero ha.ne')).ae hu.2
    have hChart :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne').ae hScale
    exact (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hChart
  have hSupport : ∀ᵐ k ∂volume,
      (freeTotal c.hbar k).1 ∉ LowerClock.energySlice c B n → x.F.wave n U k = 0 := by
    filter_upwards [hWave, ae_all_iff.mpr hOutside] with k hk hOut hMiss
    have hZero (σ : Equiv.Perm (Fin n)) : u ((a⁻¹ • (c.hbar • k)) ∘ σ) = 0 := by
      apply hOut σ
      intro hMem
      let q := (a⁻¹ • (c.hbar • k)) ∘ σ
      have hRecover : a • q = c.hbar • (k ∘ σ) := by
        change a • (a⁻¹ • (c.hbar • (k ∘ σ))) = _
        rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      have hPerm : total (c.hbar • (k ∘ σ)) = freeTotal c.hbar k := by
        rw [freeTotal_eq_total]
        exact Equiv.sum_comp σ (fun i => nullVec (c.hbar • k i))
      have hEnergy : (freeTotal c.hbar k).1 = a * (total q).1 := by
        rw [← hPerm, ← hRecover, total_smul a ha.le]
        rfl
      have hSmall : a * (total q).1 < min B C :=
        (mul_le_mul_of_nonneg_left (hBound q hMem) ha.le).trans_lt hCap
      apply hMiss
      rw [LowerClock.energySlice_eq B n (by omega), hEnergy]
      exact ⟨⟨mul_pos ha (hPositive q hMem), hSmall.trans_le (min_le_left _ _)⟩,
        hSmall.le.trans (min_le_right _ _)⟩
    rw [hk]
    funext i
    simp only [cartesian, labTimedSector, rescalePacket, symmetrize, hZero,
      Pi.zero_apply, Finset.sum_const_zero, zero_div, mul_zero]
  refine ⟨hWave, hOthers, fun N hN => ⟨(finiteCount_iff N U).mpr
    (fun m hm => hOthers m (by omega)), ?_⟩⟩
  apply wave_extensionality x.F
  intro m
  by_cases hm : n = m
  · subst m
    have hCount : n ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hn, hN⟩
    filter_upwards [LowerClock.cut_wave x B N n U, hSupport] with k hk hz
    by_cases he : (freeTotal c.hbar k).1 ∈ LowerClock.energySlice c B n
    · simp [hk, hCount, he]
    · simp [hk, he, hz he]
  · filter_upwards [LowerClock.cut_wave x B N m U, hOthers m hm] with k hk hz
    change x.F.wave m U k = 0 at hz
    simpa only [hz, ite_self] using hk

end QG.Scalar.Scattering
