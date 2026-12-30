import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandDistance
import QG.Scalar.Scattering.Radial.SoftPoleWindows

/-! Last-slot selection and finite angular bands on the observed soft annulus. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.ActiveBands

open private timelike_pair_leg_ne_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil

/-- A compact future-timelike family has hard leg and mass floors, with
no opposite-side conditions when the other family is empty. -/
theorem softHard_empty {V : Set (Shell 2)} (hV : IsCompact V)
    (hfuture : ∀ y ∈ V, total y ∈ futureCone) : Hard (∅ : Set (Shell 2)) V := by
  let floor (y : Shell 2) := min (invariantMass (total y)) (min ‖y 0‖ ‖y 1‖)
  have hm : Continuous (fun y : Shell 2 => invariantMass (total y)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  have hfloor : Continuous floor :=
    hm.min ((continuous_apply (0 : Fin 2)).norm.min (continuous_apply (1 : Fin 2)).norm)
  obtain ⟨δ, hδ, hlower⟩ := hV.exists_forall_le' hfloor.continuousOn (fun y hy =>
    lt_min (invariantMass_pos_of_future _ (hfuture y hy)) (lt_min
      (norm_pos_iff.mpr (timelike_pair_leg_ne_zero y (hfuture y hy) 0))
      (norm_pos_iff.mpr (timelike_pair_leg_ne_zero y (hfuture y hy) 1))))
  refine ⟨isCompact_empty, hV, δ, hδ, by simp, ?_, by simp⟩
  intro y hy
  have h := hlower y hy
  simp only [floor, le_min_iff] at h
  exact ⟨fun j => by fin_cases j; exacts [h.2.1, h.2.2], h.1⟩

/-- On the observed anisotropic band the ordinary block vanishes. The
weight of each marked species is evaluated at the last slot. -/
theorem softBandWindows (A : CollisionData) (c : Constants)
    {V : Set (Shell 2)} (hV : IsCompact V) (hfuture : ∀ y ∈ V, total y ∈ futureCone)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      let q : Shell 3 := ![a • k 0, a • k 1, a ^ 6 • k 2]
      ∀ p : Shell 2, total p = total q →
        ordinaryBlock A c p q = 0 ∧ ∀ (o : Bool) (w : ℝ → ℝ) i j,
          weightedMark A c o w p q i j = if softOriginal i j = o then
            (w (markDistance o p q 2) : ℂ) * prescribedBlock A c true 2 3 p q i j else 0 := by
  obtain ⟨δ, hδ, K, hK, hband⟩ :=
    softPhysicalRho_bounds (R := R) (softHard_empty hV hfuture) hr
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, softPole_windows A c hδ hK,
    softLastBlock_band A c hδ hK] with a ha hpole hblock
  intro k hk hmark q p hcon
  obtain ⟨hm, hsoft, hhard⟩ := hband a ha k hk hmark p hcon
  obtain ⟨hOrd, hPrescribed⟩ := hblock p q hcon hm hsoft hhard
  refine ⟨?_, fun o w i j => ?_⟩
  · funext i j
    simp [ordinaryBlock, hOrd]
  · rw [hPrescribed]
    exact (hpole p q hcon hm hsoft hhard).2 o w i j

/-- A common finite tail bound works for both species throughout the
conserving hard supports and the observed soft annulus. -/
theorem softBandTail (A : CollisionData) (c : Constants) (d : Canonical.ActiveBands.Data)
    {U V : Set (Shell 2)} (h : Hard U V) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ N : ℕ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ∀ k : Shell 3,
      firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      let q : Shell 3 := ![a • k 0, a • k 1, a ^ 6 • k 2]
      total (a • x) = total q → ∀ j ≥ N, ∀ o : Bool, weightedMark A c o (d.angular j) (a • x) q = 0 := by
  obtain ⟨δ, hδ, hDistance⟩ := softBandDistance h
  obtain ⟨_, hV, e, he, _, hVfloor, _⟩ := h
  have hfuture (y : Shell 2) (hy : y ∈ V) : total y ∈ futureCone :=
    ordinary_total_future_of_mass_pos y (he.trans_le (hVfloor y hy).2)
  obtain ⟨_, L, _, _, hsupport⟩ := d.support
  have hdyad : Tendsto (fun j => L * dyad j) atTop (𝓝 0) := by
    simpa only [dyad, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul L
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℕ)).and (hdyad.eventually (gt_mem_nhds hδ)))
  let K : ℝ := max 1 R
  have hcont : Continuous (fun a : ℝ => a ^ 5 * K) := by fun_prop
  have hscale : Tendsto (fun a : ℝ => a ^ 5 * K) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (5 : ℕ) ≠ 0), zero_mul] using
      (hcont.continuousAt (x := 0)).tendsto
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ 5 * K < δ :=
    (hscale.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
  refine ⟨N, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsmall, softBandWindows A c hV hfuture hr R]
    with a ha haδ hwindow
  intro x hx k hk hann q hcon j hj o
  have ha' : 0 < a := ha
  let q₀ : Shell 3 := ![k 0, k 1, a ^ 5 • k 2]
  have hq : q = a • q₀ := by
    funext l
    fin_cases l
    · rfl
    · rfl
    · change a ^ 6 • k 2 = a • (a ^ 5 • k 2)
      rw [smul_smul, ← pow_succ']
  have hq₀ : firstTwo q₀ ∈ V := hk
  have hnorm : ‖q₀ 2‖ ≤ δ := by
    change ‖a ^ 5 • k 2‖ ≤ δ
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha'.le 5)]
    exact (mul_le_mul_of_nonneg_left (hann.2.trans (le_max_right 1 R))
      (pow_nonneg ha'.le 5)).trans haδ.le
  have hcon₀ : total x = total q₀ := by
    apply smul_right_injective Four ha'.ne'
    simpa only [hq, total_smul a ha'.le] using hcon
  have hgap : δ ≤ markDistance o (a • x) q 2 := by
    rw [hq]
    exact hDistance x hx q₀ hq₀ hnorm hcon₀ a ha' o
  obtain ⟨hj₁, hjδ⟩ := hN j hj
  have hzero : d.angular j (markDistance o (a • x) q 2) = 0 := by
    by_contra hn
    have hnonzero : j ≠ 0 := (zero_lt_one.trans_le hj₁).ne'
    exact (not_lt_of_ge (hgap.trans ((hsupport j _ hn).2.resolve_left hnonzero))) hjδ
  funext i l
  rw [(hwindow k hk hann (a • x) hcon).2 o (d.angular j) i l]
  change (if softOriginal i l = o then
    (d.angular j (markDistance o (a • x) q 2) : ℂ) *
      prescribedBlock A c true 2 3 (a • x) q i l else 0) = 0
  simp only [hzero, Complex.ofReal_zero, zero_mul, ite_self]

end QG.Scalar.Scattering
