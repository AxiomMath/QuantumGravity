import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardMargins
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkImage
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBound

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel

open private softMark_cross_floor softMark_annulus_unscale
  from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBound
private theorem softMarkCutoff_band_compact (c : Constants) (r R : ℝ) :
    IsCompact {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R} := by
  have hClosed : IsClosed {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R} :=
    isClosed_Icc.preimage (by fun_prop)
  refine (isCompact_closedBall (0 : Shell 1) (R / c.hbar)).of_isClosed_subset hClosed ?_
  intro k hk
  have hNorm : ‖k‖ = ‖k 0‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
      (norm_le_pi_norm _ _)
    fin_cases j
    exact le_rfl
  have hR : ‖c.hbar • k 0‖ ≤ R := hk.2
  rw [Metric.mem_closedBall, dist_zero_right, hNorm, le_div_iff₀ c.quantum]
  simpa only [norm_smul, Real.norm_of_nonneg c.quantum.le, mul_comm c.hbar] using hR

/-- An output cutoff identically one on the tested band, with a separation
margin for the displaced incoming hard pair. -/
structure SoftMarkCutoff (c : Constants) (P Q : Set (Shell 2)) (r R : ℝ) where
  weight : Shell 1 × Shell 2 → ℝ
  continuous : Continuous weight
  bound (x) : weight x ∈ Icc (0:ℝ) 1
  on_band {k : Shell 1} {q : Shell 2} :
    ‖c.hbar • k 0‖ ∈ Icc r R → q ∈ softMarkPairCut c Q → weight (k,q) = 1
  ε : ℝ
  δ : ℝ
  M : ℝ
  margin : 0 < ε
  lower : 0 < δ
  upper : 0 < M
  band {k : Shell 1} {q : Shell 2} : weight (k,q) ≠ 0 →
    ‖k 0‖ ∈ Icc δ M ∧ ∀ i, ‖q i‖ ∈ Icc δ M
  miss {k : Shell 1} {q u : Shell 2} : weight (k,q) ≠ 0 →
    u ∈ softMarkPairCut c P → dist u q ≤ ε → False
  cross {k : Shell 1} {q u : Shell 2} {p : Space3} : weight (k,q) ≠ 0 →
    u ∈ softMarkPairCut c P → dist u (softMarkInput true q p) ≤ ε →
      ‖p‖ ∈ Icc δ M ∧ ‖q 0-p‖ ∈ Icc δ M ∧ ∀ i, ‖u i‖ ∈ Icc δ M

set_option maxHeartbeats 1400000 in
theorem softMark_cutoff (c : Constants) {P Q : Set (Shell 2)} (hard : Hard P Q)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    Nonempty (SoftMarkCutoff c P Q r R) := by
  obtain ⟨e, he, P', Q', hard', hP', hQ', _⟩ := softHardMargins (hard_permutedShellSet hard)
  obtain ⟨δ', hδ', M', hM', hPband, hQband⟩ := fastCubic_annulus c hard'
  obtain ⟨m, hm, hpFloor⟩ := softMark_cross_floor c (hard_permutedShellSet hard')
  let ε := e / c.hbar
  let δ := min ((r/2) / c.hbar) (min δ' m)
  let M := max ((2*R) / c.hbar) (2*M')
  have hε : 0 < ε := div_pos he c.quantum
  have hδ : 0 < δ := lt_min (div_pos (half_pos hr) c.quantum) (lt_min hδ' hm)
  have hM : 0 < M := (mul_pos two_pos hM').trans_le (le_max_right _ _)
  have hδP : δ ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
  have hδp : δ ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have hMP : M' ≤ M := (by linarith : M' ≤ 2*M').trans (le_max_right _ _)
  have hLower {u v : Shell 2} (hu : u ∈ softMarkPairCut c P) (hd : dist v u ≤ ε) :
      c.hbar • v ∈ P' := by
    apply hP' _ hu
    rw [dist_smul₀, Real.norm_of_nonneg c.quantum.le, mul_comm]
    exact (le_div_iff₀ c.quantum).mp hd
  have hUpper {u v : Shell 2} (hu : u ∈ softMarkPairCut c Q) (hd : dist v u ≤ ε) :
      c.hbar • v ∈ Q' := by
    apply hQ' _ hu
    rw [dist_smul₀, Real.norm_of_nonneg c.quantum.le, mul_comm]
    exact (le_div_iff₀ c.quantum).mp hd
  let K : Set (Shell 1 × Shell 2) :=
    {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R} ×ˢ softMarkPairCut c Q
  let O : Set (Shell 1 × Shell 2) :=
    {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Ioo (r/2) (2*R)} ×ˢ
      Metric.thickening ε (softMarkPairCut c Q)
  have hK : IsCompact K := (softMarkCutoff_band_compact c r R).prod
    (softMarkPairCut_compact c hard.2.1)
  have hOpen : IsOpen O :=
    (isOpen_Ioo.preimage (by fun_prop)).prod Metric.isOpen_thickening
  have hKO : K ⊆ O := by
    rintro ⟨k, q⟩ ⟨hk, hq⟩
    refine ⟨⟨(half_lt_self hr).trans_le hk.1, hk.2.trans_lt ?_⟩,
      Metric.self_subset_thickening hε _ hq⟩
    linarith only [hr, hR]
  obtain ⟨χ, hOne, _, hχ, hBound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hOpen hKO
  have hSupported {k : Shell 1} {q : Shell 2} (h : χ (k,q) ≠ 0) :
      ‖c.hbar • k 0‖ ∈ Ioo (r/2) (2*R) ∧ c.hbar • q ∈ Q' := by
    have hO : (k,q) ∈ O := hχ (subset_tsupport χ h)
    obtain ⟨hk, hq⟩ := hO
    obtain ⟨q₀, hq₀, hNear⟩ := Metric.mem_thickening_iff.mp hq
    exact ⟨hk, hUpper hq₀ hNear.le⟩
  have hPlegs {u : Shell 2} (hu : c.hbar • u ∈ P') :
      ∀ i, ‖u i‖ ∈ Icc δ' M' := softMark_annulus_unscale c (hPband _ hu)
  have hQlegs {q : Shell 2} (hq : c.hbar • q ∈ Q') :
      ∀ i, ‖q i‖ ∈ Icc δ' M' := softMark_annulus_unscale c (hQband _ hq)
  have widen {v : ℝ} (hv : v ∈ Icc δ' M') : v ∈ Icc δ M :=
    ⟨hδP.trans hv.1, hv.2.trans hMP⟩
  refine ⟨⟨χ, χ.continuous, hBound, ?_, ε, δ, M, hε, hδ, hM, ?_, ?_, ?_⟩⟩
  · intro k q hk hq
    exact hOne (show (k,q) ∈ K from ⟨hk,hq⟩)
  · intro k q h
    obtain ⟨hk, hq⟩ := hSupported h
    have hkn : ‖c.hbar • k 0‖ = ‖k 0‖ * c.hbar := by
      rw [norm_smul, Real.norm_of_nonneg c.quantum.le, mul_comm]
    rw [hkn] at hk
    exact ⟨⟨(min_le_left _ _).trans ((div_le_iff₀ c.quantum).mpr hk.1.le),
      ((le_div_iff₀ c.quantum).mpr hk.2.le).trans (le_max_left _ _)⟩,
      fun j => widen (hQlegs hq j)⟩
  · intro k q u h hu hNear
    have hqP := hLower hu (by rwa [dist_comm])
    have hqQ := (hSupported h).2
    exact (hard_no_shared_leg le_rfl le_rfl hard' hqP hqQ rfl 0 0) rfl
  · intro k q u p h hu hNear
    have hq := (hSupported h).2
    let b := softMarkInput true q p
    have hb : c.hbar • b ∈ P' := hLower hu (by rwa [dist_comm])
    have hu' : c.hbar • u ∈ P' := hLower hu (by rw [dist_self]; exact hε.le)
    have hp := hpFloor q p
      ⟨Equiv.refl _, by simpa only [Equiv.coe_refl, Function.comp_id] using hb⟩
      ⟨Equiv.refl _, by simpa only [Equiv.coe_refl, Function.comp_id] using hq⟩
    have hb₀ : ‖p + q 1‖ ≤ M' := (hPlegs hb 0).2
    have hq₁ : ‖q 1‖ ≤ M' := (hQlegs hq 1).2
    have hpBound : ‖p‖ ≤ 2*M' := by
      calc
        ‖p‖ = ‖p + q 1 - q 1‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖p + q 1‖ + ‖q 1‖ := norm_sub_le _ _
        _ ≤ 2*M' := by linarith only [hb₀, hq₁]
    exact ⟨⟨hδp.trans hp, hpBound.trans (le_max_right _ _)⟩,
      widen (hPlegs hb 1), fun j => widen (hPlegs hu' j)⟩

end QG.Scalar.Scattering
