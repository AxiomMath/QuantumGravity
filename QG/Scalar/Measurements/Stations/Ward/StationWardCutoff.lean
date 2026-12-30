import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Ward.StationWardStrip

/-! A smooth cutoff for the closed strip with strict temporal and radial margins. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationWardStrip.cutoff {s l t r d b : ℝ}
    (U : StationWardStrip s l t r d b) (gap : l+d < b) :
    ∃ T a h : ℝ, l < T ∧ d < a ∧ T+a < h ∧ h < b ∧
    ∃ ψ : ℝ × ℝ → ℝ, StationWaveWindow 0 T h ψ ∧
      (∀ q ∈ tsupport ψ, q.2 < a) ∧
      ∀ q ∈ Icc s l ×ˢ Icc (0:ℝ) d, ψ =ᶠ[𝓝 q] (fun _ => 1) := by
  let ε := (b - (l+d)) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr gap) (by norm_num)
  let T := l + ε
  let a := d + ε
  let h := l + d + 3 * ε
  have hlT : l < T := lt_add_of_pos_right l hε
  have hda : d < a := lt_add_of_pos_right d hε
  have hTa : T+a < h := by
    dsimp only [T, a, h]
    linarith only [hε]
  have hhb : h < b := by
    dsimp only [h, ε]
    linarith only [gap]
  let K := Icc s l ×ˢ Icc (0:ℝ) d
  let O : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < T ∧ q.2 < a}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const))
  have hKO : K ⊆ O := fun _ hq =>
    ⟨U.start.trans_le hq.1.1, hq.1.2.trans_lt hlT, hq.2.2.trans_lt hda⟩
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨M,hM,hLM,hMO⟩ := exists_compact_between hL hO hLO
  obtain ⟨ψ,hψ,hRange,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLM
  have hSub : tsupport ψ ⊆ M := by
    change closure (Function.support ψ) ⊆ M
    rw [hSupp]
    exact closure_minimal interior_subset hM.isClosed
  have hSupport := hSub.trans hMO
  refine ⟨T, a, h, hlT, hda, hTa, hhb, ψ,
    ⟨hψ, hM.of_isClosed_subset (isClosed_tsupport ψ) hSub, ?_, ?_⟩, ?_, ?_⟩
  · intro q
    have hq := hRange (mem_range_self q)
    exact (abs_of_nonneg hq.1).trans_le hq.2
  · intro q hq
    obtain ⟨ht₀, htT, hra⟩ := hSupport hq
    exact ⟨ht₀, htT, (add_lt_add htT hra).trans hTa⟩
  · intro q hq
    exact (hSupport hq).2.2
  · intro q hq
    exact (isOpen_interior.eventually_mem (hKL hq)).mono fun p hp =>
      (hOne p).mp (interior_subset hp)

end QG.Scalar.Measurements.Stations
