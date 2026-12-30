import QG.Scalar.Measurements.Stations.Ward.StationWardStrip
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace QG.Scalar.Fields
open ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_ward_window {b : ℝ} (hb : 0 < b) :
    ∃ s l r d T h : ℝ, StationWardStrip s l (b/4) r d b ∧ l ≤ T ∧ 0 < T ∧ T < h ∧
      h < b ∧ T+h < b ∧
      ∃ ψ : QuotientPoint → ℝ, StationWaveWindow 0 T h ψ ∧
        ∀ q ∈ Icc s l ×ˢ Icc (0:ℝ) d, ψ =ᶠ[𝓝 q] (fun _ => 1) := by
  have hStrip : StationWardStrip (b/32) (b/16) (b/4) (3*b/8) (b/2) b := by
    constructor <;> linarith only [hb]
  refine ⟨b/32, b/16, 3*b/8, b/2, b/8, 3*b/4, hStrip, by linarith only [hb],
    by linarith only [hb], by linarith only [hb], by linarith only [hb],
    by linarith only [hb], ?_⟩
  let K : Set QuotientPoint := Icc (b/32) (b/16) ×ˢ Icc (0:ℝ) (b/2)
  let O : Set QuotientPoint := {p | (0:ℝ) < p.1 ∧ p.1 < b/8 ∧ p.1+p.2 < 3*b/4}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hKO : K ⊆ O := by
    rintro ⟨t,x⟩ ⟨⟨hlo,hhi⟩,⟨_,hx⟩⟩
    change 0 < t ∧ t < b/8 ∧ t+x < 3*b/4
    exact ⟨by linarith only [hb,hlo], by linarith only [hb,hhi], by linarith only [hb,hhi,hx]⟩
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨M,hM,hLM,hMO⟩ := exists_compact_between hL hO hLO
  obtain ⟨ψ,hψ,hRange,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLM
  have hSub : tsupport ψ ⊆ M := by
    change closure (Function.support ψ) ⊆ M
    rw [hSupp]
    exact closure_minimal interior_subset hM.isClosed
  refine ⟨ψ,⟨hψ,hM.of_isClosed_subset (isClosed_tsupport ψ) hSub,?_,
    fun _ hp => hMO (hSub hp)⟩,?_⟩
  · intro p
    have hh := hRange (mem_range_self p)
    exact (abs_of_nonneg hh.1).trans_le hh.2
  · intro p hp
    exact (isOpen_interior.eventually_mem (hKL hp)).mono fun q hq =>
      (hOne q).mp (interior_subset hq)

end QG.Scalar.Fields
