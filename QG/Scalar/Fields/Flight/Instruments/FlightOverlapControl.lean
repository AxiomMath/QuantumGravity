import QG.Scalar.Fields.Flight.Instruments.FlightOverlapLimit
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Boson.Joint

/-! An arbitrarily accurate common physical scale detects the ordinary limit. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem overlap_difference {H : Hilbert} {u : H.E} (hu : ‖u‖ = 1)
    (v w : H.E) : |‖⟪u,v⟫_ℂ‖ - ‖⟪u,w⟫_ℂ‖| ≤ ‖v - w‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← inner_sub_right]
  simpa only [hu,one_mul] using norm_inner_le_norm (𝕜 := ℂ) u (v-w)

private theorem overlap_move {H : Hilbert} {u : H.E} (hu : ‖u‖ = 1)
    (v w : H.E) (a : ℝ) : |‖⟪u,v⟫_ℂ‖ - ‖⟪u,w⟫_ℂ‖| ≤ ‖cis a • v - w‖ := by
  simpa only [inner_smul_right,norm_mul,Barriers.norm_cis,one_mul] using
    overlap_difference (H := H) hu (cis a • v) w

/-- Strongly continuous physical flights with arbitrary characters
on a common compact test imply ordinary amplitude continuity. -/
theorem flight_overlap_control {H : Hilbert} (S : Sectors H)
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (h : ∀ ε > (0:ℝ), ∃ (x : H.E) (y : ℕ → H.E), Tendsto y atTop (𝓝 x) ∧
      (∃ a : ℝ, ‖cis a • x - S.displacement g S.vac‖ ≤ ε) ∧
      ∀ n, ∃ b : ℝ, ‖cis b • y n - S.displacement (f n) S.vac‖ ≤ ε) :
    Tendsto (fun n => ampLp (f n)) atTop (𝓝 (ampLp g)) := by
  apply (ampLp_tendsto hf hg).mpr
  apply flight_overlap_limit S hf hg
  let u := S.displacement g S.vac
  have hu : ‖u‖ = 1 := ((S.displacement g).norm_map _).trans S.vac_norm
  have he : ‖⟪u,u⟫_ℂ‖ = 1 := by simp [inner_self_eq_norm_sq_to_K,hu]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨x,y,hy,⟨a,ha⟩,hFit⟩ := h _ hq
  have hx := (overlap_move (H := H) hu x u a).trans ha
  rw [he] at hx
  filter_upwards [Metric.tendsto_nhds.mp hy _ hq] with n hn
  obtain ⟨b,hb⟩ := hFit n
  rw [dist_eq_norm] at hn
  have hxy := (overlap_difference (H := H) hu (y n) x).trans_lt hn
  have hv := (overlap_move (H := H) hu (y n) _ b).trans hb
  change dist ‖⟪u,S.displacement (f n) S.vac⟫_ℂ‖ 1 < ε
  rw [Real.dist_eq]
  rw [abs_le] at hv hx
  rw [abs_lt] at hxy ⊢
  constructor <;> linarith only [hv,hxy,hx,hε]

end QG.Scalar.Fields
