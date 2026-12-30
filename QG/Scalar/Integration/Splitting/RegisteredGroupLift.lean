import QG.Scalar.Integration.Splitting.RegisteredGroupSpectators
import QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

/-! Lift the two active signed phase alternatives through the labelled spectator fibres. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Scattering
open ScalarConversion (spectatorFibres)
open private tendsto_L2_zero_of_dominated from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Decay of the fixed-spectator active row gives strong decay of the full
labelled row on the signed packet, at the same time end. -/
theorem groupLift_decay (c : Constants) {a b n : ℕ}
    (A : Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b))
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n)))
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres b n (T u) z = A (spectatorFibres a n u z))
    (π : SignedPhasePartition (a+n)) (out : Bool)
    (h : ∀ (w : Shell n) u, Tendsto (fun t => A (groupActivePhase c w π t u)) (times out) (𝓝 0)) :
    ∀ u, Tendsto (fun t => T (fieldPacketPhase (dm (a+n)) c measurable_fst π t u))
      (times out) (𝓝 0) := by
  intro u
  let : (times out).IsCountablyGenerated := by
    cases out
    · change (atBot : Filter ℝ).IsCountablyGenerated
      infer_instance
    · change (atTop : Filter ℝ).IsCountablyGenerated
      infer_instance
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  let v := spectatorFibres a n u
  let K := spectatorFibres b n
  let g (j : ℕ) := K (T (fieldPacketPhase (dm (a+n)) c measurable_fst π (t j) u))
  have hCoe (j : ℕ) : ∀ᵐ z ∂dm n, g j z = A (groupActivePhase c z.1 π (t j) (v z)) := by
    filter_upwards [hT (fieldPacketPhase (dm (a+n)) c measurable_fst π (t j) u),
      groupSpectator_phase (a := a) (n := n) c π (t j) u] with z hz hπ
    exact hz.trans (congrArg A hπ)
  have hDom (j : ℕ) : ∀ᵐ z ∂dm n, ‖g j z‖ ≤ ‖A‖ * ‖v z‖ := by
    filter_upwards [hCoe j] with z hz
    rw [hz]
    exact (A.le_opNorm _).trans_eq (congrArg (‖A‖ * ·) ((groupActivePhase c z.1 π (t j)).norm_map (v z)))
  have hLim : ∀ᵐ z ∂dm n, Tendsto (fun j => ‖g j z‖) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hCoe] with z hz
    simp only [hz]
    simpa only [norm_zero, Function.comp_def] using ((h z.1 (v z)).comp ht).norm
  have hInt : Integrable (fun z => (‖A‖ * ‖v z‖)^2) (dm n) := by
    simpa only [mul_pow] using ((Lp.memLp v).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (‖A‖^2)
  have hStrong := tendsto_L2_zero_of_dominated g hInt hDom hLim
  have hPull := (K.symm.continuous.tendsto 0).comp hStrong
  simpa only [map_zero, Function.comp_def, g, K.symm_apply_apply] using hPull

/-- Exact active phase transport extends to the full labelled packet with
the same spectator ordering and measure. -/
theorem groupLift_transport (c : Constants) {a b n : ℕ}
    (A : Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b))
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n)))
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres b n (T u) z = A (spectatorFibres a n u z))
    (π : SignedPhasePartition (a+n)) (ρ : SignedPhasePartition (b+n))
    (h : ∀ (w : Shell n) t u, A (groupActivePhase c w π t u) = groupActivePhase c w ρ t (A u)) :
    ∀ t u, T (fieldPacketPhase (dm (a+n)) c measurable_fst π t u) =
      fieldPacketPhase (dm (b+n)) c measurable_fst ρ t (T u) := by
  intro t u
  apply (spectatorFibres b n).injective
  apply Lp.ext
  filter_upwards [hT (fieldPacketPhase (dm (a+n)) c measurable_fst π t u),
    groupSpectator_phase (a := a) (n := n) c π t u,
    groupSpectator_phase (a := b) (n := n) c ρ t (T u), hT u] with z hIn hπ hρ hOut
  rw [hIn, hπ, hρ, hOut]
  exact h z.1 t _


end QG.Scalar.Integration.RegisteredSplitting
