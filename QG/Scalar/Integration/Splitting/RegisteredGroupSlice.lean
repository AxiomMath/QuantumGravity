import QG.Scalar.Integration.Splitting.RegisteredGroupSpectators
import QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

/-! Decay and transport through spectator-dependent rows on labelled packets. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Scattering
open ScalarConversion (spectatorFibres)
open private tendsto_L2_zero_of_dominated from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

set_option autoImplicit false

/-- Almost-everywhere decay under a uniformly bounded field of active rows gives
strong decay of the full labelled packet at the same time end. -/
theorem groupSlice_decay (c : Constants) {a b n : ℕ}
    (A : Modes n → Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b))
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n)))
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres b n (T u) z = A z (spectatorFibres a n u z))
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᵐ z ∂dm n, ‖A z‖ ≤ C)
    (π : SignedPhasePartition (a+n)) (out : Bool)
    (h : ∀ᵐ z ∂dm n, ∀ u, Tendsto (fun t => A z (groupActivePhase c z.1 π t u))
      (times out) (𝓝 0)) :
    ∀ u, Tendsto (fun t => T (fieldPacketPhase (dm (a+n)) c measurable_fst π t u))
      (times out) (𝓝 0) := by
  intro u
  let : (times out).IsCountablyGenerated := by unfold times; split <;> infer_instance
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  let v := spectatorFibres a n u
  let K := spectatorFibres b n
  let g (j : ℕ) := K (T (fieldPacketPhase (dm (a+n)) c measurable_fst π (t j) u))
  have hCoe (j : ℕ) : ∀ᵐ z ∂dm n, g j z = A z (groupActivePhase c z.1 π (t j) (v z)) := by
    filter_upwards [hT (fieldPacketPhase (dm (a+n)) c measurable_fst π (t j) u),
      groupSpectator_phase (a := a) (n := n) c π (t j) u] with z hz hπ
    exact hz.trans (congrArg (A z) hπ)
  have hDom (j : ℕ) : ∀ᵐ z ∂dm n, ‖g j z‖ ≤ C * ‖v z‖ := by
    filter_upwards [hCoe j, hBound] with z hz hNorm
    rw [hz]
    exact ((A z).le_opNorm _).trans (mul_le_mul hNorm
      ((groupActivePhase c z.1 π (t j)).norm_map (v z)).le (norm_nonneg _) hC)
  have hLim : ∀ᵐ z ∂dm n, Tendsto (fun j => ‖g j z‖) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hCoe, h] with z hz hDecay
    simp only [hz]
    simpa only [norm_zero, Function.comp_def] using ((hDecay (v z)).comp ht).norm
  have hInt : Integrable (fun z => (C * ‖v z‖)^2) (dm n) := by
    simpa only [mul_pow] using ((Lp.memLp v).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (C^2)
  have hStrong := tendsto_L2_zero_of_dominated g hInt hDom hLim
  have hPull := (K.symm.continuous.tendsto 0).comp hStrong
  simpa only [map_zero, Function.comp_def, g, K.symm_apply_apply] using hPull

/-- Exact transport on almost every spectator fibre transports the full
labelled phase, keeping the spectator coordinates fixed. -/
theorem groupSlice_transport (c : Constants) {a b n : ℕ}
    (A : Modes n → Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b))
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n)))
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres b n (T u) z = A z (spectatorFibres a n u z))
    (π : SignedPhasePartition (a+n)) (ρ : SignedPhasePartition (b+n))
    (h : ∀ᵐ z ∂dm n, ∀ t u, A z (groupActivePhase c z.1 π t u) =
      groupActivePhase c z.1 ρ t (A z u)) :
    ∀ t u, T (fieldPacketPhase (dm (a+n)) c measurable_fst π t u) =
      fieldPacketPhase (dm (b+n)) c measurable_fst ρ t (T u) := by
  intro t u
  apply (spectatorFibres b n).injective
  apply Lp.ext
  filter_upwards [hT (fieldPacketPhase (dm (a+n)) c measurable_fst π t u),
    groupSpectator_phase (a := a) (n := n) c π t u,
    groupSpectator_phase (a := b) (n := n) c ρ t (T u), hT u, h]
    with z hIn hπ hρ hOut hTransport
  rw [hIn, hπ, hρ, hOut]
  exact hTransport t _

end QG.Scalar.Integration.RegisteredSplitting
