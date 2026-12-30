import QG.Scalar.Dynamics.Radiation.Trials.BroadHistory

/-! Restrict the broad comparisons to a strictly increasing sequence of
indices. Extend input columns by zero before applying the original
vacuum comparison. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition

set_option autoImplicit false

theorem JointColumn.subseq {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {v : ℕ → H.E} (h : JointColumn E L v) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    JointColumn E (L ∘ φ) (v ∘ φ) := by
  intro m p hp
  obtain ⟨C, hC, hBound⟩ := h m p hp
  exact ⟨C, hC, hφ.eventually hBound⟩

private theorem jointColumn_extend {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {v : ℕ → H.E} {φ : ℕ → ℕ} (hL : ∀ᶠ n in atTop, 0 ≤ L n) (hφ : StrictMono φ)
    (h : JointColumn E (L ∘ φ) v) :
    JointColumn E L (Function.extend φ v (fun _ => 0)) := by
  intro m p hp
  obtain ⟨C, hC, hBound⟩ := h m p hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hBound
  refine ⟨C, hC, ?_⟩
  filter_upwards [hL, eventually_ge_atTop (φ N)] with n hn hnN
  by_cases hRange : ∃ j, φ j = n
  · obtain ⟨j, rfl⟩ := hRange
    rw [hφ.injective.extend_apply]
    exact hN j (hφ.le_iff_le.mp hnN)
  · rw [Function.extend_apply' _ _ _ hRange]
    exact ⟨0, graphMem.mpr (E.power m).graph.zero_mem, by
      rw [norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg hn _)⟩

private theorem jointColumn_map_subseq {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {F : ℕ → H.E → H.E} {φ : ℕ → ℕ} (hL : ∀ᶠ n in atTop, 0 ≤ L n) (hφ : StrictMono φ)
    (h : ∀ v, JointColumn E L v → JointColumn E L (fun n => F n (v n))) :
    ∀ v, JointColumn E (L ∘ φ) v → JointColumn E (L ∘ φ) (fun n => F (φ n) (v n)) := by
  intro v hv
  have hFull := h _ (jointColumn_extend hL hφ hv)
  simpa only [Function.comp_def, hφ.injective.extend_apply] using
    hFull.subseq hφ.tendsto_atTop

private theorem forwardExpansion_subseq {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {U V : ℕ → Unitary H H} {φ : ℕ → ℕ} (hL : ∀ᶠ n in atTop, 0 ≤ L n) (hφ : StrictMono φ)
    (h : ForwardExpansion E L U V) :
    ForwardExpansion E (L ∘ φ) (U ∘ φ) (V ∘ φ) := by
  intro v hv a ha
  obtain ⟨u, hu, hError⟩ := h _ (jointColumn_extend hL hφ hv) a ha
  refine ⟨u ∘ φ, hu.subseq hφ.tendsto_atTop, ?_⟩
  simpa only [Function.comp_apply, hφ.injective.extend_apply] using hφ.tendsto_atTop.eventually hError

end QG.Scalar.Dynamics.Einstein

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Einstein

/-- Both moving-frame comparisons restrict to strict subsequences of an
eventually nonnegative scale. -/
theorem BroadMotion.subseq {c : Constants} {x : Realized c} {S : Sectors x.H}
    {L : ℕ → ℝ} {a g : ℕ → Amp} {U : ℕ → Unitary x.H x.H}
    (h : BroadMotion x S L a g U) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hL : ∀ᶠ n in atTop, 0 ≤ L n) :
    BroadMotion x S (L ∘ φ) (a ∘ φ) (g ∘ φ) (U ∘ φ) := by
  obtain ⟨V, hBall⟩ := h.1
  obtain ⟨W, hTangent, hForward, hBackward, hExpansion⟩ := h.2
  have hTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine ⟨⟨V ∘ φ, ⟨?_, ?_⟩⟩, ⟨W ∘ φ, ?_, ?_, ?_, ?_⟩⟩
  · intro m hm ξ hξ
    obtain ⟨j, hj, hGraph⟩ := hBall.graph m hm ξ hξ
    exact ⟨j, hj, hTop.eventually hGraph⟩
  · intro ξ hξ
    obtain ⟨j, hj, hPrice⟩ := hBall.price ξ hξ
    exact ⟨j, hj, hTop.eventually hPrice⟩
  · obtain ⟨T, F, B, hSym, hLim, hBound, hIntertwine⟩ := hTangent
    exact ⟨T ∘ φ, F, B, fun n => hSym (φ n), fun u => (hLim u).comp hTop,
      hTop.eventually hBound, hTop.eventually hIntertwine⟩
  · exact Einstein.jointColumn_map_subseq hL hφ hForward
  · exact Einstein.jointColumn_map_subseq hL hφ hBackward
  · exact Einstein.forwardExpansion_subseq hL hφ hExpansion

end QG.Scalar.Dynamics.Radiation
