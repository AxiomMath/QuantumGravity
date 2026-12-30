import QG.Scalar.Fields.Newton.Spin.NewtonTaylorList

/-! Continuity of the active-spin values in the one-body amplitude norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false
set_option maxRecDepth 8192

private theorem spin_product_tendsto (j : ℕ)
    (f : ℕ → {f : Amp // Amplitude f}) (z : {f : Amp // Amplitude f})
    (h : Tendsto (fun i => ampLp (f i).val) atTop (𝓝 (ampLp z.val))) :
    Tendsto (fun i => newtonSpinProduct j (f i).property) atTop (𝓝 (newtonSpinProduct j z.property)) := by
  let δ (i : ℕ) := newtonSpinProduct j (f i).property - newtonSpinProduct j z.property
  have hz : Tendsto (fun _ : ℕ => ampLp z.val) atTop (𝓝 (ampLp z.val)) := tendsto_const_nhds
  have hInner : Tendsto (fun i => ⟪δ i, δ i⟫_ℂ) atTop (𝓝 0) := by
    have hPower := (((h.inner (𝕜 := ℂ) h).pow j).sub ((hz.inner (𝕜 := ℂ) h).pow j)).sub
      (((h.inner (𝕜 := ℂ) hz).pow j).sub ((hz.inner (𝕜 := ℂ) hz).pow j))
    convert hPower using 1
    · funext i
      simp only [δ, inner_sub_left, inner_sub_right, newtonSpinProduct_inner,
        ampLp_inner (f i).property (f i).property, ampLp_inner z.property (f i).property,
        ampLp_inner (f i).property z.property, ampLp_inner z.property z.property]
    · simp only [sub_self]
  have hNorm (i : ℕ) : Real.sqrt (⟪δ i, δ i⟫_ℂ).re = ‖δ i‖ := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp ((Complex.continuous_re.tendsto 0).comp hInner)
  change Tendsto (fun i => Real.sqrt (⟪δ i, δ i⟫_ℂ).re) atTop
    (𝓝 (Real.sqrt (Complex.re (0 : ℂ)))) at hSqrt
  simpa only [Complex.zero_re, Real.sqrt_zero, hNorm] using hSqrt

private theorem paired_value_tendsto (c : Constants) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (f : ℕ → {f : Amp // Amplitude f}) (z : {f : Amp // Amplitude f})
    (h : Tendsto (fun i => ampLp (f i).val) atTop (𝓝 (ampLp z.val))) :
    Tendsto (fun i => newtonPairedValue c hR hmK hC hK (f i)) atTop
      (𝓝 (newtonPairedValue c hR hmK hC hK z)) := by
  let T := newtonSpinRow c hR hmK hC hK
  have hPair := (spin_product_tendsto (m+2) f z h).inner (𝕜 := ℂ)
    ((T.continuous.tendsto _).comp (spin_product_tendsto (n+2) f z h))
  exact hPair.add ((Complex.continuous_conj.tendsto _).comp hPair)

variable (c : Constants) {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

local notation "value" => newtonTaylorPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
local notation "gram" => newtonGramPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn

private theorem taylor_pair_tendsto {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)
    (f : ℕ → {f : Amp // Amplitude f}) (z : {f : Amp // Amplitude f})
    (h : Tendsto (fun i => ampLp (f i).val) atTop (𝓝 (ampLp z.val))) :
    Tendsto (fun i => value ε A (f i)) atTop (𝓝 (value ε A z)) := by
  unfold newtonTaylorPair
  exact paired_value_tendsto c hR _ _ _ f z h

/-- A removal Gram is continuous under one-body amplitude convergence. -/
theorem newton_gram_pair_tendsto {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
    (f : ℕ → {f : Amp // Amplitude f}) (z : {f : Amp // Amplitude f})
    (h : Tendsto (fun i => ampLp (f i).val) atTop (𝓝 (ampLp z.val))) :
    Tendsto (fun i => gram hw hwC (f i)) atTop (𝓝 (gram hw hwC z)) := by
  unfold newtonGramPair
  exact taylor_pair_tendsto c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn _ _ f z h

private theorem list_map_sum_tendsto {α : Type*}
    {f : ℕ → {f : Amp // Amplitude f}} {z : {f : Amp // Amplitude f}}
    (xs : List α) (F : α → {f : Amp // Amplitude f} → ℂ)
    (hF : ∀ x, Tendsto (fun i => F x (f i)) atTop (𝓝 (F x z))) :
    Tendsto (fun i => (xs.map fun x => F x (f i)).sum) atTop (𝓝 ((xs.map fun x => F x z).sum)) := by
  induction xs with
  | nil => exact tendsto_const_nhds
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons] using (hF x).add ih

private theorem nested_list_map_sum_tendsto {α : Type*} {σ : α → Type*}
    {f : ℕ → {f : Amp // Amplitude f}} {z : {f : Amp // Amplitude f}}
    (ps : List α) (entries : (p : α) → List (σ p)) (F : (p : α) → σ p → {f : Amp // Amplitude f} → ℂ)
    (hF : ∀ p e, Tendsto (fun i => F p e (f i)) atTop (𝓝 (F p e z))) :
    Tendsto (fun i => (ps.map fun p => ((entries p).map fun e => F p e (f i)).sum).sum) atTop
      (𝓝 ((ps.map fun p => ((entries p).map fun e => F p e z).sum).sum)) := by
  exact list_map_sum_tendsto (f := f) (z := z) ps
    (fun p v => ((entries p).map fun e => F p e v).sum) fun p =>
      list_map_sum_tendsto (f := f) (z := z) (entries p) (F p) (hF p)

/-- The complete guarded Taylor list is continuous under one-body amplitude convergence. -/
theorem newton_taylor_list_tendsto {β : ℝ} (hβ : 0 ≤ β) (ps : List TrialRealTaylorTerm)
    (f : ℕ → {f : Amp // Amplitude f}) (z : {f : Amp // Amplitude f})
    (h : Tendsto (fun i => ampLp (f i).val) atTop (𝓝 (ampLp z.val))) :
    Tendsto (fun i => newtonTaylorList c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hβ ps (f i)) atTop
      (𝓝 (newtonTaylorList c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hβ ps z)) := by
  have hGram := newton_gram_pair_tendsto c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
    (w := fun _ => β) measurable_const (M := β) (fun _ => (abs_of_nonneg hβ).le) f z h
  have hList := nested_list_map_sum_tendsto (f := f) (z := z) ps TrialRealTaylorTerm.polarization
    (fun _ e v => value e.1 e.2 v) fun _ e =>
      taylor_pair_tendsto c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn e.1 e.2 f z h
  unfold newtonTaylorList
  exact hGram.add hList

end QG.Scalar.Fields
