import QG.Scalar.Fields.Returns.Closing.RareReturnSecondDerivative
import QG.Cutoffs.Differentiate

/-! Strong derivatives of the transported quadratic product and the associated
energy-graph estimate. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson QG.Spectral
open private movingUnitaryLimit from QG.Scalar.Fields.Returns.Closing.RareReturnWord

private theorem moving_action_derivative {H : Hilbert} (U : ℝ → Unitary H H)
    {x : ℝ → H.E} {t : ℝ} {y z : H.E}
    (hU : ∀ w, ContinuousAt (fun s => U s w) t)
    (hx : HasDerivAt x y t) (hz : HasDerivAt (fun s => U s (x t)) z t) :
    HasDerivAt (fun s => U s (x s)) (z + U t y) t := by
  simp only [hasDerivAt_iff_tendsto_slope_zero] at hx hz ⊢
  have hc : Tendsto (fun s => U (t + s) y) (𝓝[≠] (0 : ℝ)) (𝓝 (U t y)) := by
    have hShift : Continuous (fun s : ℝ => t + s) := continuous_const.add continuous_id
    have hs : Tendsto (fun s : ℝ => t + s) (𝓝[≠] 0) (𝓝 t) := by
      simpa only [add_zero] using (hShift.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hU y).tendsto.comp hs
  have h := movingUnitaryLimit (U := fun s => U (t + s)) (V := U t) hx hc
  exact (hz.add h).congr fun s => by
    rw [map_real_smul (U (t+s)) (U (t+s)).continuous, map_sub, ← smul_add, add_comm,
      sub_add_sub_cancel]

private theorem generator_smul {H : Hilbert} {T : PartialOp H} {v y : H.E}
    (h : Graph T v y) (a : ℂ) : Graph T (a • v) (a • y) :=
  graphMem.mpr (T.graph.smul_mem a (graphMem.mp h))

/-- For two Stone lines separated by a fixed unitary, the crossed derivative
is the second generator on the freely transported first generator output.
The two other terms are the square of each generator. -/
theorem rareReturn_transported_product_second {H : Hilbert} {G₁ G₂ : Spectrum H}
    {U₁ U₂ : ℝ → Unitary H H} (h₁ : Stone G₁ U₁) (h₂ : Stone G₂ U₂)
    (hU₂ : ∀ w, Continuous fun t => U₂ t w)
    (F : Unitary H H) {v y z : H.E} (hy : Graph G₁.operator v y) (hz : Graph G₁.operator y z)
    {a a₁ a₂ : ℝ → H.E} (ha : ∀ t, Graph G₂.operator (F (U₁ t v)) (a t))
    (ha₁ : ∀ t, Graph G₂.operator (F (U₁ t y)) (a₁ t))
    (ha₂ : ∀ t, Graph G₂.operator (a t) (a₂ t)) (hc₁ : Continuous a₁) :
    let u := fun t => U₂ t (F (U₁ t v))
    let du := fun t => Complex.I • U₂ t (a t + F (U₁ t y))
    let ddu := fun t => -(U₂ t (a₂ t + (2 : ℂ) • a₁ t + F (U₁ t z)))
    (∀ t, HasDerivAt u (du t) t) ∧ (∀ t, HasDerivAt du (ddu t) t) := by
  let x₀ (t : ℝ) := F (U₁ t v)
  let x₁ (t : ℝ) := F (U₁ t y)
  let x₂ (t : ℝ) := F (U₁ t z)
  have dx₀ (t : ℝ) : HasDerivAt x₀ (Complex.I • x₁ t) t := by
    have h := Cutoffs.fixedDerivative (unitaryOp F) (stoneAlong h₁ hy t).2
    change HasDerivAt x₀ (F (Complex.I • U₁ t y)) t at h
    simpa only [map_smul, x₁] using h
  have dx₁ (t : ℝ) : HasDerivAt x₁ (Complex.I • x₂ t) t := by
    have h := Cutoffs.fixedDerivative (unitaryOp F) (stoneAlong h₁ hz t).2
    change HasDerivAt x₁ (F (Complex.I • U₁ t z)) t at h
    simpa only [map_smul, x₂] using h
  have da (t : ℝ) : HasDerivAt a (Complex.I • a₁ t) t :=
    Cutoffs.closedDerivative (multClosed G₂ freqMeas) dx₀ ha
      (fun s => generator_smul (ha₁ s) Complex.I) (hc₁.const_smul _) t
  constructor
  · intro t
    have h := moving_action_derivative U₂ (fun w => (hU₂ w).continuousAt)
      (dx₀ t) (stoneAlong h₂ (ha t) t).2
    simpa only [x₀, x₁, map_add, map_smul, smul_add] using h
  · intro t
    have hx : HasDerivAt (fun s => a s + x₁ s) (Complex.I • (a₁ t + x₂ t)) t := by
      simpa only [smul_add] using (da t).fun_add (dx₁ t)
    have hGraph : Graph G₂.operator (a t + x₁ t) (a₂ t + a₁ t) := by
      exact graphMem.mpr (G₂.operator.graph.add_mem (graphMem.mp (ha₂ t)) (graphMem.mp (ha₁ t)))
    have h := (moving_action_derivative U₂ (fun w => (hU₂ w).continuousAt)
      hx (stoneAlong h₂ hGraph t).2).const_smul Complex.I
    rw [map_smul, ← smul_add, ← map_add, smul_smul, Complex.I_mul_I, neg_one_smul] at h
    have he : a₂ t + a₁ t + (a₁ t + x₂ t) = a₂ t + (2 : ℂ) • a₁ t + x₂ t := by
      rw [two_smul]
      abel
    rw [he] at h
    exact h

/-- The mixed-insertion norm estimate is inherited by the actual second
derivative of the product in the half-order comoving energy graph. -/
theorem rareReturn_transported_product_second_bound {H : Hilbert} {G₁ G₂ E : Spectrum H}
    {U₁ U₂ : ℝ → Unitary H H} (h₁ : Stone G₁ U₁) (h₂ : Stone G₂ U₂)
    (hU₂ : ∀ w, Continuous fun t => U₂ t w)
    (F : Unitary H H) {v y z : H.E} (hy : Graph G₁.operator v y) (hz : Graph G₁.operator y z)
    {a a₁ a₂ : ℝ → H.E} (ha : ∀ t, Graph G₂.operator (F (U₁ t v)) (a t))
    (ha₁ : ∀ t, Graph G₂.operator (F (U₁ t y)) (a₁ t))
    (ha₂ : ∀ t, Graph G₂.operator (a t) (a₂ t)) (hc₁ : Continuous a₁)
    {b M₀ M₁ M₂ : ℝ}
    (h₀ : ∀ t ∈ Set.uIcc 0 b, E.graphBound (1/2) (U₂ t (F (U₁ t z))) M₀)
    (hMix : ∀ t ∈ Set.uIcc 0 b, E.graphBound (1/2) (U₂ t (a₁ t)) M₁)
    (h₂₂ : ∀ t ∈ Set.uIcc 0 b, E.graphBound (1/2) (U₂ t (a₂ t)) M₂) :
    ∃ du ddu : ℝ → H.E,
      (∀ t, HasDerivAt (fun s => U₂ s (F (U₁ s v))) (du t) t) ∧
      (∀ t, HasDerivAt du (ddu t) t) ∧
      ∀ t ∈ Set.uIcc 0 b, E.graphBound (1/2) (ddu t) (M₀ + 2*M₁ + M₂) := by
  obtain ⟨hDeriv, hDeriv₂⟩ := rareReturn_transported_product_second h₁ h₂ hU₂ F hy hz ha ha₁ ha₂ hc₁
  refine ⟨_, _, hDeriv, hDeriv₂, fun t ht => ?_⟩
  obtain ⟨u, hu, huNorm⟩ := h₀ t ht
  obtain ⟨w, hw, hwNorm⟩ := hMix t ht
  obtain ⟨r, hr, hrNorm⟩ := h₂₂ t ht
  have hs : Graph (E.power (1/2))
      (U₂ t (a₂ t) + (2 : ℂ) • U₂ t (a₁ t) + U₂ t (F (U₁ t z)))
      (r + (2 : ℂ) • w + u) := by
    apply graphMem.mpr
    exact (E.power (1/2)).graph.add_mem ((E.power (1/2)).graph.add_mem
      (graphMem.mp hr) (graphMem.mp (generator_smul hw 2))) (graphMem.mp hu)
  refine ⟨-(r + (2 : ℂ) • w + u), ?_, ?_⟩
  · simpa only [map_add, map_smul, neg_one_smul] using generator_smul hs (-1)
  · rw [norm_neg]
    calc
      _ ≤ (‖r‖ + ‖(2 : ℂ) • w‖) + ‖u‖ :=
        (norm_add_le (r + (2 : ℂ) • w) u).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖r‖ + 2 * ‖w‖ + ‖u‖ := by rw [norm_smul, Complex.norm_ofNat]
      _ ≤ M₂ + 2 * M₁ + M₀ :=
        add_le_add (add_le_add hrNorm (mul_le_mul_of_nonneg_left hwNorm (by norm_num))) huNorm
      _ = _ := by ring

end QG.Scalar.Fields
