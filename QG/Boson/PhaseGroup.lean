import QG.Boson.PhaseGroup.Limit
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniqueness for commuting unitary groups from weak derivatives on a total family. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Boson
open ScalarModel Recognition

private theorem weak_zero_on_total {H : Hilbert} {I : Type} {x : I → H.E}
    (hx : Total x) {A : ℝ → H.E} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t, ‖A t‖ ≤ C)
    (hA : ∀ i, Tendsto (fun t => ⟪x i, A t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0))
    (v : H.E) : Tendsto (fun t => ⟪v, A t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let S : Submodule ℂ H.E :=
    { carrier := {v | Tendsto (fun t => ⟪v, A t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change Tendsto (fun t => ⟪a + b, A t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0)
        simpa only [inner_add_left, add_zero] using ha.add hb
      smul_mem' := by
        intro c a ha
        change Tendsto (fun t => ⟪c • a, A t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0)
        simpa only [inner_smul_left, mul_zero] using ha.const_mul (conj c) }
  have hsub : Set.range x ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact hA i
  have hdense : Dense (S : Set H.E) := ((totalSpan x).mp hx).mono (Submodule.span_le.mpr hsub)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2 / (C + 1)
  have hc1 : 0 < C + 1 := by linarith
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp (hdense v) δ (by positivity)
  change Tendsto (fun t => ⟪w, A t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0) at hw
  have hh := Metric.tendsto_nhds.mp hw (ε / 2) (by positivity)
  filter_upwards [hh] with t ht
  rw [dist_zero_right] at ht ⊢
  have hsmall : ‖v - w‖ * ‖A t‖ < ε / 2 := by
    calc
      _ ≤ ‖v - w‖ * (C + 1) :=
        mul_le_mul_of_nonneg_left ((hbound t).trans (by linarith)) (norm_nonneg _)
      _ < δ * (C + 1) := mul_lt_mul_of_pos_right (by simpa only [dist_eq_norm] using hd) hc1
      _ = _ := div_mul_cancel₀ _ hc1.ne'
  calc
    _ = ‖⟪v - w, A t⟫_ℂ + ⟪w, A t⟫_ℂ‖ := by rw [inner_sub_left, sub_add_cancel]
    _ ≤ ‖⟪v - w, A t⟫_ℂ‖ + ‖⟪w, A t⟫_ℂ‖ := norm_add_le _ _
    _ < ε := by linarith [norm_inner_le_norm (𝕜 := ℂ) (v - w) (A t)]

private theorem unitary_group_zero {H : Hilbert} (U : ℝ → Unitary H H)
    (hU : ∀ s t v, U s (U t v) = U (s + t) v) (v : H.E) : U 0 v = v := by
  apply (U 0).injective
  rw [hU, zero_add]

private theorem unitary_inner_right {H : Hilbert} (T : Unitary H H) (v w : H.E) :
    ⟪v, T w⟫_ℂ = ⟪T.symm v, w⟫_ℂ := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using T.inner_map_map (T.symm v) w

private theorem norm_complex_quotient_le {H : Hilbert} {a : H.E} {C t : ℝ}
    (hC : 0 ≤ C) (ha : ‖a‖ ≤ C * |t|) : ‖((t : ℂ)⁻¹) • a‖ ≤ C := by
  by_cases ht : t = 0
  · simpa [ht] using hC
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |t|⁻¹ * (C * |t|) := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (abs_nonneg _))
    _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

/-- Equality of scalar derivatives on a total family identifies the two commuting groups. -/
theorem phase_unique {H : Hilbert} {I : Type} {x : I → H.E} (hx : Total x)
    (U V : ℝ → Unitary H H)
    (hu : ∀ s t v, U s (U t v) = U (s + t) v)
    (hv : ∀ s t v, V s (V t v) = V (s + t) v)
    (hcomm : ∀ s t v, U s (V t v) = V t (U s v))
    (hlu : ∀ i, ∃ C : ℝ, ∀ t, ‖U t (x i) - x i‖ ≤ C * |t|)
    (hlv : ∀ i, ∃ C : ℝ, ∀ t, ‖V t (x i) - x i‖ ≤ C * |t|)
    (hd : ∀ i j, HasDerivAt (fun t => ⟪x j, U t (x i) - V t (x i)⟫_ℂ) 0 0) :
    U = V := by
  let G (t : ℝ) : Unitary H H := (U t).trans (V (-t))
  have hG (s t : ℝ) (v : H.E) : G s (G t v) = G (s + t) v := by
    change V (-s) (U s (V (-t) (U t v))) = V (-(s + t)) (U (s + t) v)
    rw [hcomm, hv, hu, neg_add]
  have hinv (t : ℝ) (v : H.E) : V (-t) (V t v) = v := by
    rw [hv, neg_add_cancel, unitary_group_zero V hv]
  have hsymm (t : ℝ) (v : H.E) : (V (-t)).symm v = V t v := by
    apply (V (-t)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hinv]
  let Q (i : I) (t : ℝ) := (t : ℂ)⁻¹ • (G t (x i) - x i)
  have hweak (i : I) (v : H.E) :
      Tendsto (fun t => ⟪v, Q i t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨C₁, h₁⟩ := hlu i
    obtain ⟨C₂, h₂⟩ := hlv i
    have hC : 0 ≤ C₁ + C₂ := by
      have h₁' := h₁ 1
      have h₂' := h₂ 1
      simp only [abs_one, mul_one] at h₁' h₂'
      linarith [norm_nonneg (U 1 (x i) - x i), norm_nonneg (V 1 (x i) - x i)]
    let D (t : ℝ) := (t : ℂ)⁻¹ • (U t (x i) - V t (x i))
    have hD (t : ℝ) : ‖D t‖ ≤ C₁ + C₂ := by
      apply norm_complex_quotient_le hC
      rw [show U t (x i) - V t (x i) = (U t (x i) - x i) - (V t (x i) - x i) by abel]
      calc
        _ ≤ ‖U t (x i) - x i‖ + ‖V t (x i) - x i‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [h₁ t, h₂ t]
    have hQ (t : ℝ) : Q i t = V (-t) (D t) := by
      change (t : ℂ)⁻¹ • (V (-t) (U t (x i)) - x i) =
        V (-t) ((t : ℂ)⁻¹ • (U t (x i) - V t (x i)))
      rw [map_smul, map_sub, hinv]
    apply weak_zero_on_total hx hC (fun t => by rw [hQ, LinearIsometryEquiv.norm_map]; exact hD t) _ v
    intro j
    have h₀ : ⟪x j, U 0 (x i) - V 0 (x i)⟫_ℂ = 0 := by
      rw [unitary_group_zero U hu, unitary_group_zero V hv, sub_self, inner_zero_right]
    have hleft : Tendsto (fun t => ⟪x j, D t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_add, h₀, sub_zero, D, inner_smul_right, Complex.real_smul,
        Complex.ofReal_inv] using (hd i j).tendsto_slope_zero
    obtain ⟨C₃, h₃⟩ := hlv j
    have herr : Tendsto (fun t => ⟪V t (x j) - x j, D t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun t => (C₃ * (C₁ + C₂)) * |t|)
      · intro t
        calc
          _ ≤ ‖V t (x j) - x j‖ * ‖D t‖ := norm_inner_le_norm _ _
          _ ≤ (C₃ * |t|) * (C₁ + C₂) :=
            mul_le_mul (h₃ t) (hD t) (norm_nonneg _) ((norm_nonneg _).trans (h₃ t))
          _ = _ := by ring
      · have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa only [mul_zero] using ht.const_mul (C₃ * (C₁ + C₂))
    have hsum : Tendsto (fun t => ⟪x j, D t⟫_ℂ + ⟪V t (x j) - x j, D t⟫_ℂ)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by simpa only [add_zero] using hleft.add herr
    apply hsum.congr'
    refine Eventually.of_forall fun t => ?_
    change ⟪x j, D t⟫_ℂ + ⟪V t (x j) - x j, D t⟫_ℂ = ⟪x j, Q i t⟫_ℂ
    rw [← inner_add_left, show x j + (V t (x j) - x j) = V t (x j) by abel,
      hQ, unitary_inner_right, hsymm]
  have hderiv (i : I) (v : H.E) (s : ℝ) :
      HasDerivAt (fun t => ⟪v, G t (x i)⟫_ℂ) 0 s := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply (hweak i ((G s).symm v)).congr'
    refine Eventually.of_forall fun t => ?_
    have he : G (s + t) (x i) - G s (x i) = G s (G t (x i) - x i) := by rw [map_sub, hG]
    change ⟪(G s).symm v, Q i t⟫_ℂ =
      (t⁻¹ : ℝ) • (⟪v, G (s + t) (x i)⟫_ℂ - ⟪v, G s (x i)⟫_ℂ)
    rw [← inner_sub_right, he, unitary_inner_right]
    simp only [Q, inner_smul_right, Complex.real_smul, Complex.ofReal_inv]
  have hfix (t : ℝ) (i : I) : G t (x i) = x i := by
    apply eqByTotal hx
    intro j
    have he := is_const_of_deriv_eq_zero (fun s => (hderiv i (x j) s).differentiableAt)
      (fun s => (hderiv i (x j) s).deriv) t 0
    simpa only [unitary_group_zero G hG] using he
  funext t
  apply unitaryOnTotal hx
  intro i
  apply (V (-t)).injective
  exact (hfix t i).trans (hinv t (x i)).symm

end QG.Boson
