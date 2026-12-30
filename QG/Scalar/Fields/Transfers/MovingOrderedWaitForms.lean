import QG.Scalar.Fields.Transfers.MovingOrderedWaitSpectrum

/-! Form bounds and positivity for the complete ordered trial. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral QG.Scalar.Scattering

variable {H : Hilbert}

/-- The applied budget at each dyadic shell also gives the complete
two-sided form budget. This uses measured incidence at the closed
edges and keeps the original energy law of the input. -/
theorem movingOrderedWait_form_relative {E : Spectrum H} (hE : E.nonnegative)
    {T : ℕ → Op H} {a ζ : ℝ} (D : TrialShellBounds E T a ζ) (v : E.operator.domain) :
    ‖⟪(v : H.E), D.interaction v⟫_ℂ‖ ≤ ζ * (⟪(v : H.E), E.operator v⟫_ℂ).re := by
  classical
  let e (x : ℝ) := x
  let μ := E.law v
  let : IsFiniteMeasure μ := E.finite v
  let I (j : ℕ) := trialShell a j
  let P (j : ℕ) := E.P (I j)
  have hGraph : Graph E.operator (v : H.E) (E.operator v) := ⟨v.property,rfl⟩
  have hInt : Integrable e μ := firstMoment hGraph
  have hPos : ∀ᵐ x ∂μ, 0 ≤ x := positiveAE hE v
  have hI (j : ℕ) : MeasurableSet (I j) := measurableSet_Icc
  have hBound (j : ℕ) : ‖⟪(v : H.E), T j v⟫_ℂ‖ ≤ (ζ/3) * ∫ x in I j, x ∂μ := by
    have hIn : T j (P j v) = T j v := DFunLike.congr_fun (D.support j).2 (v : H.E)
    have hOut : P j (T j v) = T j v := DFunLike.congr_fun (D.support j).1 (v : H.E)
    have hPair : ⟪(v : H.E), T j v⟫_ℂ = ⟪P j v,T j (P j v)⟫_ℂ := by
      rw [hIn,← ContinuousLinearMap.adjoint_inner_right,(E.symm _ (hI j)).adjoint_eq,hOut]
    have hf : (a*(2 : ℝ)^j/2)*‖P j v‖^2 ≤ ∫ x in I j, x ∂μ := by
      rw [← E.mass _ _ (hI j)]
      have hConst : (a*(2 : ℝ)^j/2)*(μ.real (I j)) =
          ∫ _ in I j, a*(2 : ℝ)^j/2 ∂μ := by
        have hμ : (μ.restrict (I j)).real univ = μ.real (I j) := by
          simp only [measureReal_def,Measure.restrict_apply_univ]
        rw [integral_const, hμ, smul_eq_mul, mul_comm]
      rw [hConst]
      apply integral_mono_ae (integrable_const _) hInt.integrableOn
      filter_upwards [ae_restrict_mem (μ := μ) (hI j)] with x hx
      exact hx.1
    rw [hPair]
    calc
      _ ≤ ‖P j v‖ * ‖T j (P j v)‖ := norm_inner_le_norm _ _
      _ ≤ ‖P j v‖ * ((ζ*a*(2 : ℝ)^j/6)*‖P j v‖) :=
        mul_le_mul_of_nonneg_left ((T j).le_of_opNorm_le (D.price j) _) (norm_nonneg _)
      _ = (ζ/3)*((a*(2 : ℝ)^j/2)*‖P j v‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity [D.price_nonneg])
  have hShellIntegral (s : Finset ℕ) : ∑ j ∈ s, (∫ x in I j, x ∂μ) ≤ 3*(∫ x, x ∂μ) := by
    simp_rw [← integral_indicator (hI _)]
    rw [← integral_finsetSum s (fun j _ => hInt.indicator (hI j)), ← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum _ fun j _ => hInt.indicator (hI j)) (hInt.const_mul 3)
    filter_upwards [hPos] with x hx
    have he : (∑ j ∈ s, (I j).indicator e x) =
        ((s.filter fun j => x ∈ I j).card : ℝ)*x := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : x ∈ I j <;> simp [h,e]
    rw [he]
    exact mul_le_mul_of_nonneg_right (trialShell_card_le_three D.scale_pos s x) hx
  have hSum := (D.summable v).hasSum.mapL (innerSL ℂ (v : H.E))
  have hFinite (s : Finset ℕ) :
      ‖∑ j ∈ s, (innerSL ℂ (v : H.E)) (T j v)‖ ≤ ζ*(∫ x, x ∂μ) := by
    calc
      _ ≤ ∑ j ∈ s, ‖⟪(v : H.E), T j v⟫_ℂ‖ := norm_sum_le_of_le _ fun _ _ => le_rfl
      _ ≤ ∑ j ∈ s, (ζ/3) * (∫ x in I j, x ∂μ) := Finset.sum_le_sum fun j _ => hBound j
      _ = (ζ/3) * ∑ j ∈ s, (∫ x in I j, x ∂μ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (ζ/3) * (3*(∫ x, x ∂μ)) := mul_le_mul_of_nonneg_left (hShellIntegral s)
        (div_nonneg D.price_nonneg (by norm_num))
      _ = _ := by ring
  rw [operatorPair hGraph]
  exact le_of_tendsto hSum.norm (Eventually.of_forall hFinite)

/-- The realized spectrum of the shell sum is nonnegative. Its form
lies between the original free form multiplied by one minus and one
plus the same relative budget. -/
theorem movingOrderedWait_spectrum_nonnegative {E X : Spectrum H} (hE : E.nonnegative)
    {T : ℕ → Op H} {a ζ : ℝ} (D : TrialShellBounds E T a ζ) (hζ : ζ ≤ 1)
    (hX : X.operator = D.operator) :
    X.nonnegative ∧ ∀ v : E.operator.domain,
      |(⟪(v : H.E), D.operator v⟫_ℂ).re - (⟪(v : H.E), E.operator v⟫_ℂ).re| ≤
        ζ*(⟪(v : H.E), E.operator v⟫_ℂ).re := by
  have hForm (v : E.operator.domain) :
      |(⟪(v : H.E), D.operator v⟫_ℂ).re - (⟪(v : H.E), E.operator v⟫_ℂ).re| ≤
          ζ*(⟪(v : H.E), E.operator v⟫_ℂ).re := by
    change |(⟪(v : H.E), E.operator v + D.interaction v⟫_ℂ).re -
      (⟪(v : H.E), E.operator v⟫_ℂ).re| ≤ _
    rw [inner_add_right,Complex.add_re,add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans (movingOrderedWait_form_relative hE D v)
  refine ⟨(nonnegative_iff X).mpr ?_,hForm⟩
  intro v w h
  rw [hX] at h
  let u : E.operator.domain := ⟨v,h.choose⟩
  have hE₀ : 0 ≤ (⟪(u : H.E), E.operator u⟫_ℂ).re :=
    (nonnegative_iff E).mp hE _ _ ⟨u.property,rfl⟩
  have hh : D.operator u = w := h.choose_spec
  have hLower := (abs_le.mp (hForm u)).1
  rw [hh] at hLower
  have hs := mul_le_mul_of_nonneg_right hζ hE₀
  linarith only [hLower,hs]

end QG.Scalar.Fields
