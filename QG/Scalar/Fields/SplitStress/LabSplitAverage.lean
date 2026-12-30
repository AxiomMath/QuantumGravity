import QG.Scalar.Fields.SplitStress.LabSplitIntegral

/-! Linear and symmetric split-row averages on the common fifth graph. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Canonical.AppliedStress

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {R : Smoothing} {ρ : ℝ}
  (hρ : 0 < ρ) (A : Mat3 → ℝ → Space3 → fifth x →ₗ[ℂ] x.H.E)
  (hA : ∀ v, ContinuousOn (fun p : Mat3 × ℝ × Space3 => A p.1 p.2.1 p.2.2 v)
    {p | p.1.PosDef})

include hρ hA in
private theorem labSplitAverage_integrable {h : Mat3} (hh : h.PosDef) (r : Space3) (v : fifth x) :
    Integrable (fun p : ℝ × Space3 =>
      (timeBump R ρ p.1 * centerBump R ρ r p.2) • A h p.1 p.2 v) :=
  labSplitIntegrable (R := R) (F := fun q s a => A q s a v) hρ (hA v) hh r

/-- Integrating the action on each vector gives a linear map on the fifth graph. -/
def labSplitAverage (hρ : 0 < ρ) (A : Mat3 → ℝ → Space3 → fifth x →ₗ[ℂ] x.H.E)
    (hA : ∀ v, ContinuousOn (fun p : Mat3 × ℝ × Space3 => A p.1 p.2.1 p.2.2 v)
      {p | p.1.PosDef}) {h : Mat3} (hh : h.PosDef) (r : Space3) : fifth x →ₗ[ℂ] x.H.E where
  toFun v := labSplitIntegral R ρ (fun q s a => A q s a v) h r
  map_add' u v := by
    unfold labSplitIntegral
    simp only [map_add, smul_add]
    exact integral_add (labSplitAverage_integrable (R := R) hρ A hA hh r u)
      (labSplitAverage_integrable (R := R) hρ A hA hh r v)
  map_smul' z v := by
    unfold labSplitIntegral
    rw [RingHom.id_apply, ← integral_smul]
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [map_smul, smul_comm]

@[simp]
theorem labSplitAverage_apply {h : Mat3} (hh : h.PosDef) (r : Space3) (v : fifth x) :
    labSplitAverage (R := R) hρ A hA hh r v =
      labSplitIntegral R ρ (fun q s a => A q s a v) h r := rfl

/-- Pointwise symmetry on the common graph passes through the integral. -/
theorem labSplitAverage_symmetric {h : Mat3} (hh : h.PosDef)
    (hSym : ∀ s a (v u : fifth x), ⟪v.val, A h s a u⟫_ℂ = ⟪A h s a v, u.val⟫_ℂ)
    (r : Space3) (v u : fifth x) :
    ⟪v.val, labSplitAverage (R := R) hρ A hA hh r u⟫_ℂ =
      ⟪labSplitAverage (R := R) hρ A hA hh r v, u.val⟫_ℂ := by
  simp only [labSplitAverage_apply, labSplitIntegral]
  rw [← integral_inner (labSplitAverage_integrable (R := R) hρ A hA hh r u)]
  rw [← inner_conj_symm (∫ p : ℝ × Space3,
    (timeBump R ρ p.1 * centerBump R ρ r p.2) • A h p.1 p.2 v) u.val,
    ← integral_inner (labSplitAverage_integrable (R := R) hρ A hA hh r v), ← integral_conj]
  apply integral_congr_ae (ae_of_all _ fun p => ?_)
  rw [inner_conj_symm, inner_smul_left_eq_smul, inner_smul_right_eq_smul, hSym]

/-- Each averaged graph vector is smooth in the spatial centre. -/
theorem labSplitAverage_smooth {h : Mat3} (hh : h.PosDef) (v : fifth x) :
    ContDiff ℝ ∞ (fun r => labSplitAverage (R := R) hρ A hA hh r v) :=
  labSplitIntegral_smooth (R := R) (F := fun q s a => A q s a v) hρ (hA v) hh

include hρ hA in
/-- The averaged vector formula is continuous on the positive frames. -/
theorem labSplitAverage_continuousOn (r : Space3) (v : fifth x) :
    ContinuousOn (fun h : Mat3 => labSplitIntegral R ρ (fun q s a => A q s a v) h r)
      {h | h.PosDef} :=
  labSplitIntegral_continuousOn hρ (hA v) r

include hρ hA in
/-- The weighted real diagonal is integrable on the product volume. -/
theorem labSplitAverage_diagonal_integrable {h : Mat3} (hh : h.PosDef)
    (r : Space3) (v : fifth x) :
    Integrable (fun p : ℝ × Space3 =>
      timeBump R ρ p.1 * centerBump R ρ r p.2 * (⟪v.val, A h p.1 p.2 v⟫_ℂ).re) := by
  let L : x.H.E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v.val).restrictScalars ℝ)
  change Integrable (fun p : ℝ × Space3 =>
    (timeBump R ρ p.1 * centerBump R ρ r p.2) * L (A h p.1 p.2 v))
  simp_rw [← smul_eq_mul, ← L.map_smul]
  exact L.integrable_comp (labSplitAverage_integrable (R := R) hρ A hA hh r v)

/-- The ordered temporal and spatial integrals give the real diagonal of the averaged map. -/
theorem labSplitAverage_diagonal {h : Mat3} (hh : h.PosDef) (r : Space3) (v : fifth x) :
    (∫ s, timeBump R ρ s * ∫ a, centerBump R ρ r a * (⟪v.val, A h s a v⟫_ℂ).re) =
      (⟪v.val, labSplitAverage (R := R) hρ A hA hh r v⟫_ℂ).re := by
  let L : x.H.E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v.val).restrictScalars ℝ)
  have hPair :
      (∫ p : ℝ × Space3,
        timeBump R ρ p.1 * centerBump R ρ r p.2 * (⟪v.val, A h p.1 p.2 v⟫_ℂ).re) =
          (⟪v.val, labSplitAverage (R := R) hρ A hA hh r v⟫_ℂ).re := by
    change (∫ p : ℝ × Space3,
      (timeBump R ρ p.1 * centerBump R ρ r p.2) * L (A h p.1 p.2 v)) =
        L (labSplitIntegral R ρ (fun q s a => A q s a v) h r)
    unfold labSplitIntegral
    simp_rw [← smul_eq_mul, ← L.map_smul]
    exact L.integral_comp_comm (labSplitAverage_integrable (R := R) hρ A hA hh r v)
  have hInt := labSplitAverage_diagonal_integrable (R := R) hρ A hA hh r v
  rw [Measure.volume_eq_prod] at hInt
  rw [← hPair, Measure.volume_eq_prod, integral_prod _ hInt]
  apply integral_congr_ae (ae_of_all _ fun s => ?_)
  rw [← integral_const_mul]
  simp only [mul_assoc]

end QG.Scalar.Fields
