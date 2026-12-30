import QG.Scalar.Scattering.Products.FieldColumns

/-! Dated field pairings and their stationary comparisons. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private datedEnergyColumn_linear datedEnergyColumn_bound from QG.Scalar.Scattering.Products.FieldColumns

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
    {z : Residues p f w} {r s : ℕ}

/-- The two-date pairing minus the pairing of the stationary columns with the same operator. -/
def fieldOverlap (M : Ends z) (i : EndKind r) (j : EndKind s) (D : Op x.H)
    (t : ℝ × ℝ) (u : Sector r) (v : Sector s) : ℂ :=
  ⟪datedEnergyColumn M j t.2 v, D (datedEnergyColumn M i t.1 u)⟫_ℂ -
    ⟪fieldReference p true v, D (fieldReference p false u)⟫_ℂ

theorem fieldOverlap_left (M : Ends z) (i : EndKind r) (j : EndKind s) (D : Op x.H)
    (t : ℝ × ℝ) (v : Sector s) {u u' : Sector r}
    (hu : Ordered (cartesian c u)) (hu' : Ordered (cartesian c u')) (a : ℂ) :
    fieldOverlap M i j D t (a • u + u') v =
      a * fieldOverlap M i j D t u v + fieldOverlap M i j D t u' v := by
  simp only [fieldOverlap, datedEnergyColumn_linear M i t.1 hu hu' a,
    fieldReference_linear p false hu hu' a, map_add, map_smul, inner_add_right, inner_smul_right,
    mul_sub]
  abel

theorem fieldOverlap_right (M : Ends z) (i : EndKind r) (j : EndKind s) (D : Op x.H)
    (t : ℝ × ℝ) (u : Sector r) {v v' : Sector s}
    (hv : Ordered (cartesian c v)) (hv' : Ordered (cartesian c v')) (a : ℂ) :
    fieldOverlap M i j D t u (a • v + v') =
      conj a * fieldOverlap M i j D t u v + fieldOverlap M i j D t u v' := by
  simp only [fieldOverlap, datedEnergyColumn_linear M j t.2 hv hv' a,
    fieldReference_linear p true hv hv' a, inner_add_left, inner_smul_left, mul_sub]
  abel

private theorem norm_field_pair_le (D : Op x.H) (u v : x.H.E) {A B : ℝ}
    (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) : ‖⟪v, D u⟫_ℂ‖ ≤ ‖D‖ * A * B := by
  have hD : ‖D u‖ ≤ ‖D‖ * A :=
    (D.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg D))
  calc
    _ ≤ ‖v‖ * ‖D u‖ := norm_inner_le_norm _ _
    _ = ‖D u‖ * ‖v‖ := mul_comm _ _
    _ ≤ _ := mul_le_mul hD hv (norm_nonneg _) ((norm_nonneg _).trans hD)

/-- The overlap is bounded by the product of Cartesian norms, uniformly in the two dates. -/
theorem OrderedColumns.overlap_bound {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    (hm : OrderedColumns S T M) (i : EndKind r) (j : EndKind s) (D : Op x.H) :
    ∃ C : ℝ, 0 < C ∧ ∀ t u v, Ordered (cartesian c u) → Ordered (cartesian c v) →
      ‖fieldOverlap M i j D t u v‖ ≤ C * normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨A, hA, hIn⟩ := datedEnergyColumn_bound hm i
  obtain ⟨B, hB, hOut⟩ := datedEnergyColumn_bound hm j
  let K := ‖D‖ * (A * B + 1)
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg D) (add_nonneg (mul_nonneg hA hB) zero_le_one)
  refine ⟨K + 1, by linarith, fun t u v hu hv => ?_⟩
  let U := normSector (cartesian c u)
  let V := normSector (cartesian c v)
  let inDated := datedEnergyColumn M i t.1 u
  let outDated := datedEnergyColumn M j t.2 v
  let inRef := fieldReference p false u
  let outRef := fieldReference p true v
  have hInRef : ‖inRef‖ ≤ U :=
    (fieldReference_norm p false u).le.trans (inject_norm_le_normSector p hu)
  have hOutRef : ‖outRef‖ ≤ V :=
    (fieldReference_norm p true v).le.trans (inject_norm_le_normSector p hv)
  change ‖⟪outDated, D inDated⟫_ℂ - ⟪outRef, D inRef⟫_ℂ‖ ≤ (K + 1) * U * V
  calc
    _ ≤ ‖⟪outDated, D inDated⟫_ℂ‖ + ‖⟪outRef, D inRef⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * (A * U) * (B * V) + ‖D‖ * U * V :=
      add_le_add (norm_field_pair_le D inDated outDated (hIn t.1 u hu) (hOut t.2 v hv))
        (norm_field_pair_le D inRef outRef hInRef hOutRef)
    _ = K * U * V := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
