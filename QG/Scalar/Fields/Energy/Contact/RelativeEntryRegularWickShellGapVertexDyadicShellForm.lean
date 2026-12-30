import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicUniformCoeff

/-! A polynomial energy-window price of the actual finite-shell form. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

set_option maxHeartbeats 600000 in
/-- The upward count-cut form of the finite physical shell is summable in
its cosine and Fock indices. On an energy window, its coefficient,
mode and cube-count prices give a uniform polynomial in the stage length
and energy, with the physical normalization of the translated shell. -/
theorem wickVertexDyadic_shellForm_allSectors {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → ∀ u v : H.E,
      let Q := (S.fock c.hbar).energy.P (Iic D)
      let d (t : WickVertexShellIndex I) (j : Fin 3) := (t.1 j).val.1
      let i (t : WickVertexShellIndex I) (j : Fin 3) := (t.1 j).val.2
      let w (t : WickVertexShellIndex I) :=
        wickVertexCubeWidths (fun j => (2 : ℝ)^d t j * (1 / (N : ℝ)))
      let l (t : WickVertexShellIndex I) := wickVertexCubeCoefficientLabels (d t) (i t) t.2.1
      let G (t : WickVertexShellIndex I) :=
        wickVertexPlateauPhysicalSymbol c (t.2.2 0) (t.2.2 1) (t.2.2 2) R ρ ℓ s (d t) (i t)
          (wickVertexShellFrameMultiplier C (i t) t.2.1 t.2.2)
      let coeff (t : WickVertexShellIndex I) := relativeEntry_wickShell_normalizedCoeff (w t) (G t)
      let Z (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m : ℕ) :=
        wickVertexCubeTranslatedForm C (l t n) S c.hbar m cap F (Q u) (Q v)
      let row (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) :=
        (Real.sqrt s : ℂ) * coeff t n * (∑' m, Z t n m)
      (∀ t n, Summable (fun m => ‖Z t n m‖)) ∧
      (∀ t, Summable (fun n => ‖row t n‖)) ∧
      ‖∑ t, ∑' n, row t n‖ ≤ K * ℓ^121 * Real.sqrt ((cap : ℝ)+1) * D * ‖Q u‖ * ‖Q v‖ := by
  obtain ⟨A, hA, hCoeff⟩ := wickVertexDyadic_uniformCoeff C c R hρ hρ₀ hρ₁
  let T : ℝ := Fintype.card {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}
  let B : ℝ := (Fintype.card (Fin 3 → Option Bool) : ℝ) * Fintype.card (Fin 3 → Component)
  let W := ∑' n : Fin 9 → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hW : 0 ≤ W := tsum_nonneg (fun n => Finset.prod_nonneg fun j _ => by
    unfold relativeEntry_wickShellCosineWeight
    positivity)
  let K := (26*T)^3 * B * A * (Fintype.card (Spins 1) : ℝ) *
    (48 * (N : ℝ))^6 * (24 / c.hbar) * W
  have hK : 0 ≤ K := by
    have hh := c.quantum
    unfold K T B
    positivity
  refine ⟨K, hK, ?_⟩
  intro s ℓ hs hℓ I hI H S D hD cap F hF u v Q d i w l G coeff Z row
  have hħ : 0 < c.hbar := c.quantum
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  let e := c.hbar / (24*s*ℓ)
  have he : 0 < e := by unfold e; positivity
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  have hAnn (k : Space3) (hk : k ∈ ann) : e ≤ c.hbar * ‖k‖ := by
    change ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s) at hk
    unfold e
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hk.1 hħ.le
  let M (t : WickVertexShellIndex I) (j : Fin 3) :=
    (Real.sqrt 2 / Real.sqrt (s * ((2 : ℝ)^d t j * (1 / (N : ℝ)))))^3
  have hOne (t : WickVertexShellIndex I) :
      (∀ n, Summable (fun m => ‖Z t n m‖)) ∧ Summable (fun n => ‖row t n‖) ∧
      ‖∑' n, row t n‖ ≤ (s⁻¹ * (A*ℓ^111) * (Real.sqrt ((cap : ℝ)+1) *
        (Fintype.card (Spins 1) : ℝ) * M t 0 * M t 2 * (D/e)) * ‖Q u‖ * ‖Q v‖) * W := by
    have hCube (j : Fin 3) : wickVertexHalfOpenCube
        ((2 : ℝ)^d t j * (1 / (N : ℝ))) (i t j).val ⊆ ann := by
      obtain ⟨k, hk, hk'⟩ := hI (t.1 j).val (t.1 j).property
      exact wickVertexPlateauPhysical_enlargedBand C.positive hℓ₀ hs _ _ hk hk'
    exact wickVertexDyadic_cubeForm_allSectors C S hħ he hD hs ha hAnn (d t) (i t) t.2.1
      hCube cap F hF (G t) (by positivity) (hCoeff hs hℓ I hI t) u v
  refine ⟨fun t => (hOne t).1, fun t => (hOne t).2.1, ?_⟩
  let U := (48 * (N : ℝ) * ℓ)^3
  have hM (t : WickVertexShellIndex I) (j : Fin 3) : M t j ≤ U :=
    wickVertexDyadic_unitModePrice C.positive hs hℓ (t.1 j).val (hI _ (t.1 j).property)
  let P := s⁻¹ * (A*ℓ^111) * (Real.sqrt ((cap : ℝ)+1) *
    (Fintype.card (Spins 1) : ℝ) * U * U * (D/e)) * ‖Q u‖ * ‖Q v‖ * W
  have hP : 0 ≤ P := by unfold P U; positivity
  have hEach (t : WickVertexShellIndex I) : ‖∑' n, row t n‖ ≤ P := by
    refine (hOne t).2.2.trans ?_
    unfold P
    have hNonneg (j : Fin 3) : 0 ≤ M t j := by unfold M; positivity
    have hU : 0 ≤ U := by unfold U; positivity
    gcongr <;> apply hM
  have hI' : (I.card : ℝ) ≤ 26 * T * ℓ := by
    have hA := wickVertexDyadic_cover_card C.positive hs hℓ₀ I hI
    have hT : 0 ≤ T := by unfold T; positivity
    exact hA.trans (by
      change (24*ℓ+2)*T ≤ 26*T*ℓ
      nlinarith [mul_nonneg (sub_nonneg.mpr hℓ) hT])
  have hCard : (Fintype.card (WickVertexShellIndex I) : ℝ) = (I.card : ℝ)^3 * B := by
    unfold WickVertexShellIndex B
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ ∑ t : WickVertexShellIndex I, ‖∑' n, row t n‖ := norm_sum_le _ _
    _ ≤ (Fintype.card (WickVertexShellIndex I) : ℝ) * P := by
      have hSum : (∑ _ : WickVertexShellIndex I, P) = (Fintype.card (WickVertexShellIndex I) : ℝ) * P := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hSum]
      exact Finset.sum_le_sum fun t _ => hEach t
    _ ≤ ((26*T*ℓ)^3 * B) * P := by
      rw [hCard]
      have hB : 0 ≤ B := by unfold B; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hI' 3) hB) hP
    _ = _ := by
      unfold P U K e
      field_simp [hs.ne', hħ.ne', hℓ₀.ne']

end QG.Scalar.Fields
