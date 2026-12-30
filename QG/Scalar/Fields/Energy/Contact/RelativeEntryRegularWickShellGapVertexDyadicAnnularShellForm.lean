import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularForm
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator

/-! The literal translated shell with two active half-count weights. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-- The nine-index cosine series of the upward count-inserted form on a
physical cube triple converges absolutely after summing the full clipped
Fock inputs. Its price is in unit frequencies with the physical `s⁻¹`
scaling. The adjoint is obtained by conjugating the same form in reverse. -/
private theorem wickVertexDyadic_cubeForm_annular {N : ℕ} (C : WickVertexCubeFamily N)
    {H : Hilbert} (S : Sectors H) {ħ e D s : ℝ}
    (hħ : 0 < ħ) (he : 0 < e) (hD : 0 ≤ D) (hs : 0 < s)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ ħ * ‖k‖)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool)
    (hCube : ∀ j, wickVertexHalfOpenCube ((2 : ℝ)^r j * (1 / (N : ℝ))) (i j).val ⊆ ann)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (G : (Fin 9 → ℝ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (fun j => s * wickVertexCubeWidths (fun l => (2 : ℝ)^r l * (1 / (N : ℝ))) j) G n‖ ≤
      A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) (u v : H.E) :
    let Q := (S.fock ħ).energy.P (Iic D)
    let B (x : H.E) := Real.sqrt (wickVertexDyadic_annularMass S ha (Q x))
    let w (j : Fin 3) := (2 : ℝ)^r j * (1 / (N : ℝ))
    let M (j : Fin 3) := (Real.sqrt 2 / Real.sqrt (s*w j))^3
    let c := relativeEntry_wickShell_normalizedCoeff (wickVertexCubeWidths w) G
    let l := wickVertexCubeCoefficientLabels r i b
    let J (n : Fin 9 → ℕ) := countMiddleTranslate S ħ
      (relativeEntry_countMiddle (wickVertexCubeColumns C (l n) S) cap (wickVertexCubeSlot (l n) 1) F)
    let Z (n : Fin 9 → ℕ) (m : ℕ) :=
      (∫ t, ⟪countOuterRow S (m+1) (C.amplitude (l n 0)) (Q u) t,
        J n t (countOuterRow S m (C.amplitude (l n 2)) (Q v) t)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)
    let row (n : Fin 9 → ℕ) := (Real.sqrt s : ℂ) * c n * (∑' m, Z n m)
    (∀ n, Summable (fun m => ‖Z n m‖)) ∧ Summable (fun n => ‖row n‖) ∧
      ‖∑' n, row n‖ ≤ (s⁻¹ * A * (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
        M 0 * M 2) * (B u * B v)) *
        (∑' n : Fin 9 → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)) := by
  intro Q B w M c l J Z row
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (j : Fin 3) : 0 < w j := by unfold w; positivity
  let L (j : Fin 3) := (Real.sqrt 2 / Real.sqrt (w j))^3
  have hL (j : Fin 3) : L j = (Real.sqrt s)^3 * M j := by
    unfold M L
    rw [Real.sqrt_mul hs.le]
    field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr (hw j)).ne']
  have hL₀ (j : Fin 3) : 0 ≤ L j := by unfold L; positivity
  have hSup (n : Fin 9 → ℕ) (j : Fin 3) : ∀ a, ∀ᵐ k ∂volume, ‖C.mode (l n j) k a‖ ≤ L j :=
    fun a => ae_of_all _ fun k => wickVertexDyadic_modeSup C (l n j) k a
  have hSupp (n : Fin 9 → ℕ) (j : Fin 3) (k : Space3) (hk : k ∉ ann) (a : Component) :
      C.mode (l n j) k a = 0 := by
    rw [wickVertexCubeMode_zero_off C (l n j) (fun h => hk (hCube j h)), Pi.zero_apply]
  have hForm (n : Fin 9 → ℕ) : Summable (fun m => ‖Z n m‖) ∧
      ‖∑' m, Z n m‖ ≤ (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
        L 0 * L 2) * (B u * B v) := by
    simpa only [abs_of_nonneg (hL₀ 0), abs_of_nonneg (hL₀ 2)] using
      wickVertexDyadic_annularContact_allSectors S hħ.ne' ha (wickVertexCubeColumns C (l n) S)
        cap (wickVertexCubeSlot (l n) 1) F hF (C.amplitude (l n 0)) (C.amplitude (l n 2))
        (hSup n 0) (hSup n 2) (hSupp n 0) (hSupp n 2) (Q u) (Q v)
        (wickVertexDyadic_annularMass_summable_of_clip S hħ.le he hD ha hAnn u).1
        (wickVertexDyadic_annularMass_summable_of_clip S hħ.le he hD ha hAnn v).1
  let W (n : Fin 9 → ℕ) := ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hC (n : Fin 9 → ℕ) : ‖c n‖ ≤ (A / (Real.sqrt s)^9) * W n := by
    have h := hCoeff n
    rw [wickVertexShellCoeff_scale hs (wickVertexCubeWidths w) (fun _ => hw _) G n,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h
  let K := s⁻¹ * A * (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
    M 0 * M 2) * (B u * B v)
  have hRow (n : Fin 9 → ℕ) : ‖row n‖ ≤ K * W n := by
    dsimp only [row]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt s * ((A / (Real.sqrt s)^9) * W n)) *
          ((Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
            L 0 * L 2) * (B u * B v)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hC n) (Real.sqrt_nonneg _)) (hForm n).2
          (norm_nonneg _) (by
            unfold W
            exact mul_nonneg (div_nonneg hA (by positivity))
              (Finset.prod_nonneg fun j _ => by unfold relativeEntry_wickShellCosineWeight; positivity)
              |> mul_nonneg (Real.sqrt_nonneg _))
      _ = _ := by
        rw [hL 0, hL 2]
        unfold K
        rw [show s⁻¹ = ((Real.sqrt s)^2)⁻¹ by rw [Real.sq_sqrt hs.le]]
        field_simp [(Real.sqrt_pos.mpr hs).ne']
  have hW := relativeEntry_wickShellCosineProduct_summable 9
  have hSummable : Summable (fun n => ‖row n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRow (hW.mul_left K)
  refine ⟨fun n => (hForm n).1, hSummable, (norm_tsum_le_tsum_norm hSummable).trans ?_⟩
  rw [← tsum_mul_left]
  exact hSummable.tsum_le_tsum hRow (hW.mul_left K)


set_option maxHeartbeats 650000 in
/-- The literal Fock window form retains the two active-annulus half-count
weights. The scale in front of the middle square-root cap is the actual
physical inverse radius. -/
theorem wickVertexDyadic_windowForm_annularBound {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → ∀ u v : H.E,
      let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
      let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
      let Q := (S.fock c.hbar).energy.P (Iic D)
      let B (x : H.E) := Real.sqrt (wickVertexDyadic_annularMass S ha (Q x))
      ‖wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v‖ ≤
        K * ℓ^120 * s⁻¹ * Real.sqrt ((cap : ℝ)+1) * (B u * B v) := by
  obtain ⟨A, hA, hCoeff⟩ := wickVertexDyadic_uniformCoeff C c R hρ hρ₀ hρ₁
  let T : ℝ := Fintype.card {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}
  let Zdim : ℝ := (Fintype.card (Fin 3 → Option Bool) : ℝ) * Fintype.card (Fin 3 → Component)
  let W := ∑' n : Fin 9 → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hW : 0 ≤ W := tsum_nonneg (fun n => Finset.prod_nonneg fun j _ => by
    unfold relativeEntry_wickShellCosineWeight
    positivity)
  let K := (26*T)^3 * Zdim * A * (Fintype.card (Spins 1) : ℝ) *
    (48 * (N : ℝ))^6 * W
  have hK : 0 ≤ K := by
    have hh := c.quantum
    unfold K T Zdim
    positivity
  refine ⟨K, hK, ?_⟩
  intro s ℓ hs hℓ I hI H S D hD cap F hF u v ann ha Q B
  let d (t : WickVertexShellIndex I) (j : Fin 3) := (t.1 j).val.1
  let i (t : WickVertexShellIndex I) (j : Fin 3) := (t.1 j).val.2
  let w (t : WickVertexShellIndex I) := wickVertexCubeWidths (fun j => (2 : ℝ)^d t j * (1 / (N : ℝ)))
  let l (t : WickVertexShellIndex I) := wickVertexCubeCoefficientLabels (d t) (i t) t.2.1
  let G (t : WickVertexShellIndex I) := wickVertexPlateauPhysicalSymbol c
    (t.2.2 0) (t.2.2 1) (t.2.2 2) R ρ ℓ s (d t) (i t)
      (wickVertexShellFrameMultiplier C (i t) t.2.1 t.2.2)
  let coeff (t : WickVertexShellIndex I) := relativeEntry_wickShell_normalizedCoeff (w t) (G t)
  let Z (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m : ℕ) :=
    wickVertexCubeTranslatedForm C (l t n) S c.hbar m cap F (Q u) (Q v)
  let row (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) :=
    (Real.sqrt s : ℂ) * coeff t n * (∑' m, Z t n m)
  simp only [wickVertexDyadic_windowForm, wickVertexDyadic_shellContact, tsum_mul_left]
  change ‖∑ t, ∑' n, row t n‖ ≤ _
  have hħ : 0 < c.hbar := c.quantum
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  let e := c.hbar / (24*s*ℓ)
  have he : 0 < e := by unfold e; positivity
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
        (Fintype.card (Spins 1) : ℝ) * M t 0 * M t 2) * (B u * B v)) * W := by
    have hCube (j : Fin 3) : wickVertexHalfOpenCube
        ((2 : ℝ)^d t j * (1 / (N : ℝ))) (i t j).val ⊆ ann := by
      obtain ⟨k, hk, hk'⟩ := hI (t.1 j).val (t.1 j).property
      exact wickVertexPlateauPhysical_enlargedBand C.positive hℓ₀ hs _ _ hk hk'
    exact wickVertexDyadic_cubeForm_annular C S hħ he hD hs ha hAnn (d t) (i t) t.2.1
      hCube cap F hF (G t) (by positivity) (hCoeff hs hℓ I hI t) u v
  let U := (48 * (N : ℝ) * ℓ)^3
  have hM (t : WickVertexShellIndex I) (j : Fin 3) : M t j ≤ U :=
    wickVertexDyadic_unitModePrice C.positive hs hℓ (t.1 j).val (hI _ (t.1 j).property)
  let P := s⁻¹ * (A*ℓ^111) * (Real.sqrt ((cap : ℝ)+1) *
    (Fintype.card (Spins 1) : ℝ) * U * U) * (B u * B v) * W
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
  have hCard : (Fintype.card (WickVertexShellIndex I) : ℝ) = (I.card : ℝ)^3 * Zdim := by
    unfold WickVertexShellIndex Zdim
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ ∑ t : WickVertexShellIndex I, ‖∑' n, row t n‖ := norm_sum_le _ _
    _ ≤ (Fintype.card (WickVertexShellIndex I) : ℝ) * P := by
      have hSum : (∑ _ : WickVertexShellIndex I, P) = (Fintype.card (WickVertexShellIndex I) : ℝ) * P := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hSum]
      exact Finset.sum_le_sum fun t _ => hEach t
    _ ≤ ((26*T*ℓ)^3 * Zdim) * P := by
      rw [hCard]
      have hZdim : 0 ≤ Zdim := by unfold Zdim; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hI' 3) hZdim) hP
    _ = _ := by
      unfold P U K
      ring

end QG.Scalar.Fields
