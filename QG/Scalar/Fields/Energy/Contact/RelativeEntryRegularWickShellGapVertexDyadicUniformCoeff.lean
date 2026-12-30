import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCubeForm
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCoverPrice

/-! Uniform coefficients and mode prices on the physical dyadic shell. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open ScalarModel

/-- One coefficient constant works for all participating cube triples,
Cartesian components and frames, with the shell dilation already
converted to unit frequencies. -/
theorem wickVertexDyadic_uniformCoeff {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
      ∀ (I : Finset (WickVertexShellCell N)),
        (∀ v ∈ I, ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ) →
        ∀ (t : WickVertexShellIndex I) (n : Fin 9 → ℕ),
          let d (j : Fin 3) := (t.1 j).val.1
          let i (j : Fin 3) := (t.1 j).val.2
          let w := wickVertexCubeWidths (fun j => (2 : ℝ)^d j * (1 / (N : ℝ)))
          let G := wickVertexPlateauPhysicalSymbol c (t.2.2 0) (t.2.2 1) (t.2.2 2)
            R ρ ℓ s d i (wickVertexShellFrameMultiplier C i t.2.1 t.2.2)
          ‖relativeEntry_wickShell_normalizedCoeff (fun j => s*w j) G n‖ ≤
            (A * ℓ^111) * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast C.positive
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  have hCoeff (a : Fin 3 → Component) := wickVertexPlateauPhysicalCoeff_bound C.positive
    c (a 0) (a 1) (a 2) R hρ hρ₀ hρ₁ (W := 1) (by norm_num)
  choose B hB hMajor using hCoeff
  obtain ⟨J, hJ, hJets⟩ := wickVertexShellFrameMultiplier_jets C
  refine ⟨(∑ a, B a) * J, mul_nonneg
    (Finset.sum_nonneg fun a _ => hB a) (zero_le_one.trans hJ), ?_⟩
  intro s ℓ hs hℓ I hI t n d i w G
  let a := t.2.2
  let P := wickVertexShellFrameMultiplier C i t.2.1 a
  have hP := wickVertexShellFrameMultiplier_smooth C i t.2.1 a
  have hWidth (j : Fin 3) : s * ((2 : ℝ)^d j * (1 / (N : ℝ))) ≤ 1 := by
    have hW := (wickVertexDyadic_cell_widths C.positive hs (zero_lt_one.trans_le hℓ)
      (t.1 j).val (hI _ (t.1 j).property)).2
    have hInv : (1 : ℝ) / N ≤ 1 := (div_le_one hN₀).2 hN
    calc
      _ = (s * (2 : ℝ)^d j) * (1 / (N : ℝ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hW hInv (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hw₀ (j : Fin 9) : 0 < w j := by unfold w wickVertexCubeWidths; positivity
  have hProduct : Real.sqrt s ^ 9 * (∏ j, Real.sqrt (w j)) =
      ∏ j : Fin 9, Real.sqrt (s*w j) := by
    simp_rw [Real.sqrt_mul hs.le, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hProductBound : (∏ j : Fin 9, Real.sqrt (s*w j)) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _)
    intro j _
    exact Real.sqrt_le_one.mpr (hWidth (wickVertexCubeAxis.symm j).1)
  have hp := @hMajor a ℓ s hℓ hs d i hWidth P J 0 (zero_le_one.trans hJ) hP
    (by simpa [P] using hJets i t.2.1 a) n
  rw [wickVertexShellCoeff_scale hs w hw₀ G n, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hPow : 0 ≤ ℓ^111 := by positivity
  have hWeight : 0 ≤ ∏ j : Fin 9, relativeEntry_wickShellCosineWeight (n j) :=
    Finset.prod_nonneg fun j _ => by unfold relativeEntry_wickShellCosineWeight; positivity
  calc
    _ ≤ Real.sqrt s^9 * (B a * J * ℓ^111 * (∏ j, Real.sqrt (w j)) *
        ∏ j, relativeEntry_wickShellCosineWeight (n j)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (B a * J * ℓ^111 * (∏ j : Fin 9, Real.sqrt (s*w j))) *
        ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
      rw [← hProduct]
      ring
    _ ≤ _ := by
      have hA : B a ≤ ∑ a', B a' := Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ a)
      have hSum : 0 ≤ ∑ a', B a' := Finset.sum_nonneg fun k _ => hB k
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
          (zero_le_one.trans hJ)) hPow) hProductBound (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
          (by positivity)).trans_eq (mul_one _)) hWeight

/-- A participating unit-frequency cube has a cosine envelope
bounded by a fixed cubic in the stage length. -/
theorem wickVertexDyadic_unitModePrice {N : ℕ} (hN : 0 < N)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ) (v : WickVertexShellCell N)
    (hMeet : ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ) :
    (Real.sqrt 2 / Real.sqrt (s * ((2 : ℝ)^v.1 * (1 / (N : ℝ)))))^3 ≤
      (48 * (N : ℝ) * ℓ)^3 := by
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have hℓ₀ := zero_lt_one.trans_le hℓ
  let w : ℝ := s * ((2 : ℝ)^v.1 * (1 / (N : ℝ)))
  let B : ℝ := 48 * (N : ℝ) * ℓ
  have hw : 0 < w := by unfold w; positivity
  have hB : 1 ≤ B := by
    unfold B
    nlinarith [mul_le_mul hN₁ hℓ (by norm_num : 0 ≤ (1 : ℝ)) hN₀.le]
  have hWidth := (wickVertexDyadic_cell_widths hN hs hℓ₀ v hMeet).1
  have hW : 2/B ≤ w := by
    have hEq : 2/B = (1/(24*ℓ)) * (1/(N : ℝ)) := by
      unfold B
      field_simp [hN₀.ne', hℓ₀.ne']
      norm_num
    rw [hEq]
    unfold w
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hWidth (by positivity)
  have hBase : Real.sqrt 2 / Real.sqrt w ≤ B := by
    apply (sq_le_sq₀ (by positivity) (zero_le_one.trans hB)).1
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hw.le]
    have hBw : 2 ≤ B * w := by
      have h := (div_le_iff₀ (zero_lt_one.trans_le hB)).1 hW
      simpa [mul_comm] using h
    exact ((div_le_iff₀ hw).2 hBw).trans (le_self_pow₀ hB (by decide : 2 ≠ 0))
  exact pow_le_pow_left₀ (by positivity) hBase 3

end QG.Scalar.Fields
