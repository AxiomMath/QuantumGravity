import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSectorCompare

/-! The all-sector averaged window retains the exact owning-cell plane contact. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option maxHeartbeats 1100000 in
/-- The averaged cut-shell operator on the full Fock energy window has
the same adjacent-sector blocks as the fixed-sector physical construction.
The exact uncut comparison uses the same owning-cell kernel and has both
physical count floors. -/
theorem wickVertexDyadic_windowPlane {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    {H : Hilbert} (S : Sectors H) (m cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (threshold : ℝ) (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    (D : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let Q := E.P (Iic D)
    let e := c.hbar / (24*s*ℓ)
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold + 1))
    let M := relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2)
      (U + U.adjoint) wickVertexPlateauWindow_integrable
    ∃ B L : Op H,
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
          (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) ∧
      (B - L).comp P = 0 ∧ P.comp (B - L) = 0 ∧
      (B - L).comp (E.P (Iio (e * (threshold + 1)))) = 0 ∧
      (B - L).comp (Sq.P (Iio (e^2 * (threshold + 1)))) = 0 ∧
      ∀ (a b : ℕ), (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m) →
        (countNumberSector S a).comp (M.comp (countNumberSector S b)) =
          (countNumberSector S a).comp ((Q.comp (B.comp Q)).comp (countNumberSector S b)) := by
  intro E Sq Q e ann ha P M
  obtain ⟨B, U₀, A, _, _, hA, hCoeff, hB, hU₀, _, _, hDP, hPD, hDE, hDS, _, _, _⟩ :=
    wickVertexPhysicalShell_assembled C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
      S m cap F hF hCap threshold hOne hC₁ hC₂
  let τ := WickVertexShellIndex I
  let d (t : τ) (j : Fin 3) := (t.1 j).val.1
  let i (t : τ) (j : Fin 3) := (t.1 j).val.2
  let G (t : τ) := wickVertexPlateauPhysicalSymbol c (t.2.2 0) (t.2.2 1) (t.2.2 2)
    R ρ ℓ s (d t) (i t) (wickVertexShellFrameMultiplier C (i t) t.2.1 t.2.2)
  let coeff (t : τ) := wickVertexDyadic_shellCoefficient C c R ρ s ℓ t
  let z (t : τ) (n : Fin 9 → ℕ) := ((s⁻¹ : ℝ) : ℂ) * coeff t n
  let row (t : τ) (n : Fin 9 → ℕ) : Op H := z t n • B t n + (z t n • B t n).adjoint
  let scale : ℂ := ((s * Real.sqrt s : ℝ) : ℂ)
  let B₀ : Op H := scale • (∑ t, ∑' n, row t n)
  let avg (Y : Op H) := relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2)
    Y wickVertexPlateauWindow_integrable
  let L : Op H := scale • (∑ t, (((s⁻¹ : ℝ) : ℂ) • U₀ t + (((s⁻¹ : ℝ) : ℂ) • U₀ t).adjoint))
  have hPlane := wickVertexShellFramedKernel_matrix C c R hρ hρ₀ hρ₁ hℓ hs I hCover S m U₀ hU₀
  have hScale (t : τ) (n : Fin 9 → ℕ) :
      scale * z t n = (Real.sqrt s : ℂ) * coeff t n := by
    unfold scale z
    rw [Complex.ofReal_mul]
    push_cast
    have h : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp
  have hReal : conj scale = scale := by
    unfold scale
    exact Complex.conj_ofReal _
  have hRows (t : τ) (u v : H.E) :
      ⟪u, (scale • (∑' n, row t n)) v⟫_ℂ =
      (∑' n, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v) +
        conj (∑' n, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m v u) := by
    obtain ⟨Mf, Mg, _, _, _, _, B', hB', hContact, _, _⟩ := wickVertexCubeOrdered C (d t) (i t)
      t.2.1 S c.quantum.ne' m cap F hF (C₁/s) (C₂/s^2) wickVertexPlateauWindow_integrable
      s⁻¹ (G t) (hA t) (hCoeff t)
    have hEq : B' = B t := by
      funext n
      ext y
      apply ext_inner_left ℂ
      intro x
      exact (hContact n x y).trans (hB t n x y).symm
    subst B'
    let K := relativeEntry_wickShellSeriesCost m cap Mf Mg
    have hK := relativeEntry_wickShellSeriesCost_nonneg m cap Mf Mg
    have hZ (n : Fin 9 → ℕ) : ‖z t n‖ * K ≤ (|s⁻¹| * A t * K) *
        ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
      unfold z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hCoef : ‖coeff t n‖ ≤ A t * ∏ j, relativeEntry_wickShellCosineWeight (n j) := hCoeff t n
      calc
        _ ≤ (|s⁻¹| * (A t * ∏ j, relativeEntry_wickShellCosineWeight (n j))) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef (abs_nonneg _)) hK
        _ = _ := by ring
    have hZS : Summable (fun n => ‖z t n‖ * K) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) hK) hZ
        ((relativeEntry_wickShellCosineProduct_summable 9).mul_left (|s⁻¹| * A t * K))
    have hSum := (relativeEntry_wickShellSeries_ordered E Sq (C₁/s) (C₂/s^2)
      wickVertexPlateauWindow_integrable (B t) (z t) (fun _ => K) hB' hZS).1
    have hUp : Summable (fun n => z t n • B t n) := by
      apply Summable.of_norm
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hZS
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB' n) (norm_nonneg _)
    let W (u v : H.E) := (innerSL ℂ u).comp ((ContinuousLinearMap.apply ℂ H.E) v)
    have hCM (u v : H.E) : HasSum (fun n => wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v)
        (scale * W u v (∑' n, z t n • B t n)) := by
      apply (((hUp.hasSum.mapL (W u v)).mul_left scale)).congr_fun
      intro n
      change wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v = scale * ⟪u, (z t n • B t n) v⟫_ℂ
      rw [smul_apply, inner_smul_right, ← mul_assoc, hScale, hB]
      rfl
    have hMat := ((hSum.mapL (W u v)).mul_left scale)
    rw [smul_apply, inner_smul_right]
    apply hMat.unique
    apply (((hCM u v).summable.hasSum).add
      ((hCM v u).summable.hasSum.mapL Complex.conjCLE.toContinuousLinearMap)).congr_fun
    intro n
    change scale * ⟪u, row t n v⟫_ℂ =
      wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v +
        conj (wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m v u)
    unfold row
    simp only [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (z t n • B t n u) v, smul_apply, inner_smul_right, mul_add, ← mul_assoc, hScale]
    rw [← hReal, ← map_mul, ← mul_assoc, hScale, hB, hB]
    rfl
  have hRaw (u v : H.E) :
      let W (u v : H.E) := ∑ t : τ, ∑' n, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v
      ⟪u, B₀ v⟫_ℂ = W u v + conj (W v u) := by
    unfold B₀
    rw [Finset.smul_sum]
    simp only [sum_apply, inner_sum, hRows, Finset.sum_add_distrib, map_sum]
  refine ⟨avg B₀, L, hPlane, hDP, hPD, hDE, hDS, ?_⟩
  exact wickVertexDyadic_windowSectorCompare C c R ρ s ℓ I S cap F D m
    (C₁/s) (C₂/s^2) U B₀ hU hRaw

end QG.Scalar.Fields
