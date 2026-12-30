import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBandLimit
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPlaneComparison

/-! The actual cut translated cube contact equals the original signed plane term on low active occupancies. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

/-- For a profile supported through `cap` and constant one below `threshold`,
the ordered averaged cut series agrees with the uncut physical contact on
both low active-band projections. The error has both energy floors, even
with arbitrary uncounted spectators in the fixed incoming Fock sector. -/
theorem wickVertexPlateauPhysicalSeries_lowBand {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (a₀ a₁ a₂ : Component) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 1 ≤ ℓ) (hs : 0 < s) (d : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (hMeet : ∀ j, ∃ k ∈ wickVertexHalfOpenCube ((2 : ℝ)^d j * (1 / (N : ℝ))) (i j).val,
      ‖k‖ ∈ Icc (1 / (4*s*ℓ)) s⁻¹)
    (b : Fin 3 → Option Bool) (P : (Fin 9 → ℝ) → ℝ) (hP : Continuous P)
    {H : Hilbert} (S : Sectors H) (m cap : ℕ)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (threshold : ℝ) (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    {A : ℝ} (hA : 0 ≤ A)
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ)))
      (wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P) n‖ ≤
        A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) :
    let l := wickVertexCubeCoefficientLabels d i b
    let G := wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P
    let coeff := relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ))) G
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let Q := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold + 1))
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let e := c.hbar / (24*s*ℓ)
    let avg (K : Op H) := relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2) K
      wickVertexPlateauWindow_integrable
    ∃ B : (Fin 9 → ℕ) → Op H, ∃ U : Op H,
      (∀ n u v, ⟪u, B n v⟫_ℂ = wickVertexCubeTranslatedForm C (l n) S c.hbar m cap F u v) ∧
      (∀ u v, ⟪u, U v⟫_ℂ = ∫ p, wickVertexCubeSymbolKernel C d i b G
        (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m) ∧
      let row (n : Fin 9 → ℕ) := (((s⁻¹ : ℝ) : ℂ) * coeff n) • B n +
        ((((s⁻¹ : ℝ) : ℂ) * coeff n) • B n).adjoint
      let T := ((s⁻¹ : ℝ) : ℂ) • U + (((s⁻¹ : ℝ) : ℂ) • U).adjoint
      let D := avg (∑' n, row n) - T
      HasSum (fun n => avg (row n)) (avg (∑' n, row n)) ∧
      D.comp Q = 0 ∧ Q.comp D = 0 ∧
      D.comp (E.P (Iio (e * (threshold + 1)))) = 0 ∧
      D.comp (Sq.P (Iio (e^2 * (threshold + 1)))) = 0 := by
  intro l G coeff ann ha Q E Sq e avg
  let cap' := max m cap
  have hm : m ≤ cap' := le_max_left m cap
  have hf : cap ≤ cap' := le_max_right m cap
  obtain ⟨Urows, U, hMode, hU, hRawU, _, hFix⟩ := wickVertexPlateauPhysicalSeries_fixed C c a₀ a₁ a₂
    R hρ hρ₀ hρ₁ hℓ hs d i b P hP S m cap' hm hC₁ hC₂ hA hCoeff
  obtain ⟨Mf, Mg, _, _, _, _, B, hB, hContact, hSum, _⟩ := wickVertexCubeOrdered C d i b S c.quantum.ne'
    m cap' F hF (C₁/s) (C₂/s^2) wickVertexPlateauWindow_integrable s⁻¹ G hA hCoeff
  have hCF (n : Fin 9 → ℕ) (u v : H.E) :
      ⟪u, B n v⟫_ℂ = wickVertexCubeTranslatedForm C (l n) S c.hbar m cap' F u v := hContact n u v
  have hCU (n : Fin 9 → ℕ) (u v : H.E) :
      ⟪u, Urows n v⟫_ℂ = wickVertexCubeTranslatedForm C (l n) S c.hbar m cap' (fun _ => 1) u v :=
    (hMode n u v).trans (wickVertexCubeUncutPlane C (l n) S c.quantum.ne' m cap' hm u v).symm
  refine ⟨B, U, fun n u v => ?_, hU, ?_⟩
  · rw [hCF, wickVertexCubeTranslatedForm, wickVertexCubeTranslatedForm,
      relativeEntry_wickOccupation_profile_cap _ _ hf hCap]
  let z (n : Fin 9 → ℕ) := ((s⁻¹ : ℝ) : ℂ) * coeff n
  let row (n : Fin 9 → ℕ) := z n • B n + (z n • B n).adjoint
  let rowU (n : Fin 9 → ℕ) := z n • Urows n + (z n • Urows n).adjoint
  let T := ((s⁻¹ : ℝ) : ℂ) • U + (((s⁻¹ : ℝ) : ℂ) • U).adjoint
  have hSU : HasSum rowU T := hRawU
  have hFixU : avg T = T := hFix
  let K := relativeEntry_wickShellSeriesCost m cap' Mf Mg
  have hK : 0 ≤ K := relativeEntry_wickShellSeriesCost_nonneg _ _ _ _
  have hMajor (n : Fin 9 → ℕ) : ‖z n‖ * K ≤ (|s⁻¹| * A * K) *
      ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
    change ‖((s⁻¹ : ℝ) : ℂ) * coeff n‖ * K ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCoeff n) (abs_nonneg _)) hK).trans_eq
      (by ring)
  have hCoeffs : Summable fun n => ‖z n‖ * K :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) hK) hMajor
      ((relativeEntry_wickShellCosineProduct_summable 9).mul_left (|s⁻¹| * A * K))
  have hRaw : HasSum row (∑' n, row n) := (relativeEntry_wickShellSeries_ordered E Sq
    (C₁/s) (C₂/s^2) wickVertexPlateauWindow_integrable B z (fun _ => K) hB hCoeffs).1
  have hAnn (n : Fin 9 → ℕ) (j : Fin 3) : wickVertexHalfOpenCube
      ((2 : ℝ)^(l n j).ring * (1 / (N : ℝ))) (l n j).cell.val ⊆ ann := by
    obtain ⟨k, hk, hk'⟩ := hMeet j
    exact wickVertexPlateauPhysical_enlargedBand C.positive (by linarith) hs (d j) (i j) hk hk'
  have hD (n : Fin 9 → ℕ) : (row n - rowU n).comp Q = 0 ∧ Q.comp (row n - rowU n) = 0 := by
    by_cases hEqual : F = fun _ => 1
    · have hEq : B n = Urows n := by
        ext v
        apply ext_inner_left ℂ
        intro u
        rw [hCF, hCU, hEqual]
      simp [row, rowU, hEq]
    let J (f : ℕ → ℝ) := if f = F then B n else Urows n
    have hJF : J F = B n := ite_eq_left rfl
    have hJU : J (fun _ => 1) = Urows n := ite_eq_right (Ne.symm hEqual)
    have hJ : ∀ f ∈ ({F, fun _ => 1} : Set (ℕ → ℝ)), ∀ u v,
        ⟪u, J f v⟫_ℂ = wickVertexCubeTranslatedForm C (l n) S c.hbar m cap' f u v := by
      rintro f (hf | hf) u v
      · rw [show f = F from hf, hJF, hCF]
      · rw [Set.mem_singleton_iff.mp hf, hJU, hCU]
    have hLow := wickVertexCubeTranslated_sub_lowBand C (l n) S c.quantum.ne' m cap' ha (hAnn n)
      hOne J hJ (z n)
    have hRel : row n - rowU n =
        z n • (B n - Urows n) + (z n • (B n - Urows n)).adjoint := by
      unfold row rowU
      simp only [smul_sub, map_sub]
      abel
    rw [hRel]
    simpa only [hJF, hJU] using hLow
  have hFloor (k : Space3) (hk : k ∈ ann) : e ≤ c.hbar * ‖k‖ := by
    change ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s) at hk
    change c.hbar / (24*s*ℓ) ≤ _
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hk.1 c.quantum.le
  have he : 0 ≤ e := div_nonneg c.quantum.le (by positivity : 0 ≤ 24*s*ℓ)
  have hFloors := wickVertexPlateauBandLimit S c.quantum.le he
    ha hFloor (C₁/s) (C₂/s^2) wickVertexPlateauWindow_integrable (hRaw.sub hSU) hD
  have hSub : avg ((∑' n, row n) - T) = avg (∑' n, row n) - T := by
    have hLinear (X Y : Op H) : avg (X - Y) = avg X - avg Y := by
      unfold avg relativeEntry_countOrderedAverages
      rw [relativeEntry_countAverage_sub, relativeEntry_countAverage_sub]
    rw [hLinear, hFixU]
  have hResult := hFloors.2.2
  change (avg ((∑' n, row n) - T)).comp Q = 0 ∧ Q.comp (avg ((∑' n, row n) - T)) = 0 ∧
      (avg ((∑' n, row n) - T)).comp (E.P (Iio (e * (threshold + 1)))) = 0 ∧
      (avg ((∑' n, row n) - T)).comp (Sq.P (Iio (e^2 * (threshold + 1)))) = 0 at hResult
  rw [hSub] at hResult
  exact ⟨hSum, hResult⟩

end QG.Scalar.Fields
