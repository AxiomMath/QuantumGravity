import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleDamping
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterTransfer

/-! One rapid error for the physical and ordinary comparisons of the
occupation writer and its adjoint. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply OccupationSeries

set_option autoImplicit false

variable {c : Constants} {x : Realized c} (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
  (hx : x.θ.boundary = A.boundary S B) (w : Field x) (ι : Type) [Fintype ι]

include hx in
/-- The matched writer comparison is uniform over both occupation
decompositions and all weight-controlled writers on their columns. -/
theorem eventually_writerDifferences :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ δ j ∧
      ∀ {q' p' q p : ι → Amp},
        AxisBudget j (2 * compareDepth ι + 3) q' → AxisBudget j (2 * compareDepth ι + 3) p' →
        AxisBudget j (2 * compareDepth ι + 3) q → AxisBudget j (2 * compareDepth ι + 3) p →
        AxisError j q' q → AxisError j p' p →
        ∀ D' D : Columns x.H (ι → ℕ), PhysicalLadders w j q' p' D' →
          ∀ {f : (ι → ℕ) → ι → ℕ} {W' W : Op x.H}, WeightControlled f →
            (∀ a u, W' (D'.V a u) = D'.V (f a) u) →
            (∀ a u, W (D.V a u) = D.V (f a) u) →
            (PhysicalLadders w j q p D →
              RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E)
                (compareDepth ι) (δ j) W' W ∧
              RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E)
                (compareDepth ι) (δ j) W'.adjoint W.adjoint) ∧
            (FreeLadders w q p D →
              RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J)
                (compareDepth ι) (δ j) W' W ∧
              RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J)
                (compareDepth ι) (δ j) W'.adjoint W.adjoint) := by
  obtain ⟨r, hPrices⟩ := eventually_fieldPrices A S B hx w (compareDepth ι)
  obtain ⟨ε, hRapid, hUnits⟩ := eventually_unitDifferences A S B hx w ι
  let k := matrixDampingOrder ι (differenceDegree ι)
  let δ (j : ℕ) := Real.sqrt (2 * ε j * dampingCost ι ((j : ℝ)^r) k) *
    WriterGraph.factor ι (differenceDegree ι)
  have hδ : RapidError δ :=
    (((hRapid.mul_left (PolynomialPrice.const 2)).mul_right
      (dampingCost_polynomial ι r k)).sqrt).mul_right (PolynomialPrice.const _)
  have hLimit : 2 * k ≤ compareDepth ι := le_max_right _ _
  have hBudget : 5 ≤ 2 * compareDepth ι + 3 := by
    have hOne : 1 ≤ compareDepth ι := le_max_left _ _
    omega
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPrices, hUnits] with j hj hPrice hUnit
  obtain ⟨hε, hMatrix⟩ := hUnit
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (WriterGraph.factor_ge_one _)), ?_⟩
  intro q' p' q p hq' hp' hq hp hqError hpError D' D hD' f W' W hf hW' hW
  have hBase : 1 ≤ (j : ℝ)^r := one_le_pow₀ (by exact_mod_cast hj)
  have hL : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  obtain ⟨hPhys, hFree⟩ := hMatrix (hq'.lower hBudget) (hp'.lower hBudget)
    (hq.lower hBudget) (hp.lower hBudget) hqError hpError D' D hD'
  have hNonneg := physicalSpectrum_nonnegative x S
  constructor
  · intro hD
    exact WriterGraph.rowDifference_finite D' D (LinearIsometryEquiv.refl ℂ x.H.E)
      hNonneg hNonneg hD'.2 hD.2 1 (differenceDegree ι) hBase hε hLimit
      (hPrice hq').1 (hPrice hp').1 (hPrice hq).1 (hPrice hp).1
      (by intro v b hv; exact hv) (hPhys hD) hf hW' hW
  · intro hD
    exact WriterGraph.rowDifference_finite D' D ((S.scaling (physicalS j)).trans x.J)
      hNonneg (S.joint_nonnegative c.quantum zero_le_one) hD'.2 hD.2
      1 (differenceDegree ι) hBase hε hLimit
      (hPrice hq').1 (hPrice hp').1 (hPrice hq).2 (hPrice hp).2
      (by intro v b hv; exact physicalSpectrum_scaling_graphBound x S hL hv) (hFree hD) hf hW' hW

end QG.Scalar.Measurements.Laboratory
