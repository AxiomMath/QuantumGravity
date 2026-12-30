import QG.Scalar.Fields.Occupation.OccupiedCubicKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Install the finite occupied cubic row under the original nearby mask. -/

noncomputable section

open MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Removal Recognition Canonical.RadialDelay QG.Spectral

/-- Plane coefficient and cutoffs for one shell. The coefficient is
already the three-creation polarization projected to the plane screens. -/
structure CubicShellInput where
  coefficient : Shell 3 → Spins 3 → ℂ
  coefficientMeasurable : ∀ a, Measurable fun k => coefficient k a
  coefficientBound : ℝ
  coefficient_le : ∀ k a, (∑ j, k j) = 0 → ‖coefficient k a‖ ≤ coefficientBound
  outGate : Shell 3 → ℂ
  outGateMeasurable : Measurable outGate
  outGate_le : ∀ k, ‖outGate k‖ ≤ 1
  supportRadius : ℝ
  outGate_support : ∀ k ∉ Metric.closedBall (0 : Shell 3) supportRadius, outGate k = 0

/-- The fixed normalized defect bump is common to all the shells. -/
structure CubicDefectBump where
  toFun : Space3 → ℝ
  smooth : ContDiff ℝ ∞ toFun
  radial : ∀ k l, ‖k‖ = ‖l‖ → toFun k = toFun l
  nonneg : ∀ k, 0 ≤ toFun k
  support : Function.support toFun ⊆ Metric.ball (0 : Space3) 1
  integral : (∫ k, toFun k) = 1
  bound : ℝ
  le_bound : ∀ k, toFun k ≤ bound

theorem CubicDefectBump.scaledIntegral (D : CubicDefectBump) {δ : ℝ} (hδ : 0 < δ) :
    (∫ k, cubicScaledDefectBump δ (fun q => D.toFun q) k) = 1 := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hconst (k : Space3) : cubicScaledDefectBump δ (fun q => D.toFun q) k =
      (δ ^ 3)⁻¹ • ((D.toFun (δ⁻¹ • k) : ℝ) : ℂ) := by
    simp [cubicScaledDefectBump, Complex.real_smul]
  simp_rw [hconst, integral_smul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun q : Space3 => (D.toFun q : ℂ))
    δ⁻¹ (hR := inv_nonneg.mpr hδ.le), hdim, integral_complex_ofReal, D.integral,
    ← mul_smul, inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero 3 hδ.ne'), one_smul,
    Complex.ofReal_one]

theorem CubicDefectBump.scaledSupport (D : CubicDefectBump) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (cubicScaledDefectBump δ (fun q => D.toFun q)) ⊆
      Metric.ball (0 : Space3) δ := by
  intro k hk
  have hD : δ⁻¹ • k ∈ Function.support D.toFun := by
    intro hn
    apply hk
    simp [cubicScaledDefectBump, hn]
  have hnorm := mem_ball_zero_iff.mp (D.support hD)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), ← div_eq_inv_mul,
    div_lt_one hδ] at hnorm
  exact mem_ball_zero_iff.mpr hnorm

def anchorShellScale (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

theorem anchorShellScale_pos (k : ℕ) : 0 < anchorShellScale k := by
  unfold anchorShellScale
  positivity

def CubicShellInput.kernel (S : CubicShellInput) (σ : ℝ) (D : CubicDefectBump) : Modes 3 → ℂ :=
  cubicRegularized σ S.coefficient
    (cubicScaledDefectBump (anchorDefectRadius σ) (fun k => D.toFun k)) S.outGate

theorem CubicShellInput.kernel_memLp (S : CubicShellInput) (σ : ℝ) (D : CubicDefectBump) :
    MemLp (S.kernel σ D) 2 (dm 3) := by
  have hD : Measurable (fun k => (D.toFun k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp D.smooth.continuous.measurable
  have hDb (k : Space3) : ‖(D.toFun k : ℂ)‖ ≤ D.bound := by
    rw [Complex.norm_real, Real.norm_of_nonneg (D.nonneg k)]
    exact D.le_bound k
  exact cubicRegularized_memLp S.coefficientMeasurable S.coefficient_le
    (cubicScaledDefectBump_measurable hD _) (cubicScaledDefectBump_norm hDb _)
    S.outGateMeasurable S.outGate_le S.outGate_support

/-- Apply the raising row in dimensionless momenta and read it back
with the actual Fock dilation. The mixed row remains in the physical
coordinates. Take the adjoint of the whole dilated raising row. -/
def CubicShellInput.raise {H : Hilbert} {h : ℝ} (F : Fock H h) (N : ℕ) (k : ℕ)
    (S : CubicShellInput) (D : CubicDefectBump) : Op H :=
  let σ := anchorShellScale k
  anchoredCubicRaising F N (S.kernel_memLp σ D) (Λ := anchorOccupationScale σ)
    (Real.rpow_pos_of_pos (anchorShellScale_pos k) _) (anchorLegRadius σ)

def CubicShellInput.row {H : Hilbert} {h : ℝ} (F : Fock H h) (N : ℕ) (k : ℕ)
    (S : CubicShellInput) (D : CubicDefectBump) (mixed : Op H) : Op H :=
  let U := unitaryOp (F.scaling (anchorShellScale k))
  let physical := U.adjoint * S.raise F N k D * U
  mixed + physical + physical.adjoint

theorem CubicShellInput.row_inner {H : Hilbert} {h : ℝ} (F : Fock H h) (N : ℕ) (k : ℕ)
    (S : CubicShellInput) (D : CubicDefectBump) (mixed : Op H) (v w : H.E) :
    let U := F.scaling (anchorShellScale k)
    let A := S.raise F N k D
    ⟪S.row F N k D mixed v, w⟫_ℂ =
      ⟪mixed v, w⟫_ℂ + ⟪A (U v), U w⟫_ℂ + ⟪U v, A (U w)⟫_ℂ := by
  dsimp only
  let U := unitaryOp (F.scaling (anchorShellScale k))
  let A := S.raise F N k D
  let T := U.adjoint * A * U
  change ⟪(mixed + T + T.adjoint) v, w⟫_ℂ =
    ⟪mixed v, w⟫_ℂ + ⟪A (U v), U w⟫_ℂ + ⟪U v, A (U w)⟫_ℂ
  have hT (z y : H.E) : ⟪T z, y⟫_ℂ = ⟪A (U z), U y⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left U y (A (U z))
  simp only [add_apply, inner_add_left, hT,
    ContinuousLinearMap.adjoint_inner_left]
  rw [← inner_conj_symm (𝕜 := ℂ) v (T w), hT, inner_conj_symm]


theorem CubicShellInput.row_selfAdjoint {H : Hilbert} {h : ℝ} (F : Fock H h) (N : ℕ) (k : ℕ)
    (S : CubicShellInput) (D : CubicDefectBump) {mixed : Op H} (hmixed : IsSelfAdjoint mixed) :
    IsSelfAdjoint (S.row F N k D mixed) := by
  unfold CubicShellInput.row
  set T : Op H := _ * _ * _
  change star (mixed + T + star T) = mixed + T + star T
  rw [star_add, star_add, hmixed.star_eq, star_star]
  abel

variable {c : Constants} {x : Realized c}

/-- Use the same widened window count cap and the same sixteen-leg
nearby mask when installing the concrete bounded rows. -/
theorem exists_anchorOnCubicNearby16 (W : Windows) (start : ℝ)
    (g : Bump) (D : Fin 3 → ℕ → ℝ) (χ π : Fin 3 → ℕ → ℝ → ℂ)
    (hχ : ∀ i j, IsBoundedBorel (χ i j)) (hπ : ∀ i j, IsBoundedBorel (π i j))
    (hχr : ∀ i j z, star (χ i j z) = χ i j z)
    (hπr : ∀ i j z, star (π i j z) = π i j z)
    (S : Fin 3 → ℕ → ℕ → CubicShellInput) (bump : CubicDefectBump)
    (mixed : Fin 3 → ℕ → ℕ → Op x.H) (hm : ∀ i j k, IsSelfAdjoint (mixed i j k))
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hψr : ∀ t, star (ψ t) = ψ t) :
    ∃ A : InstalledAnchor (x := x) W start, A.window = anchorWindow c ∧ A.scale = anchorDyad ∧
      A.delta = (fun i j => c.mass * anchorDyad i j ^ (-(1/2 : ℝ))) ∧
      A.chi = χ ∧ A.pi = π ∧ A.near = anchorNearby16 x g D ∧
      A.shells = (fun i j => ∑ k ∈ anchorShellIndices (anchorDyad i j),
        (S i j k).row x.F ⌈((22/10 : ℝ) * anchorDyad i j) ^ 3⌉₊ k bump (mixed i j k)) ∧
      A.weight = ψ :=
  exists_anchorOnNearby16 W start g D χ π hχ hπ hχr hπr
    (fun i j k => (S i j k).row x.F ⌈((22/10 : ℝ) * anchorDyad i j) ^ 3⌉₊ k bump (mixed i j k))
    (fun i j k => (S i j k).row_selfAdjoint x.F _ k bump (hm i j k)) hψ hψr

end QG.Scalar.Fields.OccupiedSandwich
