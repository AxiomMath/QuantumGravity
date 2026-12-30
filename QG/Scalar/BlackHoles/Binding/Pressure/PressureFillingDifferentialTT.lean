import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateExterior
import QG.Scalar.Laboratory.Controls.ScreenPatterns
import QG.Boson.Labels.Fourier

/-! The screened Cartesian tensor label as a local fourth-order test. -/

noncomputable section

open QG.ScalarModel QG.Geometry QG.Boson QG.Boson.Labels
open scoped SchwartzMap ContDiff Topology

namespace QG.Scalar.Binding.PressureFillingDifferentialTT

open PressureFillingWeylPhaseVolume (scalarTTProjection)
open QG.Boson.TensorTests (screenCoordinate)
open private plane plane_symm tensorCoeff momentumSquare kronecker
  from QG.Boson.TensorTests.Screen
open private tsupport_transverseBlock tsupport_test_sum transformAt transformAt_apply
  transformAt_transverseTest from QG.Scalar.Laboratory.Controls.ScreenPatterns

private theorem plane_eq_project (k : Space3) (i j : Axis) : plane k i j = Project k i j := by
  have hLen : momentumSquare k = ‖k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [momentumSquare, Real.norm_eq_abs]
  change kronecker i j - k j * (k i / momentumSquare k) = kr i j - k i * k j / ‖k‖ ^ 2
  rw [hLen]
  change kr i j - k j * (k i / ‖k‖ ^ 2) = _
  ring

private theorem physical_transverseBlock (f : Test) {k : Space3} (hk : k ≠ 0)
    (a b i j : Axis) :
    transformSchwartz ((transverseBlock a b f).val i j) k =
      ((‖k‖ ^ 4 : ℝ) : ℂ) *
        scalarTTProjection k (.inl (i, j)) (.inl (a, b)) * transformSchwartz f k := by
  rw [transformSchwartz_apply, transformSchwartz_apply, ← transformAt_apply k, ← transformAt_apply k]
  simp only [transverseBlock_apply, map_smul,
    map_add, map_sub, Complex.real_smul, transformAt_transverseTest, scalarTTProjection,
    screenCoordinate, ite_eq_right hk, tensorCoeff, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  rw [plane_symm k a i, plane_symm k b j, plane_symm k b i, plane_symm k a j]
  simp only [plane_eq_project]
  norm_num
  ring

/-- Apply the denominator-cleared TT projector to arbitrary real Schwartz
potentials. Each block already lies in the original TT test submodule. -/
def reconstruct (S : TensorTest) : TT :=
  ∑ a : Axis, ∑ b : Axis, transverseBlock a b (S a b)

private theorem reconstruct_entry (S : TensorTest) (i j : Axis) :
    (reconstruct S).val i j = ∑ a : Axis, ∑ b : Axis, (transverseBlock a b (S a b)).val i j := by
  simp only [reconstruct, Submodule.coe_sum, Finset.sum_apply]

/-- Reconstruction preserves the support of the potentials, componentwise. -/
theorem reconstruct_support {O : Set Space3} (hO : IsClosed O) {S : TensorTest}
    (hS : ∀ a b, tsupport (S a b : Space3 → ℝ) ⊆ O) (i j : Axis) :
    tsupport ((reconstruct S).val i j : Space3 → ℝ) ⊆ O := by
  rw [reconstruct_entry]
  apply tsupport_test_sum _ hO
  intro a
  apply tsupport_test_sum _ hO
  intro b
  exact (tsupport_transverseBlock (S a b) a b i j).trans (hS a b)

/-- At every nonzero physical momentum, the local test realizes precisely
the tensor block of the original screen times the fourth power of momentum.
Thus dividing by that fourth power on a working annulus gives the potential
for the compact approximation. -/
theorem reconstruct_fourier (S : TensorTest) {k : Space3} (hk : k ≠ 0) (i j : Axis) :
    transformSchwartz ((reconstruct S).val i j) k =
      ((‖k‖ ^ 4 : ℝ) : ℂ) * ∑ a : Axis, ∑ b : Axis,
        scalarTTProjection k (.inl (i, j)) (.inl (a, b)) * transformSchwartz (S a b) k := by
  rw [reconstruct_entry]
  simp only [map_sum, sum_apply, physical_transverseBlock _ hk, Finset.mul_sum, mul_assoc]


/-- Applying the local fourth-order operator to the inverse-weighted
potential restores the desired Fourier weight, with the original tensor
screen. This equality is pointwise away from the zero momentum. -/
theorem reconstruct_weightedFourier (S : TensorTest) {k : Space3} (hk : k ≠ 0)
    (weight : ℝ) (f : Axis → Axis → ℂ)
    (hPotential : ∀ a b, transformSchwartz (S a b) k =
      (‖k‖ ^ (weight - 4) : ℝ) * f a b) (i j : Axis) :
    transformSchwartz ((reconstruct S).val i j) k =
      (‖k‖ ^ weight : ℝ) * ∑ a : Axis, ∑ b : Axis,
        scalarTTProjection k (.inl (i, j)) (.inl (a, b)) * f a b := by
  have hK := norm_pos_iff.mpr hk
  have hWeight : ‖k‖ ^ (4 : ℕ) * ‖k‖ ^ (weight - 4) = ‖k‖ ^ weight := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hK]
    norm_num
  rw [reconstruct_fourier S hk i j, ← hWeight, Complex.ofReal_mul]
  simp_rw [Finset.mul_sum, hPotential]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring


open Filter MeasureTheory Set
open PressureFillingSemiclassical (Spatial exteriorProjection radialGate radialGate_support)
open PressureFillingWeylTraceRemainder (fillingTT_gate fillingTT_gate_smooth_compact HasMomentumMultiplier)
open PressureFillingGateExterior (scaledMultiplier_separated)

/-- Radial weights for the ordinary quadratures and the inverse fourth-order
tensor reconstruction, with the same angular and radial gate. -/
def weightedGate (α β d weight : ℝ) (i j : Component) (k : Space3) : ℂ :=
  (‖k‖ ^ weight : ℝ) * fillingTT_gate α β d k i j

/-- The physical radial weight contributes just its homogeneous
power of the dilation. The working annulus stays fixed in the symbol. -/
theorem weightedGate_dilate {K : ℝ} (hK : 0 < K) (α β d weight : ℝ)
    (i j : Component) (k : Space3) :
    weightedGate α β d weight i j (K⁻¹ • k) =
      (K ^ (-weight) : ℝ) * ((‖k‖ ^ weight : ℝ) * fillingTT_gate α β d (K⁻¹ • k) i j) := by
  rw [weightedGate, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le),
    Real.mul_rpow (inv_nonneg.mpr hK.le) (norm_nonneg _), Complex.ofReal_mul,
    Real.inv_rpow hK.le, Real.rpow_neg hK.le, mul_assoc]


theorem weightedGate_smooth_compact {α β d : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d)
    (weight : ℝ) (i j : Component) :
    ContDiff ℝ ∞ (weightedGate α β d weight i j) ∧
      HasCompactSupport (weightedGate α β d weight i j) := by
  have hG := fillingTT_gate_smooth_compact hα hβ hd i j
  refine ⟨?_, hG.2.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)⟩
  · rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k = 0
    · have hBall : {p : Space3 | ‖p‖ < α} ∈ 𝓝 k :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [hk] using hα)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hBall] with p hp
      have hz : radialGate α β d ‖p‖ = 0 := by
        by_contra hn
        exact (not_lt_of_ge hp.le) (radialGate_support hβ hd (norm_nonneg _) hn).1
      simp [weightedGate, fillingTT_gate, hz]
    · have hW : ContDiffAt ℝ ∞ (fun q : Space3 => ‖q‖ ^ weight) k :=
        (contDiffAt_norm ℝ hk).rpow_const_of_ne (norm_ne_zero_iff.mpr hk)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k hW).mul hG.1.contDiffAt
  · intro k hk hz
    exact hk (by simp [weightedGate, hz])

/-- The weighted gate retains rapid operator norm separation between
fixed collars, with a constant independent of the dilation and the input. -/
theorem weightedGate_separated {α β d b ρ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d)
    (hρ : 0 < ρ) (weight : ℝ) (i j : Component) (N : ℕ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ G : Spatial →L[ℂ] Spatial,
      HasMomentumMultiplier (weightedGate α β d weight i j) K G →
      ‖(exteriorProjection (b + ρ)).comp
        (G.comp (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b))‖ ≤ C * (K ^ N)⁻¹ := by
  obtain ⟨hSmooth, hCompact⟩ := weightedGate_smooth_compact hα hβ hd weight i j
  exact scaledMultiplier_separated hSmooth hCompact hρ N

end QG.Scalar.Binding.PressureFillingDifferentialTT
