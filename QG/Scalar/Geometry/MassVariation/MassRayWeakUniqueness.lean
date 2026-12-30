import QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
import QG.Scalar.Geometry.MassVariation.MassRayWeakContinuity

/-! A perturbative uniqueness test for the weak stationary equation on the
line joining the selected and strong stationary solutions. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Approximation QG.Canonical QG.Canonical.BH.Calibration

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 2048

@[reducible] local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local instance : CompleteSpace WeakAuxiliary := PiLp.completeSpace 2 (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private dense_includeCompactWeak includeCompactWeak compactAuxSubmodule from
  QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

private theorem norm_le_of_dense_unit_tests
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : X → H)
    (he : DenseRange e) {z : H} {C : ℝ}
    (h : ∀ w, ‖⟪z, e w⟫_ℝ‖ ≤ C * ‖e w‖) : ‖z‖ ≤ C ∨ z = 0 := by
  by_cases hz : z = 0
  · exact Or.inr hz
  have hclosed : IsClosed {w : H | ‖⟪z, w⟫_ℝ‖ ≤ C * ‖w‖} :=
    isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
  have hb : ‖⟪z, z⟫_ℝ‖ ≤ C * ‖z‖ :=
    closure_minimal (range_subset_iff.mpr h) hclosed (he z)
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two] at hb
  exact Or.inl (le_of_mul_le_mul_right hb (norm_pos_iff.mpr hz))

/-- The weak variation on the auxiliary segment has a directional
derivative within the stated Dirichlet tolerance of the reference form. -/
def ControlsStationarySecant (c : Constants) (y : Amp) (a b : Aux)
    (T : WeakAuxiliary →L[ℝ] WeakAuxiliary) (Δ : WeakAuxiliary) (ε : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : TestAux, compactAux v →
    ∃ r : ℝ, ‖r‖ ≤ ε * ‖Δ‖ * ‖includeWeakAux v‖ ∧
      HasDerivWithinAt
        (fun s => weakVariation c y ((1 - s) • a + s • b) (testAux v) -
          s * ⟪T Δ, includeWeakAux v⟫_ℝ) r (Icc (0 : ℝ) 1) t

/-- Compare two zeros of the weak first variation on their affine
auxiliary segment. The directional remainder is measured against the
inverse at a fixed stationary centre. -/
theorem weak_zero_secant_unique
    {c : Constants} {y : Amp} {a b : Aux}
    (ha : ∀ v : TestAux, compactAux v → weakVariation c y a (testAux v) = 0)
    (hb : ∀ v : TestAux, compactAux v → weakVariation c y b (testAux v) = 0)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) {C ε : ℝ}
    (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖) (hC : 0 ≤ C) (hsmall : C * ε < 1)
    (Δ : WeakAuxiliary)
    (hsecant : ControlsStationarySecant c y a b T.toContinuousLinearMap Δ ε) :
    Δ = 0 := by
  have htest (v : compactAuxSubmodule) : ‖⟪T Δ, includeCompactWeak v⟫_ℝ‖ ≤
      (ε * ‖Δ‖) * ‖includeCompactWeak v‖ := by
    let F (s : ℝ) := weakVariation c y ((1-s) • a + s • b) (testAux v.val) -
      s * ⟪T Δ, includeWeakAux v.val⟫_ℝ
    let M := ε * ‖Δ‖ * ‖includeWeakAux v.val‖
    have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hsecant t ht v.val v.property
    let D (t : ℝ) : ℝ := if ht : t ∈ Icc (0 : ℝ) 1 then (hD t ht).choose else 0
    have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt F (D t) (Icc (0 : ℝ) 1) t := by
      simpa only [D, F, dite_eq_left ht, ContinuousLinearEquiv.coe_coe] using (hD t ht).choose_spec.2
    have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖D t‖ ≤ M := by
      simpa only [D, dite_eq_left ht] using (hD t ht).choose_spec.1
    have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hbound (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    have hF₀ : F 0 = 0 := by
      simp only [F, sub_zero, one_smul, zero_smul, add_zero, zero_mul]
      exact ha _ v.property
    have hF₁ : F 1 = -⟪T Δ, includeWeakAux v.val⟫_ℝ := by
      simp only [F, sub_self, zero_smul, one_smul, zero_add, one_mul,
        hb _ v.property, zero_sub]
    rw [hF₀, hF₁, sub_zero, norm_neg, sub_zero, norm_one, mul_one] at hm
    exact hm
  rcases norm_le_of_dense_unit_tests includeCompactWeak dense_includeCompactWeak htest with h | h
  · have hΔ := (hInv (T Δ)).trans (mul_le_mul_of_nonneg_left h hC)
    rw [T.symm_apply_apply, ← mul_assoc] at hΔ
    by_contra hn
    exact (not_le_of_gt hsmall) (le_of_mul_le_mul_right (by simpa only [one_mul] using hΔ)
      (norm_pos_iff.mpr hn))
  · exact T.injective (h.trans T.map_zero.symm)

/-- A smooth critical endpoint has zero compact weak first variation. -/
theorem stationary_compact_weak_zero {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y) (v : TestAux) (hv : compactAux v) :
    weakVariation c y a (testAux v) = 0 :=
  (zeroSource_action_hasDerivAt_weakVariation (Energy.regularPoint_of_stationary hs hy) hy
    (fun f hf => (hs.regular f hf).1) hs.defined hv).unique (hs.critical _ hv)

/-- Smooth stationary endpoints coincide in the controlled weak direction. -/
theorem weak_stationary_secant_unique
    {c : Constants} {y : Amp} {a b : Aux}
    (ha : Energy.Stationary c y 0 a) (hb : Energy.Stationary c y 0 b) (hy : SmoothEnergy y)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) {C ε : ℝ}
    (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖) (hC : 0 ≤ C) (hsmall : C * ε < 1)
    (Δ : WeakAuxiliary)
    (hsecant : ControlsStationarySecant c y a b T.toContinuousLinearMap Δ ε) :
    Δ = 0 :=
  weak_zero_secant_unique (stationary_compact_weak_zero ha hy) (stationary_compact_weak_zero hb hy)
    T hInv hC hsmall Δ hsecant

private def weakGradientSlot (i : Axis) : ScalarCompletion 0 →L[ℝ] RealL2 :=
  PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ) (i, 0) ∘L
    PiLp.proj 2 (fun _ : Orders 0 => TensorL2) (𝕜 := ℝ) ⟨⟨0, by decide⟩, Fin.elim0⟩ ∘L
      (scalarSpace 0).subtypeL

private theorem weakGradientSlot_eq (i : Axis) (u : ScalarCompletion 6) :
    weakGradientSlot i (dirichletForget (by decide) u) =
      scalarDerivativeL2 [i] (by simp) (by simp) (dirichletForget (by decide) u) := by
  refine (dense_scalar 6).induction_on u
    (isClosed_eq ((weakGradientSlot i).continuous.comp (dirichletForget _).continuous)
      ((scalarDerivativeL2 [i] (by simp) (by simp)).continuous.comp (dirichletForget _).continuous)) ?_
  intro f
  rw [dirichletForget_test, dirichletForget_test, scalarDerivativeL2_test]
  rfl

/-- Equality of the weak gradient coordinates on a strong slot gives
equality of its physical Dirichlet value. -/
theorem dirichletValue_eq_of_forget_zero_eq {u v : ScalarCompletion 6}
    (h : dirichletForget (by decide : 0 ≤ 6) u = dirichletForget (by decide : 0 ≤ 6) v) :
    dirichletValue 4 u = dirichletValue 4 v := by
  let z : ScalarCompletion 2 := dirichletForget (by decide) u
  let w : ScalarCompletion 2 := dirichletForget (by decide) v
  let f : Function3 := fun x => scalarValue x z - scalarValue x w
  have hd (q : ScalarCompletion 2) : Differentiable ℝ (fun x => scalarValue x q) :=
    (scalarDerivativeBCF_contDiff q).differentiable one_ne_zero
  have hzero (i : Axis) : partialD f i = 0 := by
    have he := congrArg (weakGradientSlot i) h
    rw [weakGradientSlot_eq, weakGradientSlot_eq] at he
    have he' := (scalarDerivativeBCF_ae_L2 [i] (by simp) (by simp) z).trans
      (he ▸ (scalarDerivativeBCF_ae_L2 [i] (by simp) (by simp) w).symm)
    have heq := Measure.eq_of_ae_eq he' (scalarDerivativeBCF [i] (by simp) z).continuous
      (scalarDerivativeBCF [i] (by simp) w).continuous
    funext x
    change fderiv ℝ ((fun x => scalarValue x z) - fun x => scalarValue x w) x (axis i) = 0
    rw [fderiv_sub (hd z x) (hd w x), sub_apply]
    change partialD (fun x => scalarValue x z) i x - partialD (fun x => scalarValue x w) i x = 0
    rw [show (fun x => scalarValue x z) = ⇑(scalarDerivativeBCF [] (by simp) z) from rfl,
      show (fun x => scalarValue x w) = ⇑(scalarDerivativeBCF [] (by simp) w) from rfl,
      scalarDerivativeBCF_partialD, scalarDerivativeBCF_partialD, heq, sub_self]
  have hf : Differentiable ℝ f := (hd z).sub (hd w)
  have hF (x : Space3) : fderiv ℝ f x = 0 := by
    rw [fderiv_partialD]
    simp only [hzero, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  have hconst (x : Space3) : f x = f 0 := is_const_of_fderiv_eq_zero hf hF x 0
  have htail : Tendsto f (Bornology.cobounded Space3) (𝓝 0) := by
    simpa only [sub_zero] using (scalarValue_tendsto z).sub (scalarValue_tendsto w)
  have hconstTail : Tendsto f (Bornology.cobounded Space3) (𝓝 (f 0)) :=
    tendsto_const_nhds.congr (fun x => (hconst x).symm)
  have hval : f 0 = 0 := tendsto_nhds_unique hconstTail htail
  ext x
  exact sub_eq_zero.mp ((hconst x).trans hval)

/-- Forget the higher spatial gradients on each slot before applying
the physical weak Dirichlet inverse. -/
def weakAuxiliaryOfStrong (u : AuxiliarySlot → ScalarCompletion 6) : WeakAuxiliary :=
  WithLp.toLp 2 (fun q => dirichletForget (by decide) (u q))

theorem auxiliary_eq_of_weakAuxiliaryOfStrong_eq {a b : Aux} {u v : AuxiliarySlot → ScalarCompletion 6}
    (ha : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x)
    (hb : ∀ q x, dirichletValue 4 (v q) x = auxiliarySlot b q x)
    (h : weakAuxiliaryOfStrong u = weakAuxiliaryOfStrong v) : a = b := by
  have hs (q : AuxiliarySlot) : auxiliarySlot a q = auxiliarySlot b q := by
    have hq : dirichletForget (by decide : 0 ≤ 6) (u q) = dirichletForget (by decide) (v q) :=
      congrArg (fun z : WeakAuxiliary => z q) h
    funext x
    exact (ha q x).symm.trans
      ((congrArg (fun g : BoundedField => g x) (dirichletValue_eq_of_forget_zero_eq hq)).trans (hb q x))
  exact Prod.ext (Prod.ext (hs (false, none)) (funext fun i => hs (false, some i)))
    (Prod.ext (hs (true, none)) (funext fun i => hs (true, some i)))

end QG.Scalar.Geometry.Dirichlet
