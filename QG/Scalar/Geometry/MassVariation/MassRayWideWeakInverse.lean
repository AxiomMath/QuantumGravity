import QG.Scalar.Geometry.Dirichlet.PerturbNearby
import QG.Scalar.Geometry.Dirichlet.WeakCritical
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extend the canonical weak inverse bound at a selected centre to
the unweighted energy Hilbert completion. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace NNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical InnerProductSpace

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
set_option maxRecDepth 2048

private theorem symmetric_bilin_inverse {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} (e : X → H) (he : DenseRange e)
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ a b, B a b = B b a)
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ a, ∃ b, ‖e b‖ ≤ 1 ∧ ‖e a‖ ≤ C * ‖B (e a) (e b)‖) :
    ∃ T : H ≃L[ℝ] H, (∀ a b, ⟪T a, b⟫_ℝ = B a b) ∧
      ∀ z, ‖T.symm z‖ ≤ C * ‖z‖ := by
  let A := continuousLinearMapOfBilin (𝕜 := ℝ) B
  have hA : ∀ a b, ⟪A a, b⟫_ℝ = B a b := continuousLinearMapOfBilin_apply B
  have hn : ∀ a, ‖a‖ ≤ C * ‖A a‖ := by
    intro a
    refine he.induction_on a (isClosed_le continuous_norm (continuous_const.mul A.continuous.norm)) ?_
    intro a
    obtain ⟨b, hb, hab⟩ := hlower a
    rw [← hA] at hab
    exact hab.trans (mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)) hC.le)
  have hanti : AntilipschitzWith ⟨C, hC.le⟩ A := A.antilipschitz_of_bound hn
  have hclosed : IsClosed (A.range : Set H) := hanti.isClosed_range A.uniformContinuous
  let _ : CompleteSpace A.range := hclosed.completeSpace_coe
  have hr : A.range = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (A.rangeᗮ).eq_bot_iff.mpr
    intro u hu
    have huA : ∀ z, ⟪A u, z⟫_ℝ = 0 := by
      intro z
      rw [hA, hsym, ← hA]
      exact hu (A z) ⟨z, rfl⟩
    have hn₀ : ‖A u‖ = 0 := by
      have h := huA (A u)
      rw [real_inner_self_eq_norm_sq] at h
      exact sq_eq_zero_iff.mp h
    have h0 := hn u
    rw [hn₀, mul_zero, norm_le_zero_iff] at h0
    exact h0
  let T := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hanti.injective) hr
  exact ⟨T, hA, fun z => by simpa only [show A (T.symm z) = z from T.apply_symm_apply z] using hn (T.symm z)⟩

private theorem extend_bilinear {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [AddCommGroup X] [Module ℝ X] (e : X →ₗ[ℝ] H) (he : DenseRange e)
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a b, ‖B a b‖ ≤ C * ‖e a‖ * ‖e b‖) :
    ∃ F : H →L[ℝ] H →L[ℝ] ℝ, ∀ a b, F (e a) (e b) = B a b := by
  let D (a : X) := (B a).extendOfNorm e
  have hb' (a : X) : ∀ b, ‖B a b‖ ≤ (C * ‖e a‖) * ‖e b‖ := hb a
  have hD (a b : X) : D a (e b) = B a b := LinearMap.extendOfNorm_eq he ⟨_, hb' a⟩ b
  let J : X →ₗ[ℝ] (H →L[ℝ] ℝ) :=
    { toFun := D
      map_add' := fun a b => by
        ext x
        refine he.induction_on x (isClosed_eq (D (a+b)).continuous ((D a).continuous.add (D b).continuous)) ?_
        intro y
        simp only [hD, map_add, LinearMap.add_apply, add_apply]
      map_smul' := fun r a => by
        ext x
        refine he.induction_on x (isClosed_eq (D (r • a)).continuous ((D a).continuous.const_smul r)) ?_
        intro y
        simp only [hD, map_smul, LinearMap.smul_apply, smul_apply,
          RingHom.id_apply] }
  have hJ (a : X) : ‖J a‖ ≤ C * ‖e a‖ :=
    LinearMap.opNorm_extendOfNorm_le he (mul_nonneg hC (norm_nonneg _)) (hb' a)
  exact ⟨J.extendOfNorm e, fun a b => by
    rw [LinearMap.extendOfNorm_eq he ⟨C, hJ⟩ a]
    exact hD a b⟩

open private compactAux_iff scalar_norm vector_norm from QG.Scalar.Geometry.Dirichlet.InverseHilbert
open private canonicalHessianDensity_integrable from QG.Scalar.Geometry.Dirichlet.PerturbNearby

private def compactAuxSubmodule : Submodule ℝ TestAux where
  carrier := {a | compactAux a}
  zero_mem' := by
    apply (compactAux_iff _).2
    exact ⟨HasCompactSupport.zero, HasCompactSupport.zero, fun _ => HasCompactSupport.zero,
      fun _ => HasCompactSupport.zero⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha₁, ha₂, haY, haV⟩ := (compactAux_iff a).mp ha
    obtain ⟨hb₁, hb₂, hbY, hbV⟩ := (compactAux_iff b).mp hb
    exact (compactAux_iff _).mpr ⟨ha₁.add hb₁, ha₂.add hb₂, fun i => (haY i).add (hbY i),
      fun i => (haV i).add (hbV i)⟩
  smul_mem' := by
    intro r a ha
    obtain ⟨ha₁, ha₂, haY, haV⟩ := (compactAux_iff a).mp ha
    exact (compactAux_iff _).mpr ⟨ha₁.smul_left, ha₂.smul_left, fun i => (haY i).smul_left,
      fun i => (haV i).smul_left⟩

/-- The order-zero Dirichlet Hilbert norm sums the physical gradient
norms of the eight scalar slots in quadrature. -/
abbrev WeakAuxiliary := PiLp 2 (fun _ : AuxiliarySlot => ScalarCompletion 0)

private theorem testSlot_value (a : TestAux) (q : AuxiliarySlot) :
    (testSlot q a : Function3) = auxiliarySlot (testAux a) q := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

def includeWeakAux (a : TestAux) : WeakAuxiliary :=
  WithLp.toLp 2 (fun q => includeScalar 0 (testSlot q a))

private def includeCompactWeak : compactAuxSubmodule →ₗ[ℝ] WeakAuxiliary where
  toFun := fun a => includeWeakAux a.val
  map_add' := by
    intro a b
    apply PiLp.ext
    rintro ⟨(_ | _), (_ | _)⟩ <;> apply map_add
  map_smul' := by
    intro r a
    apply PiLp.ext
    intro q
    change includeScalar 0 (testSlot q (r • a.val)) = r • includeScalar 0 (testSlot q a.val)
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> exact map_smul (includeScalar 0) _ _

private theorem dense_includeCompactWeak : DenseRange includeCompactWeak := by
  have h : DenseRange (fun F : AuxiliarySlot → CompactTest =>
      WithLp.toLp 2 (fun q => includeScalar 0 (F q).val)) :=
    (PiLp.homeomorph 2 (fun _ : AuxiliarySlot => ScalarCompletion 0)).symm.surjective.denseRange.comp
      (DenseRange.piMap (fun _ : AuxiliarySlot => (dense_scalar 0).comp dense_compactTest
        (includeScalar 0).continuous)) (PiLp.homeomorph 2 _).symm.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨F, rfl⟩
  let a : TestAux := (((F (false,none)).val, fun i => (F (false,some i)).val),
    (F (true,none)).val, fun i => (F (true,some i)).val)
  have ha := (compactAux_iff a).mpr ⟨(F _).property, (F _).property,
    fun i => (F (false,some i)).property, fun i => (F (true,some i)).property⟩
  refine ⟨⟨a,ha⟩, ?_⟩
  apply PiLp.ext
  rintro ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem scalar_zero_norm (f : Test) : ‖includeScalar 0 f‖ ^ 2 =
    ∑ i, ∫ x, (partialD f i x) ^ 2 := by
  change ‖scalarJets 0 f‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (⟨0, Fin.elim0⟩ : Orders 0)]
  · exact scalar_norm f
  · rintro ⟨n,d⟩ _ hn
    exact (hn (by fin_cases n; congr; exact Subsingleton.elim _ _)).elim
  · simp

theorem includeWeakAux_norm (a : TestAux) : ‖includeWeakAux a‖ = dirichlet (testAux a) := by
  refine le_antisymm (le_of_sq_le_sq ?_ (dirichlet_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _))
  all_goals
    rw [PiLp.norm_sq_eq_of_L2, dir_sq, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [includeWeakAux, PiLp.toLp_apply, Fintype.sum_option, testSlot]
    rw [scalar_norm, scalar_norm, vector_norm, vector_norm]
    simp only [scalar_zero_norm]
    linarith

private def testEval (x : Space3) : Test →ₗ[ℝ] ℝ where
  toFun := fun f => f x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def testSlotLinear (q : AuxiliarySlot) : TestAux →ₗ[ℝ] Test where
  toFun := testSlot q
  map_add' := by
    intro a b
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
  map_smul' := by
    intro r a
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

private def weakTestJet (x : Space3) : AuxiliaryJet → TestAux →ₗ[ℝ] ℝ
  | .inl q => (testEval x).comp (testSlotLinear q)
  | .inr (q, j) => (testEval x).comp ((testD j).toLinearMap.comp (testSlotLinear q))

private theorem weakTestJet_apply (x : Space3) (i : AuxiliaryJet) (a : TestAux) :
    weakTestJet x i a = auxiliaryJet (testAux a) i x := by
  rcases i with q | ⟨q, j⟩
  · exact congrFun (testSlot_value a q) x
  · change testD j (testSlot q a) x = partialD (auxiliarySlot (testAux a) q) j x
    rw [testD_apply, testSlot_value]

private def weakTestDensity (K : AuxiliaryKernel) (x : Space3) :
    TestAux →ₗ[ℝ] TestAux →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, K i j x • (LinearMap.mul ℝ ℝ).compl₁₂ (weakTestJet x i) (weakTestJet x j)

private theorem weakTestDensity_apply (K : AuxiliaryKernel) (x : Space3) (a b : TestAux) :
    weakTestDensity K x a b = auxiliaryKernelDensity K (testAux a) (testAux b) x := by
  simp only [weakTestDensity, weakTestJet_apply, auxiliaryKernelDensity, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul, mul_assoc]
  rfl

private theorem compactDensity_integrable {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y) (u v : compactAuxSubmodule) :
    Integrable (fun x => weakTestDensity (canonicalHessianKernel c y a) x u.val v.val) := by
  simpa only [weakTestDensity_apply] using
    canonicalHessianDensity_integrable hs hy u.property v.property

private def compactHessianApply {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y) (u : compactAuxSubmodule) :
    compactAuxSubmodule →ₗ[ℝ] ℝ where
  toFun := fun v => ∫ x, weakTestDensity (canonicalHessianKernel c y a) x u.val v.val
  map_add' := fun v w => by
    simpa only [Submodule.coe_add, map_add, Pi.add_apply] using
      integral_add (compactDensity_integrable hs hy u v) (compactDensity_integrable hs hy u w)
  map_smul' := fun r v => by
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul]

private def compactHessian {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y) :
    compactAuxSubmodule →ₗ[ℝ] compactAuxSubmodule →ₗ[ℝ] ℝ where
  toFun := compactHessianApply hs hy
  map_add' := fun u v => LinearMap.ext fun w => by
    simpa only [compactHessianApply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, map_add,
      LinearMap.add_apply, Pi.add_apply] using
      integral_add (compactDensity_integrable hs hy u w) (compactDensity_integrable hs hy v w)
  map_smul' := fun r u => LinearMap.ext fun v => by
    simp only [compactHessianApply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, map_smul,
      RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, integral_const_mul]

private theorem compactHessian_apply {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y) (u v : compactAuxSubmodule) :
    compactHessian hs hy u v = auxiliaryHessian (Energy.action c y 0) a (testAux u.val) (testAux v.val) := by
  rw [canonical_mixed_hessian_eq_kernel hs hy u.property v.property]
  exact integral_congr_ae (.of_forall fun x => weakTestDensity_apply _ x u.val v.val)

private theorem compactHessian_symm {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y) (u v : compactAuxSubmodule) :
    compactHessian hs hy u v = compactHessian hs hy v u := by
  change (∫ x, weakTestDensity (canonicalHessianKernel c y a) x u.val v.val) = _
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [weakTestDensity_apply, auxiliaryKernelDensity]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp : 0 < (baseDensityValues c y a x).metric.det :=
    ((Energy.regularPoint_of_stationary hs hy).positive x).det_pos
  have he := densityJetCoefficient_symm c (baseDensityValues c y a x) (baseDensityRates c y a x) hp i j
  rw [canonicalHessianKernel, canonicalHessianKernel, he]
  ring

@[reducible] local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local instance : CompleteSpace WeakAuxiliary :=
  PiLp.completeSpace 2 (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- The compact-test inverse bound of the actual stationary action gives
a bounded canonical Hessian inverse on the unweighted order-zero
Dirichlet completion, with the same bound on the inverse norm. -/
theorem weakAuxiliaryInverse_of_InverseBound {c : Constants} {y : Amp} {a : Aux} {C : ℝ}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y)
    (hi : InverseBound (Energy.action c y 0) a C) :
    ∃ T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary,
      (∀ u v : TestAux, compactAux u → compactAux v →
        ⟪T (includeWeakAux u), includeWeakAux v⟫_ℝ =
          auxiliaryHessian (Energy.action c y 0) a (testAux u) (testAux v)) ∧
      ∀ z, ‖T.symm z‖ ≤ C * ‖z‖ := by
  have hb (u v : compactAuxSubmodule) :
      ‖compactHessian hs hy u v‖ ≤ C * ‖includeCompactWeak u‖ * ‖includeCompactWeak v‖ := by
    change _ ≤ C * ‖includeWeakAux u.val‖ * ‖includeWeakAux v.val‖
    rw [compactHessian_apply, includeWeakAux_norm, includeWeakAux_norm, Real.norm_eq_abs]
    exact (hi.2 _ u.property).1 _ v.property
  obtain ⟨B, hB⟩ := extend_bilinear (H := WeakAuxiliary) (X := compactAuxSubmodule)
    includeCompactWeak dense_includeCompactWeak (compactHessian hs hy) hi.1.le hb
  have hsym (u v : WeakAuxiliary) : B u v = B v u := by
    refine dense_includeCompactWeak.induction_on₂ (p := fun a b => B a b = B b a)
      (isClosed_eq ((B.continuous.comp continuous_fst).clm_apply continuous_snd)
        ((B.continuous.comp continuous_snd).clm_apply continuous_fst)) ?_ u v
    intro a b
    rw [hB, hB]
    exact compactHessian_symm hs hy a b
  have hlower (u : compactAuxSubmodule) :
      ∃ v, ‖includeCompactWeak v‖ ≤ 1 ∧
        ‖includeCompactWeak u‖ ≤ C * ‖B (includeCompactWeak u) (includeCompactWeak v)‖ := by
    obtain ⟨v, hv, hn, hl⟩ := (hi.2 _ u.property).2
    obtain ⟨b, rfl⟩ := exists_testAux hv
    let w : compactAuxSubmodule := ⟨b, hv⟩
    refine ⟨w, ?_, ?_⟩
    · change ‖includeWeakAux b‖ ≤ 1
      rwa [includeWeakAux_norm]
    · rw [hB u w, compactHessian_apply, Real.norm_eq_abs]
      change ‖includeWeakAux u.val‖ ≤ _
      rwa [includeWeakAux_norm]
  obtain ⟨T, hT, hInv⟩ := symmetric_bilin_inverse (H := WeakAuxiliary)
    includeCompactWeak dense_includeCompactWeak B hsym hi.1 hlower
  refine ⟨T, fun u v hu hv => ?_, hInv⟩
  change ⟪T (includeCompactWeak ⟨u,hu⟩), includeCompactWeak ⟨v,hv⟩⟫_ℝ = _
  rw [hT, hB, compactHessian_apply]


end QG.Scalar.Geometry.Dirichlet
