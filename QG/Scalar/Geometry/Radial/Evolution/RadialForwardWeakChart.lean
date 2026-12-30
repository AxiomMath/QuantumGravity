import QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant

/-! The physical weak Hessian uses only values and first gradients.
Its lower-order stationary endpoints act in the original weak space. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000

@[reducible] private local instance lowerChartWeakNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance lowerChartWeakInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private planeInputs_continuous_of_smooth_direction from QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing
open private canonicalKernel_continuous_of_plane from QG.Scalar.Geometry.MassVariation.MassRayStationarySecant
open private freezeAuxiliaryMultipliers_two freezeAuxiliaryMultipliers_segment_two auxFields_two_combination
  secant_remainder_le from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private includeCompactWeak dense_includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private norm_le_of_dense_unit_tests from QG.Scalar.Geometry.MassVariation.MassRayWeakUniqueness

open private testSlot_value compactAuxSubmodule from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private compactAux_iff from QG.Scalar.Geometry.Dirichlet.InverseHilbert
open private weightedIntegral weightedTest_integrable from QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing

/-- Keep the weak Dirichlet gradient coordinates of the lower chart. -/
def lowerAuxiliaryForget (s : ℕ) : (AuxiliarySlot → ScalarCompletion (s+1+2)) →L[ℝ] WeakAuxiliary :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AuxiliarySlot => ScalarCompletion 0)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun q => dirichletForget (Nat.zero_le _) ∘L ContinuousLinearMap.proj q)

theorem lowerAuxiliaryForget_injective (s : ℕ) : Function.Injective (lowerAuxiliaryForget s) := by
  intro u v h
  funext q
  exact dirichletForget_zero_injective _ (congrArg (fun z : WeakAuxiliary => z q) h)

private def lowerStrongJet (s : ℕ) (i : AuxiliaryJet) : (AuxiliarySlot → ScalarCompletion (s+1+2)) →L[ℝ] BoundedField :=
  match i with
  | .inl q => dirichletValue (s+1) ∘L ContinuousLinearMap.proj q
  | .inr (q, k) => dirichletValue s ∘L dirichletDeriv (s+2) k ∘L ContinuousLinearMap.proj q

private theorem lowerStrongJet_rep {s : ℕ} {u : AuxiliarySlot → ScalarCompletion (s+1+2)} {a : Aux}
    (h : ∀ q x, dirichletValue (s+1) (u q) x = auxiliarySlot a q x) (i : AuxiliaryJet) :
    ⇑(lowerStrongJet s i u) = auxiliaryJet a i := by
  rcases i with q | ⟨q,k⟩
  · exact funext (h q)
  · have he : ⇑(dirichletValue (s+1) (u q)) = auxiliarySlot a q := funext (h q)
    change ⇑(dirichletValue s (dirichletDeriv (s+2) k (u q))) = partialD (auxiliarySlot a q) k
    rw [← dirichletValue_partialD s k (u q), he]

private theorem dense_lowerStrongCompactSlots (s : ℕ) : DenseRange
    (fun v : compactAuxSubmodule => fun q => includeScalar (s+1+2) (testSlot q v.val)) := by
  have h := DenseRange.piMap (fun _ : AuxiliarySlot => (dense_scalar (s+1+2)).comp dense_compactTest
    (includeScalar (s+1+2)).continuous)
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨F, rfl⟩
  let a : TestAux := ((F (false, none), fun i => F (false, some i)),
    (F (true, none), fun i => F (true, some i)))
  have ha : compactAux a := (compactAux_iff a).2
    ⟨(F (false, none)).property, (F (true, none)).property,
      fun i => (F (false, some i)).property, fun i => (F (true, some i)).property⟩
  exact ⟨⟨a,ha⟩, funext fun ⟨b,q⟩ => by cases b <;> cases q <;> rfl⟩

/-- A continuous physical representative of the kernel pairs against
any strong variation in the original weak Hessian. Compact support is
required only of the second argument. -/
theorem weakHessianOperator_apply_lowerStrong_test (s : ℕ) (K : WeakHessianCoefficients)
    (L : AuxiliaryKernel) (hL : ∀ i j, Continuous (L i j))
    (hK : ∀ i j, K.kernel i j =ᵐ[volume] L i j)
    (u : AuxiliarySlot → ScalarCompletion (s+1+2)) (a : Aux)
    (ha : ∀ q x, dirichletValue (s+1) (u q) x = auxiliarySlot a q x)
    (v : TestAux) (hv : compactAux v) :
    ⟪weakHessianOperator K (lowerAuxiliaryForget s u), includeWeakAux v⟫_ℝ =
      ∫ x, auxiliaryKernelDensity L a (testAux v) x := by
  let I (i j : AuxiliaryJet) := weightedIntegral (weightedTest_integrable hL hv i j)
  let F (w : AuxiliarySlot → ScalarCompletion (s+1+2)) := ∑ i, ∑ j, I i j (lowerStrongJet s i w)
  have hF : Continuous F := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (I i j).continuous.comp (lowerStrongJet s i).continuous
  have hEval {w : AuxiliarySlot → ScalarCompletion (s+1+2)} {b : Aux}
      (h : ∀ q x, dirichletValue (s+1) (w q) x = auxiliarySlot b q x) :
      F w = ∫ x, auxiliaryKernelDensity L b (testAux v) x := by
    have he (x : Space3) : auxiliaryKernelDensity L b (testAux v) x =
        ∑ i, ∑ j, lowerStrongJet s i w x * (L i j x * auxiliaryJet (testAux v) j x) := by
      simp only [auxiliaryKernelDensity, lowerStrongJet_rep h]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hi (i j : AuxiliaryJet) :
        Integrable (fun x => lowerStrongJet s i w x * (L i j x * auxiliaryJet (testAux v) j x)) :=
      (weightedTest_integrable hL hv i j).bdd_mul (lowerStrongJet s i w).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => (lowerStrongJet s i w).norm_coe_le_norm x)
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
    rfl
  rw [← hEval ha]
  refine (dense_lowerStrongCompactSlots s).induction_on u
    (isClosed_eq (((weakHessianOperator K).continuous.comp (lowerAuxiliaryForget s).continuous).inner
      continuous_const) hF) ?_
  intro w
  have hforget : lowerAuxiliaryForget s (fun q => includeScalar (s+1+2) (testSlot q w.val)) =
      includeWeakAux w.val := by
    apply PiLp.ext
    intro q
    exact dirichletForget_test (Nat.zero_le _) _
  rw [hforget, weakHessianOperator_apply_compact K _ _ w.property hv,
    hEval (b := testAux w.val) (fun q x => by rw [← testSlot_value, dirichletValue_test])]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hK i)] with x hx
  simp only [auxiliaryKernelDensity, hx]

private theorem lowerControlsStationarySecant {s : ℕ} {c : Constants} {y : Amp} {a b : Aux}
    (hy : SmoothEnergy y) (T : WeakAuxiliary →L[ℝ] WeakAuxiliary) (ε : ℝ)
    (u v : AuxiliarySlot → ScalarCompletion (s+1+2))
    (hu : ∀ i x, dirichletValue (s+1) (u i) x = auxiliarySlot a i x)
    (hv : ∀ i x, dirichletValue (s+1) (v i) x = auxiliarySlot b i x)
    (hs : ∀ f ∈ auxFields (b - a), ContDiff ℝ 2 f)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, let A := (1-t) • a + t • b
      Energy.RegularPoint c y A ∧ (∀ f ∈ auxFields A, ContDiff ℝ 2 f) ∧
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y A i j) ∧
        ‖weakHessianOperator K - T‖ ≤ ε) :
    ControlsStationarySecant c y a b T (lowerAuxiliaryForget s v - lowerAuxiliaryForget s u) ε := by
  intro t ht w hw
  let A := (1-t) • a + t • b
  let Δ := lowerAuxiliaryForget s v - lowerAuxiliaryForget s u
  obtain ⟨hr, ha, K, hK, hbound⟩ := hsegment t ht
  have hrep (q : AuxiliarySlot) (x : Space3) :
      dirichletValue (s+1) ((v - u) q) x = auxiliarySlot (b - a) q x := by
    simp only [Pi.sub_apply, map_sub, BoundedContinuousFunction.sub_apply, hv, hu]
    cases q with
    | mk k i => cases k <;> cases i <;> rfl
  have hpair := weakHessianOperator_apply_lowerStrong_test s K (canonicalHessianKernel c y A)
    (canonicalKernel_continuous_of_plane hr (planeInputs_continuous_of_smooth_direction hr hy ha hs hw))
    hK (v-u) (b-a) hrep w hw
  rw [map_sub] at hpair
  have hd := weakVariation_hasDerivAt_auxiliary hr hy ha hs hw
  rw [← hpair] at hd
  have hshift : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have hs' := hd.comp_of_eq t hshift (sub_self t).symm
  rw [mul_one] at hs'
  have heq (s : ℝ) : A + (s-t) • (b-a) = (1-s) • a + s • b := by
    simp only [A, smul_sub, sub_smul, one_smul]
    abel
  have hfEq : (fun s : ℝ => weakVariation c y (A + (s-t) • (b-a)) (testAux w)) =
      (fun s => weakVariation c y ((1-s) • a + s • b) (testAux w)) :=
    funext fun s => congrArg (fun B => weakVariation c y B (testAux w)) (heq s)
  change HasDerivAt (fun s : ℝ => weakVariation c y (A + (s-t) • (b-a)) (testAux w)) _ t at hs'
  rw [hfEq] at hs'
  have hsub := hs'.sub ((hasDerivAt_id' t).mul_const ⟪T Δ, includeWeakAux w⟫_ℝ)
  simp only [one_mul] at hsub
  refine ⟨⟪weakHessianOperator K Δ, includeWeakAux w⟫_ℝ - ⟪T Δ, includeWeakAux w⟫_ℝ,
    ?_, hsub.hasDerivWithinAt⟩
  rw [← inner_sub_left, ← sub_apply]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((weakHessianOperator K - T).le_opNorm Δ).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg Δ))) (norm_nonneg _))

private theorem lowerWeakVariation_sub_multiplier {s : ℕ} {c : Constants} {y : Amp} {a d : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hd : ∀ f ∈ auxFields d, ContDiff ℝ 2 f)
    (hm : ∀ x, IsMultiplierJet (auxiliaryJetAt d x))
    (K : WeakHessianCoefficients)
    (hK : ∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y a i j)
    (u : AuxiliarySlot → ScalarCompletion (s+1+2)) (hu : ∀ q x, dirichletValue (s+1) (u q) x = auxiliarySlot d q x)
    (v : TestAux) (hv : compactAux v) :
    weakVariation c y (a + d) (testAux v) - weakVariation c y a (testAux v) =
      ⟪weakHessianOperator K (lowerAuxiliaryForget s u), includeWeakAux v⟫_ℝ := by
  rw [weakHessianOperator_apply_lowerStrong_test s K _ (canonicalKernel_continuous_of_plane hr
    (planeInputs_continuous_of_smooth_direction hr hy ha hd hv)) hK u d hu v hv]
  exact weakVariation_sub_eq_multiplier_hessian hr hy ha hd hm hv

private theorem lowerWeakAuxiliary_split_norm {s : ℕ}
    {u z v : AuxiliarySlot → ScalarCompletion (s+1+2)}
    (hz : ∀ q, z q = if q.1 then u q else v q) :
    ‖lowerAuxiliaryForget s (z-u)‖ ≤ ‖lowerAuxiliaryForget s (v-u)‖ ∧
      ‖lowerAuxiliaryForget s (v-z)‖ ≤ ‖lowerAuxiliaryForget s (v-u)‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have coord (q : AuxiliarySlot) (x y : AuxiliarySlot → ScalarCompletion (s+1+2)) :
      (lowerAuxiliaryForget s (x-y)) q = dirichletForget (Nat.zero_le (s+1+2)) (x q-y q) := rfl
  constructor <;> apply Real.sqrt_le_sqrt <;> apply Finset.sum_le_sum <;> intro q _
  · rw [coord, coord, hz]
    split
    · rw [sub_self,map_zero,norm_zero,zero_pow (by decide)]
      exact sq_nonneg _
    · exact le_rfl
  · rw [coord, coord, hz]
    split
    · exact le_rfl
    · rw [sub_self,map_zero,norm_zero,zero_pow (by decide)]
      exact sq_nonneg _

/-- Compare weak-critical endpoints using the physical Hessian
only along the segment with the first endpoint's lapse and shift.
The change from the frozen second endpoint to its actual multipliers
has exactly the frozen Hessian. -/
theorem lower_weak_auxiliary_eq_of_frozenPrimal_kernelBound {s : ℕ}
    {c : Constants} {y : Amp} {a b : Aux} (hy : SmoothEnergy y)
    (ha : Energy.RegularPoint c y a) (hb : Energy.RegularPoint c y b)
    (hA : ∀ w ∈ auxFields a, ContDiff ℝ 2 w) (hB : ∀ w ∈ auxFields b, ContDiff ℝ 2 w)
    (hZeroA : ∀ w : TestAux, compactAux w → weakVariation c y a (testAux w) = 0)
    (hZeroB : ∀ w : TestAux, compactAux w → weakVariation c y b (testAux w) = 0)
    (u v : AuxiliarySlot → ScalarCompletion (s+1+2))
    (hu : ∀ q x, dirichletValue (s+1) (u q) x = auxiliarySlot a q x)
    (hv : ∀ q x, dirichletValue (s+1) (v q) x = auxiliarySlot b q x)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (L : WeakHessianCoefficients) (B : AuxiliaryKernel)
    (hT : T.toContinuousLinearMap = weakHessianOperator L)
    (hL : ∀ i j, L.kernel i j =ᵐ[volume] B i j)
    {C ε : ℝ} (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hSmall : C * (2 * (((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε)) < 1)
    (hsegment : ∀ θ ∈ Icc (0 : ℝ) 1, let A := (1-θ) • a + θ • freezeAuxiliaryMultipliers a b
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y A i j) ∧
        AuxiliaryKernelBound (canonicalHessianKernel c y A - B) ε) : a = b := by
  let f := freezeAuxiliaryMultipliers a b
  let z (q : AuxiliarySlot) := if q.1 then u q else v q
  let Δp := lowerAuxiliaryForget s (z-u)
  let Δm := lowerAuxiliaryForget s (v-z)
  let Δ := lowerAuxiliaryForget s (v-u)
  let e := ((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε
  have he : 0 ≤ e := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hε
  have hΔ : Δp + Δm = Δ := by
    dsimp only [Δp,Δm,Δ]
    rw [← map_add]
    congr 1
    abel
  have hsplit : ‖Δp‖ ≤ ‖Δ‖ ∧ ‖Δm‖ ≤ ‖Δ‖ := lowerWeakAuxiliary_split_norm (fun _ => rfl)
  have hz (q : AuxiliarySlot) (x : Space3) : dirichletValue (s+1) (z q) x = auxiliarySlot f q x := by
    change _ = auxiliarySlot (freezeAuxiliaryMultipliers a b) q x
    rw [freezeAuxiliaryMultipliers_slot]
    rcases q with ⟨(_ | _), k⟩ <;> simp only [z, Bool.false_eq_true, ite_false, ite_true, hu, hv]
  obtain ⟨hf,hfs⟩ := freezeAuxiliaryMultipliers_two hy ha hb hA hB
  have hsSub {g k : Aux} (hg : ∀ w ∈ auxFields g, ContDiff ℝ 2 w)
      (hk : ∀ w ∈ auxFields k, ContDiff ℝ 2 w) :
      ∀ w ∈ auxFields (g-k), ContDiff ℝ 2 w := by
    intro w hw
    rw [show g-k = (1 : ℝ) • g + (-1 : ℝ) • k by simp [sub_eq_add_neg]] at hw
    exact auxFields_two_combination hg hk 1 (-1) w hw
  have hsec : ControlsStationarySecant c y a f T.toContinuousLinearMap Δp e := by
    dsimp only [Δp]
    rw [map_sub]
    refine lowerControlsStationarySecant hy _ _ u z hu hz
      (hsSub hfs hA) (fun θ hθ => ?_)
    obtain ⟨hr, hA⟩ := freezeAuxiliaryMultipliers_segment_two hy ha hb hA hB hθ
    obtain ⟨K,hK,hb⟩ := hsegment θ hθ
    refine ⟨hr,hA,K,hK,?_⟩
    rw [hT]
    exact weakHessianOperator_sub_le_of_kernelBound K L hε hK hL hb
  have hm (x : Space3) : IsMultiplierJet (auxiliaryJetAt (b-f) x) := by
    intro k
    have hslot : auxiliarySlot (b-f) (false,k) = 0 := by
      cases k <;> exact sub_self _
    exact ⟨by change auxiliarySlot (b-f) (false,k) x = _; rw [hslot]; rfl,
      fun i => by change partialD (auxiliarySlot (b-f) (false,k)) i x = _; rw [hslot,partialD_zero]; rfl⟩
  have hrep (q : AuxiliarySlot) (x : Space3) :
      dirichletValue (s+1) ((v-z) q) x = auxiliarySlot (b-f) q x := by
    simp only [Pi.sub_apply, map_sub, BoundedContinuousFunction.sub_apply, hv, hz]
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
  obtain ⟨K,hK,hKernel⟩ := hsegment 1 (right_mem_Icc.mpr zero_le_one)
  simp only [sub_self, zero_smul, one_smul, zero_add] at hK hKernel
  have hOp : ‖weakHessianOperator K - T.toContinuousLinearMap‖ ≤ e := by
    rw [hT]
    exact weakHessianOperator_sub_le_of_kernelBound K L hε hK hL hKernel
  have ht (w : compactAuxSubmodule) : ‖⟪T Δ, includeCompactWeak w⟫_ℝ‖ ≤
      (2*e) * ‖Δ‖ * ‖includeCompactWeak w‖ := by
    let W := includeWeakAux w.val
    have hp := secant_remainder_le hsec w.val w.property
    have hjump := lowerWeakVariation_sub_multiplier hf hy
      hfs (hsSub hB hfs)
      hm K hK (v-z) hrep w.val w.property
    rw [add_sub_cancel] at hjump
    have hmp : ‖weakVariation c y b (testAux w.val) - weakVariation c y f (testAux w.val) -
        ⟪T Δm, W⟫_ℝ‖ ≤ e * ‖Δm‖ * ‖W‖ := by
      rw [hjump]
      change ‖⟪weakHessianOperator K Δm, W⟫_ℝ - ⟪T Δm, W⟫_ℝ‖ ≤ _
      rw [← inner_sub_left, ← ContinuousLinearEquiv.coe_coe, ← sub_apply]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((weakHessianOperator K - T.toContinuousLinearMap).le_opNorm Δm).trans
          (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (norm_nonneg _))
    let p := weakVariation c y f (testAux w.val) - weakVariation c y a (testAux w.val) - ⟪T Δp, W⟫_ℝ
    let m := weakVariation c y b (testAux w.val) - weakVariation c y f (testAux w.val) - ⟪T Δm, W⟫_ℝ
    have hcancel : p + m = -⟪T Δ, W⟫_ℝ := by
      simp only [p,m,hZeroA w.val w.property,
        hZeroB w.val w.property, ← hΔ, map_add, inner_add_left]
      ring
    change ‖⟪T Δ, W⟫_ℝ‖ ≤ (2*e) * ‖Δ‖ * ‖W‖
    rw [← norm_neg, ← hcancel]
    calc
      ‖p + m‖ ≤ ‖p‖ + ‖m‖ := norm_add_le _ _
      _ ≤ e * ‖Δp‖ * ‖W‖ + e * ‖Δm‖ * ‖W‖ := add_le_add hp hmp
      _ ≤ e * ‖Δ‖ * ‖W‖ + e * ‖Δ‖ * ‖W‖ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsplit.1 he) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsplit.2 he) (norm_nonneg _))
      _ = (2*e) * ‖Δ‖ * ‖W‖ := by ring
  have hzero : Δ = 0 := by
    rcases norm_le_of_dense_unit_tests includeCompactWeak dense_includeCompactWeak ht with h | h
    · have hΔ' := (hInv (T Δ)).trans (mul_le_mul_of_nonneg_left h hC)
      rw [T.symm_apply_apply, ← mul_assoc] at hΔ'
      by_contra hn
      exact (not_le_of_gt hSmall) (le_of_mul_le_mul_right (by simpa only [one_mul] using hΔ')
        (norm_pos_iff.mpr hn))
    · exact T.injective (h.trans T.map_zero.symm)
  dsimp only [Δ] at hzero
  rw [map_sub] at hzero
  have huv : v = u := lowerAuxiliaryForget_injective s (sub_eq_zero.mp hzero)
  have hs (q : AuxiliarySlot) : auxiliarySlot a q = auxiliarySlot b q := by
    funext x
    exact (hu q x).symm.trans (huv ▸ hv q x)
  exact Prod.ext (Prod.ext (hs (false, none)) (funext fun k => hs (false, some k)))
    (Prod.ext (hs (true, none)) (funext fun k => hs (true, some k)))


end QG.Scalar.Geometry.Dirichlet
