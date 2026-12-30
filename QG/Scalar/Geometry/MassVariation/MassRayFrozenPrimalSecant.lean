import QG.Scalar.Geometry.MassVariation.MassRayWeakMultiplier
import QG.Scalar.Geometry.MassVariation.MassRaySelectedSecant

/-! Compare two stationary fields through a segment with fixed lapse
and shift, followed by the exact affine change of those multipliers. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical
open QG.Canonical.Energy (potentials position_smooth velocity_smooth tensor_fields_symm)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

@[reducible] private local instance primalSecantNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance primalSecantInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private compactAuxSubmodule includeCompactWeak dense_includeCompactWeak from
  QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private norm_le_of_dense_unit_tests from QG.Scalar.Geometry.MassVariation.MassRayWeakUniqueness
open private auxiliarySlot_linComb from QG.Scalar.Geometry.MassVariation.MassRaySelectedSecant

/-- Use the multipliers of the first field and the potentials of the second. -/
def freezeAuxiliaryMultipliers (a b : Aux) : Aux := (b.1, a.2)

theorem freezeAuxiliaryMultipliers_slot (a b : Aux) (q : AuxiliarySlot) :
    auxiliarySlot (freezeAuxiliaryMultipliers a b) q =
      if q.1 then auxiliarySlot a q else auxiliarySlot b q := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

open private regularPoint_of_smooth_fields from QG.Canonical.RegularPoint

private theorem freezeAuxiliaryMultipliers_regular {c : Constants} {y : Amp} {a b : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) (hb : Energy.Stationary c y 0 b) :
    let f := freezeAuxiliaryMultipliers a b
    Energy.RegularPoint c y f ∧ ∀ v ∈ auxFields f, ∀ n : ℕ, ContDiff ℝ n v := by
  intro f
  have hs : ∀ v ∈ auxFields f, ∀ n : ℕ, ContDiff ℝ n v := by
    intro v hv n
    obtain ⟨⟨β,k⟩,rfl⟩ := mem_auxFields_iff.mp hv
    rcases β with (_ | _)
    · simpa only [f, freezeAuxiliaryMultipliers_slot, Bool.false_eq_true, ite_false] using
        (hb.regular _ (auxiliarySlot_mem b (false,k))).1 n
    · simpa only [f, freezeAuxiliaryMultipliers_slot, ite_true] using
        (ha.regular _ (auxiliarySlot_mem a (true,k))).1 n
  exact ⟨regularPoint_of_smooth_fields hy hs (fun x => ⟨(hb.margins x).1,(ha.margins x).2.1⟩),hs⟩

private theorem regularPoint_of_auxiliary_two {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hm : ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x) :
    Energy.RegularPoint c y a := by
  have hu : ContDiff ℝ 2 a.1.1 := ha _ (auxiliarySlot_mem a (false,none))
  refine
    { metric := ?_
      positive := fun x => (hm x).1
      momentum := ?_
      symmetric := ?_
      u := hu
      n := (ha _ (auxiliarySlot_mem a (true,none))).of_le (by decide)
      lapse := fun x => (hm x).2
      v := fun i => (ha _ (auxiliarySlot_mem a (true,some i))).of_le (by decide) }
  · intro i j
    simp only [Fields.metric, Energy.data, potentials, Matrix.of_apply]
    exact ((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (position_smooth hy (tt i j)))
  · intro i j
    have hD (k l : Axis) : ContDiff ℝ 1 (partialD (a.1.2 k) l) :=
      partialD_smooth (ha _ (auxiliarySlot_mem a (false,some k))) l
    simp only [Fields.momentum, Energy.data, potentials, Matrix.of_apply]
    have hvelocity := (velocity_smooth hy (tt i j)).div_const c.kappa
    exact ((hvelocity.add (hD j i)).add (hD i j)).sub
      (contDiff_const.mul (ContDiff.sum fun k _ => hD k k))
  · intro x
    apply Matrix.IsSymm.ext
    intro i j
    simp only [Fields.momentum, Energy.data, potentials, Matrix.of_apply]
    rw [(tensor_fields_symm hy j i).2, show kr j i = kr i j by simp only [kr, eq_comm]]
    ring

private theorem auxFields_two_combination {a b : Aux}
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hb : ∀ f ∈ auxFields b, ContDiff ℝ 2 f)
    (s t : ℝ) : ∀ f ∈ auxFields (s • a + t • b), ContDiff ℝ 2 f := by
  intro f hf
  obtain ⟨q,rfl⟩ := mem_auxFields_iff.mp hf
  rw [auxiliarySlot_linComb]
  exact ((ha _ (auxiliarySlot_mem a q)).const_smul s).add
    ((hb _ (auxiliarySlot_mem b q)).const_smul t)

private theorem freezeAuxiliaryMultipliers_two {c : Constants} {y : Amp} {a b : Aux}
    (hy : SmoothEnergy y) (ha : Energy.RegularPoint c y a) (hb : Energy.RegularPoint c y b)
    (hA : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hB : ∀ f ∈ auxFields b, ContDiff ℝ 2 f) :
    let f := freezeAuxiliaryMultipliers a b
    Energy.RegularPoint c y f ∧ ∀ v ∈ auxFields f, ContDiff ℝ 2 v := by
  intro f
  have hs : ∀ v ∈ auxFields f, ContDiff ℝ 2 v := by
    intro v hv
    obtain ⟨⟨β,k⟩,rfl⟩ := mem_auxFields_iff.mp hv
    rcases β with (_ | _)
    · simpa only [f, freezeAuxiliaryMultipliers_slot, Bool.false_eq_true, ite_false] using
        hB _ (auxiliarySlot_mem b (false,k))
    · simpa only [f, freezeAuxiliaryMultipliers_slot, ite_true] using hA _ (auxiliarySlot_mem a (true,k))
  exact ⟨regularPoint_of_auxiliary_two hy hs (fun x => ⟨hb.positive x,ha.lapse x⟩),hs⟩

private theorem freezeAuxiliaryMultipliers_segment_two
    {c : Constants} {y : Amp} {a b : Aux} (hy : SmoothEnergy y)
    (ha : Energy.RegularPoint c y a) (hb : Energy.RegularPoint c y b)
    (hA : ∀ v ∈ auxFields a, ContDiff ℝ 2 v) (hB : ∀ v ∈ auxFields b, ContDiff ℝ 2 v)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let e := (1-θ) • a + θ • freezeAuxiliaryMultipliers a b
    Energy.RegularPoint c y e ∧ ∀ v ∈ auxFields e, ContDiff ℝ 2 v := by
  intro e
  have hF := freezeAuxiliaryMultipliers_two hy ha hb hA hB
  have hs := auxFields_two_combination hA hF.2 (1-θ) θ
  refine ⟨regularPoint_of_auxiliary_two hy hs ?_,hs⟩
  intro x
  have hmetric : spatialMetric c y e x =
      (1-θ) • spatialMetric c y a x + θ • spatialMetric c y b x := by
    ext i j
    change (1 + ((1-θ) * a.1.1 x + θ * b.1.1 x)) * kr i j + c.kappa * position y (tt i j) x =
      (1-θ) * ((1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x) +
        θ * ((1 + b.1.1 x) * kr i j + c.kappa * position y (tt i j) x)
    ring
  have he : e.2.1 x = a.2.1 x := by
    change (1-θ) * a.2.1 x + θ * a.2.1 x = a.2.1 x
    ring
  refine ⟨?_, he ▸ ha.lapse x⟩
  rw [hmetric]
  rcases hθ.1.eq_or_lt with hz | ht
  · simp only [← hz, sub_zero, one_smul, zero_smul, add_zero]
    exact ha.positive x
  · exact Matrix.PosDef.posSemidef_add ((ha.positive x).posSemidef.smul (sub_nonneg.mpr hθ.2))
      ((hb.positive x).smul ht)

private theorem secant_remainder_le
    {c : Constants} {y : Amp} {a b : Aux} {T : WeakAuxiliary →L[ℝ] WeakAuxiliary}
    {Δ : WeakAuxiliary} {ε : ℝ}
    (hsec : ControlsStationarySecant c y a b T Δ ε)
    (v : TestAux) (hv : compactAux v) :
    ‖weakVariation c y b (testAux v) - weakVariation c y a (testAux v) -
      ⟪T Δ, includeWeakAux v⟫_ℝ‖ ≤ ε * ‖Δ‖ * ‖includeWeakAux v‖ := by
  let F (s : ℝ) := weakVariation c y ((1-s) • a + s • b) (testAux v) -
    s * ⟪T Δ, includeWeakAux v⟫_ℝ
  let D (s : ℝ) := if hs : s ∈ Icc (0 : ℝ) 1 then (hsec s hs v hv).choose else 0
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt F (D s) (Icc (0 : ℝ) 1) s := by
    simpa only [D, dite_eq_left hs, F] using (hsec s hs v hv).choose_spec.2
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖D s‖ ≤ ε * ‖Δ‖ * ‖includeWeakAux v‖ := by
    simpa only [D, dite_eq_left hs] using (hsec s hs v hv).choose_spec.1
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hbound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [F, sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero,
    zero_mul, one_mul, mul_one, norm_one, sub_right_comm] using h

private theorem weakAuxiliary_split_norm
    {u z v : AuxiliarySlot → ScalarCompletion 6}
    (hz : ∀ q, z q = if q.1 then u q else v q) :
    ‖strongAuxiliaryForget (z-u)‖ ≤ ‖strongAuxiliaryForget (v-u)‖ ∧
      ‖strongAuxiliaryForget (v-z)‖ ≤ ‖strongAuxiliaryForget (v-u)‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have coord (q : AuxiliarySlot) (x y : AuxiliarySlot → ScalarCompletion 6) :
      (strongAuxiliaryForget (x-y)) q = dirichletForget (by decide : 0 ≤ 6) (x q-y q) := rfl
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
theorem weak_auxiliary_eq_of_frozenPrimal_kernelBound
    {c : Constants} {y : Amp} {a b : Aux} (hy : SmoothEnergy y)
    (ha : Energy.RegularPoint c y a) (hb : Energy.RegularPoint c y b)
    (hA : ∀ w ∈ auxFields a, ContDiff ℝ 2 w) (hB : ∀ w ∈ auxFields b, ContDiff ℝ 2 w)
    (hZeroA : ∀ w : TestAux, compactAux w → weakVariation c y a (testAux w) = 0)
    (hZeroB : ∀ w : TestAux, compactAux w → weakVariation c y b (testAux w) = 0)
    (u v : AuxiliarySlot → ScalarCompletion 6)
    (hu : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x)
    (hv : ∀ q x, dirichletValue 4 (v q) x = auxiliarySlot b q x)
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
  let Δp := strongAuxiliaryForget (z-u)
  let Δm := strongAuxiliaryForget (v-z)
  let Δ := strongAuxiliaryForget (v-u)
  let e := ((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε
  have he : 0 ≤ e := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hε
  have hΔ : Δp + Δm = Δ := by
    dsimp only [Δp,Δm,Δ]
    rw [← map_add]
    congr 1
    abel
  have hsplit : ‖Δp‖ ≤ ‖Δ‖ ∧ ‖Δm‖ ≤ ‖Δ‖ := weakAuxiliary_split_norm (fun _ => rfl)
  have hz (q : AuxiliarySlot) (x : Space3) : dirichletValue 4 (z q) x = auxiliarySlot f q x := by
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
    rw [map_sub, strongAuxiliaryForget_apply, strongAuxiliaryForget_apply]
    refine controlsStationarySecant_of_hessianOperator hy _ _ u z hu hz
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
      dirichletValue 4 ((v-z) q) x = auxiliarySlot (b-f) q x := by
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
    have hjump := weakVariation_sub_eq_weakHessian_multiplier hf hy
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
  rw [map_sub,strongAuxiliaryForget_apply,strongAuxiliaryForget_apply] at hzero
  exact auxiliary_eq_of_weakAuxiliaryOfStrong_eq hu hv (sub_eq_zero.mp hzero).symm

/-- Stationary endpoints satisfy the compact weak equations in the
frozen-multiplier comparison. -/
theorem stationary_auxiliary_eq_of_frozenPrimal_kernelBound
    {c : Constants} {y : Amp} {a b : Aux} (hy : SmoothEnergy y)
    (ha : Energy.Stationary c y 0 a) (hb : Energy.Stationary c y 0 b)
    (u v : AuxiliarySlot → ScalarCompletion 6)
    (hu : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x)
    (hv : ∀ q x, dirichletValue 4 (v q) x = auxiliarySlot b q x)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (L : WeakHessianCoefficients) (B : AuxiliaryKernel)
    (hT : T.toContinuousLinearMap = weakHessianOperator L)
    (hL : ∀ i j, L.kernel i j =ᵐ[volume] B i j)
    {C ε : ℝ} (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hSmall : C * (2 * (((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε)) < 1)
    (hsegment : ∀ θ ∈ Icc (0 : ℝ) 1, let A := (1-θ) • a + θ • freezeAuxiliaryMultipliers a b
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y A i j) ∧
        AuxiliaryKernelBound (canonicalHessianKernel c y A - B) ε) : a = b :=
  weak_auxiliary_eq_of_frozenPrimal_kernelBound hy
    (Energy.regularPoint_of_stationary ha hy) (Energy.regularPoint_of_stationary hb hy)
    (fun v hv => (ha.regular v hv).1 2) (fun v hv => (hb.regular v hv).1 2)
    (stationary_compact_weak_zero ha hy) (stationary_compact_weak_zero hb hy)
    u v hu hv T L B hT hL hInv hC hε hSmall hsegment

end QG.Scalar.Geometry.Dirichlet
