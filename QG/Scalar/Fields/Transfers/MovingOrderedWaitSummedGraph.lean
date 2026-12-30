import QG.Scalar.Fields.Transfers.MovingOrderedWaitPower

/-! Bounded graph commutators of dyadic shell sums with unbounded norms. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson Removal QG.Spectral QG.Scalar.Scattering
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph

variable {H : Hilbert} {E X : Spectrum H} {T : ℕ → Op H} {a ζ : ℝ}

private theorem movingOrderedWait_boundedShellSum (E : Spectrum H) {a K : ℝ} (ha : 0 < a)
    (hK : 0 ≤ K) (B : ℕ → Op H)
    (hSupport : ∀ j, let P := E.P (trialShell a j); P*B j = B j ∧ B j*P = B j)
    (hB : ∀ j, ‖B j‖ ≤ K) :
    ∃ Q : Op H, ‖Q‖ ≤ 3*K ∧ ∀ v, HasSum (fun j => B j v) (Q v) := by
  have hOut (v : H.E) (j : ℕ) : E.P (trialShell a j) (B j v) = B j v :=
    DFunLike.congr_fun (hSupport j).1 v
  have hCol (v : H.E) (j : ℕ) : ‖B j v‖ ≤ K*‖E.P (trialShell a j) v‖ := by
    rw [← DFunLike.congr_fun (hSupport j).2 v]
    exact (B j).le_of_opNorm_le (hB j) _
  have hSq (v : H.E) (J : Finset ℕ) : ∑ j ∈ J, ‖B j v‖^2 ≤ 3*K^2*‖v‖^2 := by
    calc
      _ ≤ ∑ j ∈ J, (K*‖E.P (trialShell a j) v‖)^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hCol v j) 2
      _ = K^2 * ∑ j ∈ J, ‖E.P (trialShell a j) v‖^2 := by
        simp only [mul_pow,Finset.mul_sum]
      _ ≤ K^2*(3*‖v‖^2) := mul_le_mul_of_nonneg_left
        (sum_trialShell_projection_sq E ha J v) (sq_nonneg _)
      _ = _ := by ring
  have hSum (v : H.E) : Summable (fun j => B j v) :=
    summable_trialShell_output E ha _ (hOut v)
      (summable_of_sum_le (fun _ => sq_nonneg _) (hSq v))
  let L : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∑' j, B j v
      map_add' := fun v w => by
        simp only [map_add]
        exact (hSum v).tsum_add (hSum w)
      map_smul' := fun c v => by
        simp only [map_smul,RingHom.id_apply]
        exact (hSum v).tsum_const_smul c }
  have hL (v : H.E) : ‖L v‖ ≤ (3*K)*‖v‖ := by
    change ‖∑' j, B j v‖ ≤ _
    apply le_of_tendsto (hSum v).hasSum.norm
    refine Eventually.of_forall fun J => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have h := norm_sq_sum_trialShell_output E ha _ (hOut v) J
    nlinarith only [h,hSq v J]
  exact ⟨L.mkContinuous (3*K) hL,L.mkContinuous_norm_le (by positivity) hL,
    fun v => (hSum v).hasSum⟩

/-- A uniform bound on individual inverse-power commutators suffices to
propagate the higher graph for the full unbounded sum. Threefold
spectral overlap gives the rate, uniformly in the number of shells and
without a cutoff on spectators. -/
theorem movingOrderedWait_summed_graph (hE : E.nonnegative)
    (D : TrialShellBounds E T a ζ) (hX : X.operator = D.operator)
    {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K)
    (B : ℕ → Op H)
    (hB : ∀ j, T j * graphInverse E m = graphInverse E m * B j)
    (hNorm : ∀ j, ‖B j - T j‖ ≤ K) :
    ∀ t v z, Graph (E.power m) v z →
      E.graphBound m ((movingOrderedFreeGroup X).U t v) (Real.exp ((3*K)*|t|)*‖z‖) := by
  let G := graphInverse E
  have hGInj : Function.Injective (G m) := by
    intro v w h
    have hv := (graphInverse_iff hE m _ v).mpr (show G m v = _ from rfl)
    have hw := (graphInverse_iff hE m _ w).mpr (show G m v = _ from h)
    exact graphUnique hv hw
  have hGP (j : ℕ) : Commute (G m) (E.P (trialShell a j)) := by
    have hi₀ : MeasurableSet (trialShell a j) := measurableSet_Icc
    have hi := indBB hi₀
    ext v : 1
    change E.bounded (distinguishedGraphInverseSymbol m) (E.P (trialShell a j) v) =
      E.P (trialShell a j) (E.bounded (distinguishedGraphInverseSymbol m) v)
    rw [← boundedInd E hi₀, boundedMul E (distinguishedGraphInverseSymbol_borel m) hi,
      boundedMul E hi (distinguishedGraphInverseSymbol_borel m), mul_comm]
  have hSupport (j : ℕ) : let P := E.P (trialShell a j)
      P*(B j-T j) = B j-T j ∧ (B j-T j)*P = B j-T j := by
    let P := E.P (trialShell a j)
    have hi (S R : Op H) (h : G m*S = G m*R) : S = R := by
      ext1 v
      exact hGInj (DFunLike.congr_fun h v)
    have hL : P*B j = B j := hi _ _ (by
      rw [← mul_assoc,(hGP j).eq,mul_assoc,← hB j,← mul_assoc,(D.support j).1,hB j])
    have hR : B j*P = B j := hi _ _ (by
      rw [← mul_assoc,← hB j,mul_assoc,(hGP j).eq,← mul_assoc,(D.support j).2,hB j])
    exact ⟨by rw [mul_sub,hL,(D.support j).1],by rw [sub_mul,hR,(D.support j).2]⟩
  obtain ⟨Q,hQN,hQ⟩ := movingOrderedWait_boundedShellSum E D.scale_pos hK _ hSupport hNorm
  let L : H.E →ₗ[ℂ] E.operator.domain :=
    (G 1).toLinearMap.codRestrict _ fun v => by
      rw [← powerOneDomain]
      simpa only [G,ContinuousLinearMap.coe_coe,Nat.cast_one] using
        ((graphInverse_iff hE 1 _ v).mpr rfl).choose
  have hFree (v : H.E) : Graph E.operator (G 1 v) (v-G 1 v) := by
    apply (powerOne E _ _).mp
    rw [sub_add_cancel]
    simpa only [Nat.cast_one] using (graphInverse_iff hE 1 _ v).mpr rfl
  let R₀ := D.interaction.comp L
  have hR (v : H.E) : ‖R₀ v‖ ≤ (2*ζ)*‖v‖ := by
    have hn : ‖G 1 v‖ ≤ ‖v‖ := by
      have hn := (inversePowerAt hE (p := 1) zero_le_one).2
      exact ((G 1).le_of_opNorm_le (by simpa only [G,graphInverse,Nat.cast_one] using hn) v).trans_eq (one_mul _)
    calc
      _ ≤ ζ*‖v-G 1 v‖ := (trialShellSum_relative D.scale_pos D.price_nonneg E T
        D.support D.price (hFree v)).2
      _ ≤ ζ*(‖v‖+‖G 1 v‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) D.price_nonneg
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (add_le_add_right hn ‖v‖) D.price_nonneg
        simpa only [add_comm ‖G 1 v‖,← two_mul,← mul_assoc,mul_comm ζ 2] using h
  let V : Op H := 1 - G 1 + R₀.mkContinuous (2*ζ) hR
  have hV (v : H.E) : V v = v-G 1 v + ∑' j, T j (G 1 v) := rfl
  have hXG (v : H.E) : Graph X.operator (G 1 v) (V v) := by
    rw [hX]
    have huv : E.operator (L v) = v - G 1 v := (hFree v).choose_spec
    exact ⟨(L v).property, by rw [hV]; exact congrArg (· + ∑' j, T j (G 1 v)) huv⟩
  have hGG (v : H.E) : G 1 (G m v) = G m (G 1 v) := by
    simp only [G,← graphInverse_add hE,Nat.add_comm]
  have hComm (v : H.E) : V (G m v) - G m (V v) = G m (Q (G 1 v)) := by
    have hS₁ := (D.summable (L (G m v)))
    have hS₂ := (D.summable (L v))
    have hTsum : (∑' j, T j (G 1 (G m v))) - G m (∑' j, T j (G 1 v)) =
        G m (Q (G 1 v)) := by
      have hsum := hS₁.hasSum.sub (hS₂.hasSum.mapL (G m))
      have hQS := (hQ (G 1 v)).mapL (G m)
      have hEq (j : ℕ) : T j (G 1 (G m v)) - G m (T j (G 1 v)) =
          G m ((B j-T j) (G 1 v)) := by
        have hj : T j (G m (G 1 v)) = G m (B j (G 1 v)) :=
          DFunLike.congr_fun (hB j) (G 1 v)
        rw [hGG,hj,sub_apply,map_sub]
      exact (hsum.congr_fun (fun j => (hEq j).symm)).unique hQS
    rw [hV,hV,map_add,map_sub]
    calc
      _ = (∑' j, T j (G 1 (G m v))) - G m (∑' j, T j (G 1 v)) := by rw [hGG]; abel
      _ = _ := hTsum
  intro t v z hz
  rw [(graphInverse_iff hE m _ _).mp hz]
  obtain ⟨w,hw,hwB⟩ := propagate_inverse hE (movingOrderedFreeGroup_stone X)
    (movingOrderedFreeGroup X).add m hm V Q hXG hComm t z
  exact ⟨w,(graphInverse_iff hE m _ _).mpr hw,hwB.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hQN (abs_nonneg t))) (norm_nonneg _))⟩

end QG.Scalar.Fields
