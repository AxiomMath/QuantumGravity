import QG.Scalar.Fields.Transfers.MovingHardSpectatorMixedPhase

/-! The signed separated product on the original mixed active list.
Only participating hard legs share the compensation for hard spectators. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.LogMass

open private hardSpectatorTransferMeasure hardSpectatorSignedDensity hardSpectatorSignedDensity_mass
  hardSpectatorAllTransfer hardSpectatorAllTransfer_measurable hardSpectatorListDensity_integrable
  hardSpectatorAllTransfer_support from QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct

variable {a l : ℕ}

/-- The prescribed opposite shift divided over the actual participating
hard slots. A participating soft slot receives no shift. -/
def hardMixedActiveDisplacement (H : Finset (Fin (a+1))) (q : Shell l) : Shell (a+1) :=
  fun i => if i ∈ H then -(H.card : ℝ)⁻¹ • ∑ j, q j else 0

def hardMixedDisplacement (H : Finset (Fin (a+1))) (q : Shell l) : Shell ((a+1)+l) :=
  Fin.append (hardMixedActiveDisplacement H q) q

private theorem hardMixedActiveDisplacement_sum (H : Finset (Fin (a+1))) (hH : H.Nonempty)
    (q : Shell l) : ∑ i, hardMixedActiveDisplacement H q i = - ∑ j, q j := by
  have hcard : (H.card : ℝ) ≠ 0 := by exact_mod_cast hH.card_ne_zero
  classical
  simp only [hardMixedActiveDisplacement, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [mul_neg, mul_inv_cancel₀ hcard, neg_smul, one_smul]

/-- The soft momenta are unchanged and the total hard transfer balances
exactly, even on a mixed active list. -/
theorem hardMixedDisplacement_sum (H : Finset (Fin (a+1))) (hH : H.Nonempty) (q : Shell l) :
    ∑ i, hardMixedDisplacement H q i = 0 := by
  rw [hardMixedDisplacement, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hardMixedActiveDisplacement_sum H hH, neg_add_cancel]

theorem hardMixedShift_momentum (h : ℝ) (H : Finset (Fin (a+1))) (hH : H.Nonempty)
    (q : Shell l) (p : Modes ((a+1)+l)) :
    (freeTotal h (hardMixedShift (hardMixedDisplacement H q) p).1).2 = (freeTotal h p.1).2 := by
  simp only [freeTotal_space, ← Finset.smul_sum, hardMixedShift, Pi.add_apply,
    Finset.sum_add_distrib, hardMixedDisplacement_sum H hH, add_zero]

theorem hardMixedShift_soft (H : Finset (Fin (a+1))) (q : Shell l)
    (p : Modes ((a+1)+l)) {i : Fin (a+1)} (hi : i ∉ H) :
    (hardMixedShift (hardMixedDisplacement H q) p).1 (Fin.castAdd l i) = p.1 (Fin.castAdd l i) := by
  simp [hardMixedShift, hardMixedDisplacement, hardMixedActiveDisplacement, hi]

private theorem hardMixedDisplacement_continuous (H : Finset (Fin (a+1))) :
    Continuous (hardMixedDisplacement (l := l) H) := by
  apply continuous_pi
  intro i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (a+1) ⊕ Fin l ≃ Fin ((a+1)+l)).surjective i
  cases i with
  | inl i =>
    simp only [finSumFinEquiv_apply_left, hardMixedDisplacement, Fin.append_left,
      hardMixedActiveDisplacement]
    by_cases hi : i ∈ H
    · simp only [ite_eq_left hi]
      have hsum : Continuous (fun q : Shell l => ∑ j, q j) :=
        continuous_finsetSum Finset.univ fun (j : Fin l) _ => continuous_apply j
      have hc : Continuous (fun _ : Shell l => -(H.card : ℝ)⁻¹) := continuous_const
      exact hc.smul hsum
    · simp only [ite_eq_right hi]
      exact continuous_const
  | inr i =>
    simp only [finSumFinEquiv_apply_right, hardMixedDisplacement, Fin.append_right]
    exact continuous_apply i

private theorem continuous_hardMixedTranslate {j : ℕ} (u : Lp ℂ 2 (dm j)) :
    Continuous (fun δ : Shell j => hardMixedTranslate δ u) := by
  have : BorelSpace Component := DiscreteMeasurableSpace.toBorelSpace
  have : IsLocallyFiniteMeasure (dm j) := by
    unfold dm
    infer_instance
  have : DiscreteTopology Component := inferInstance
  have : (dm j).Regular := by
    apply Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure
  let f (δ : Shell j) : C(Modes j, Modes j) :=
    ⟨hardMixedShift δ, (continuous_fst.add continuous_const).prodMk continuous_snd⟩
  have hf : Continuous f :=
    ContinuousMap.continuous_of_continuous_uncurry (f := f)
      ((continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd)
  exact continuous_const.compMeasurePreservingLp hf hardMixedShift_preserving (by norm_num)

local notation "μ[" l "]" => (Measure.pi fun _ : Fin l => hardSpectatorTransferMeasure)
local notation "w[" r "," q "]" => (∏ j, hardSpectatorSignedDensity r (q j))

private def hardMixedTransfer (H : Finset (Fin (a+1))) (r : ℝ) (q : Shell l) :
    Shell ((a+1)+l) := hardMixedDisplacement H (hardSpectatorAllTransfer r q)

private theorem hardMixedAverage_integrable (H : Finset (Fin (a+1))) (r : ℝ)
    (u : HardSpectatorL2 a l) :
    Integrable (fun q : Shell l => w[r,q] • hardMixedTranslate (hardMixedTransfer H r q) u) μ[l] := by
  let hw := hardSpectatorListDensity_integrable l r
  refine Integrable.mono' (hw.norm.mul_const ‖u‖) (hw.aestronglyMeasurable.smul ?_) ?_
  · apply (continuous_hardMixedTranslate u).comp_aestronglyMeasurable
    exact (((hardMixedDisplacement_continuous H).measurable.comp
      (hardSpectatorAllTransfer_measurable r))).aestronglyMeasurable
  · exact Eventually.of_forall fun q => by rw [norm_smul, LinearIsometry.norm_map]

/-- Apply the full signed product with its spectator atoms, sharing the
opposite transfer only over the chosen hard slots. -/
def hardMixedSeparatedProduct (H : Finset (Fin (a+1))) (r : ℝ) :
    HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l :=
  let T : HardSpectatorL2 a l →ₗ[ℂ] HardSpectatorL2 a l :=
    { toFun := fun u => ∫ q : Shell l, w[r,q] • hardMixedTranslate (hardMixedTransfer H r q) u ∂μ[l]
      map_add' := fun u v => by
        simp only [map_add, smul_add]
        exact integral_add (hardMixedAverage_integrable H r u) (hardMixedAverage_integrable H r v)
      map_smul' := fun z u => by
        simp only [map_smul, RingHom.id_apply, smul_comm (w[r,(_ : Shell l)]) z]
        exact integral_smul z _ }
  T.mkContinuous (∫ q : Shell l, ‖w[r,q]‖ ∂μ[l]) fun u => by
    change ‖∫ q : Shell l, w[r,q] • hardMixedTranslate (hardMixedTransfer H r q) u ∂μ[l]‖ ≤ _
    calc
      _ ≤ ∫ q : Shell l, ‖w[r,q] • hardMixedTranslate (hardMixedTransfer H r q) u‖ ∂μ[l] :=
        norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const]

theorem hardMixedSeparatedProduct_apply (H : Finset (Fin (a+1))) (r : ℝ)
    (u : HardSpectatorL2 a l) :
    hardMixedSeparatedProduct H r u =
      ∫ q : Shell l, w[r,q] • hardMixedTranslate (hardMixedTransfer H r q) u ∂μ[l] := rfl

/-- The full variation price is unchanged by including soft slots in the
same Cartesian carrier. -/
theorem hardMixedSeparatedProduct_norm (H : Finset (Fin (a+1))) (r : ℝ) :
    ‖hardMixedSeparatedProduct (l := l) H r‖ ≤ (1 + ∫ q, ‖hardSpectatorAngularEta q‖)^l := by
  have hTv : ‖hardMixedSeparatedProduct (l := l) H r‖ ≤ ∫ q : Shell l, ‖w[r,q]‖ ∂μ[l] := by
    apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _ => norm_nonneg _))
    intro u
    rw [hardMixedSeparatedProduct_apply]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const]
  refine hTv.trans ?_
  simp_rw [Complex.norm_prod]
  rw [integral_fintype_prod_eq_pow (ι := Fin l) (μ := hardSpectatorTransferMeasure)
    (fun q => ‖hardSpectatorSignedDensity r q‖), Fintype.card_fin, hardSpectatorSignedDensity_mass]
  apply pow_le_pow_left₀
  · have h : 0 ≤ ∫ q : Space3, ‖hardSpectatorDensity r q‖ :=
      integral_nonneg fun q => norm_nonneg (hardSpectatorDensity r q)
    linarith
  · linarith [hardSpectatorDensity_normIntegral r]

variable {m n : ℕ} {R C : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}

/-- The signed sum of all hard spectator transfers preserves both free
limits of the compact row with participating soft and hard legs. -/
theorem hardMixedCartesianRow_separated_decay (c : Constants) (hE : Measurable E)
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (r : ℝ) (ϑ : Cutoff) (H : Finset (Fin (n+2))) (u : HardSpectatorL2 (n+1) l) :
    Tendsto (fun t => hardSpectatorCartesianRow c hE hR hmK hC hK
      (hardMixedSeparatedProduct H r (hardSpectatorOriginalFree c ((n+2)+l) t u)))
      (cocompact ℝ) (𝓝 0) := by
  let A := hardSpectatorCartesianRow c hE hR hmK hC hK
  let U t := hardSpectatorOriginalFree c ((n+2)+l) t u
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  change Tendsto (fun t => A (hardMixedSeparatedProduct H r (U t))) _ _
  simp only [hardMixedSeparatedProduct_apply]
  simp_rw [← A.integral_comp_comm (hardMixedAverage_integrable H r (U _)), map_smul]
  conv_rhs => rw [← integral_zero (Shell l) (HardSpectatorL2 m l) (μ := μ[l])]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖w[r,q]‖ * (‖A‖ * ‖u‖)) ?_ ?_
    ((hardSpectatorListDensity_integrable l r).norm.mul_const _) ?_
  · exact Eventually.of_forall fun t =>
      (A.continuous.comp_aestronglyMeasurable (hardMixedAverage_integrable H r (U t)).aestronglyMeasurable).congr
        (Eventually.of_forall fun _ => map_smul _ _ _)
  · exact Eventually.of_forall fun t => Eventually.of_forall fun q => by
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans_eq _) (norm_nonneg _)
      rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  · refine Eventually.of_forall fun q => ?_
    let z := hardSpectatorAllTransfer r q
    let p := hardMixedActiveDisplacement H z
    have hp : Fin.snoc (Fin.snoc (fun i : Fin n => p i.castSucc.castSucc)
        (p (Fin.last n).castSucc)) (p (Fin.last (n+1))) = p := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
    have h := hardMixedCartesianRow_shifted_decay c hE hR hmK hC hK ϑ
      (fun i : Fin n => p i.castSucc.castSucc) (p (Fin.last n).castSucc) (p (Fin.last (n+1))) z u
    rw [hp] at h
    simpa only [A, U, p, z, hardMixedTransfer, hardMixedDisplacement, smul_zero] using h.const_smul w[r,q]

end QG.Scalar.Fields
