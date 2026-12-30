import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeBudget
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Lower semicontinuity for the integrated primal cost on the original cutoff. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private re_inner_twice_le from QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
open private relativeReadSpace_iso from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport
open private commutant_adjoint generated_adjoint from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumTomita

variable {K : Hilbert}
set_option maxHeartbeats 1600000

private theorem areaTrial_bddAbove (M : Algebra K) {s : ℝ} (hs : 0 ≤ s) (b v o : K.E) :
    BddAbove ((fun X => areaColumnTrial s b v o X) '' {X : Op K | X.adjoint ∈ M}) := by
  refine ⟨‖b‖ ^ 2, ?_⟩
  rintro _ ⟨X,_,rfl⟩
  unfold areaColumnTrial
  linarith [re_inner_twice_le b (X v), mul_nonneg hs (sq_nonneg ‖X.adjoint o‖)]

private theorem areaTrial_nonempty {M : Algebra K} (hZero : 0 ∈ M)
    (s : ℝ) (b v o : K.E) :
    ((fun X => areaColumnTrial s b v o X) '' {X : Op K | X.adjoint ∈ M}).Nonempty :=
  ⟨_,⟨0,by simpa only [Set.mem_ofPred_eq, map_zero] using hZero,rfl⟩⟩

private theorem primal_ofReal_eq_iSup {M : Algebra K} (hZero : 0 ∈ M)
    {s : ℝ} (hs : 0 < s) (b v o : K.E) :
    ENNReal.ofReal (s * areaPrimalColumn M s b v o) =
      ⨆ X : {X : Op K | X.adjoint ∈ M}, ENNReal.ofReal (s * areaColumnTrial s b v o X.1) := by
  let F (X : {X : Op K | X.adjoint ∈ M}) := ENNReal.ofReal (s * areaColumnTrial s b v o X.1)
  have hUpper : (⨆ X, F X) ≤ ENNReal.ofReal (s * areaPrimalColumn M s b v o) := by
    apply iSup_le
    intro X
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_csSup (areaTrial_bddAbove M hs.le b v o) ⟨X,X.property,rfl⟩) hs.le)
  refine le_antisymm ?_ hUpper
  have hFin : (⨆ X, F X) ≠ ∞ := (hUpper.trans_lt ENNReal.ofReal_lt_top).ne
  apply (ENNReal.ofReal_le_iff_le_toReal hFin).mpr
  rw [mul_comm, ← le_div_iff₀ hs]
  apply csSup_le (areaTrial_nonempty hZero s b v o)
  rintro _ ⟨X,hX,rfl⟩
  apply (le_div_iff₀ hs).mpr
  rw [mul_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal hFin).mp (le_iSup F ⟨X,hX⟩)

private abbrev AreaCutoff := Ioc (0 : ℝ) 1

private def areaCutoffTrial (b v o : K.E) (X : Op K) (u : AreaCutoff) : ℝ≥0∞ :=
  ENNReal.ofReal ((u.val : ℝ)⁻¹ * areaColumnTrial (u.val : ℝ)⁻¹ b v o X)

private theorem areaCutoffTrial_continuous_cutoff (b v o : K.E) (X : Op K) :
    Continuous (areaCutoffTrial b v o X) := by
  have hi : Continuous fun u : AreaCutoff => (u.val : ℝ)⁻¹ :=
    continuous_subtype_val.inv₀ fun u => ne_of_gt u.property.1
  unfold areaCutoffTrial areaColumnTrial
  exact ENNReal.continuous_ofReal.comp (hi.mul
    (continuous_const.sub (hi.mul continuous_const)))

private theorem areaCutoffTrial_continuous_vector (b o : K.E) (X : Op K) (u : AreaCutoff) :
    Continuous fun v => areaCutoffTrial b v o X u := by
  unfold areaCutoffTrial areaColumnTrial
  apply ENNReal.continuous_ofReal.comp
  fun_prop

/-- A uniform bound on the primal costs of a norm-convergent sequence
passes to its limit on the same cutoff and trial algebra. -/
theorem areaPrimalColumn_cutoff_le_of_tendsto {M : Algebra K} (hZero : 0 ∈ M)
    (b o : K.E) {v : K.E} {vs : ℕ → K.E} (hv : Tendsto vs atTop (𝓝 v))
    (C : ℝ≥0∞)
    (hBound : ∀ n, (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
      (u⁻¹ * areaPrimalColumn M u⁻¹ b (vs n) o)) ≤ C) :
    (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u⁻¹ * areaPrimalColumn M u⁻¹ b v o)) ≤ C := by
  let μ : Measure AreaCutoff := volume.comap (fun u : AreaCutoff => (u : ℝ))
  let f (w : K.E) (u : AreaCutoff) :=
    ⨆ X : {X : Op K | X.adjoint ∈ M}, areaCutoffTrial b w o X.1 u
  have hf (w : K.E) : Measurable (f w) :=
    (lowerSemicontinuous_iSup fun X : {X : Op K | X.adjoint ∈ M} =>
      (areaCutoffTrial_continuous_cutoff b w o X.1).lowerSemicontinuous).measurable
  have hEq (w : K.E) :
      (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u⁻¹ * areaPrimalColumn M u⁻¹ b w o)) =
        ∫⁻ u, f w u ∂μ := by
    rw [← lintegral_subtype_comap measurableSet_Ioc]
    apply lintegral_congr
    intro u
    exact primal_ofReal_eq_iSup hZero (inv_pos.mpr u.property.1) b w o
  have hPoint (u : AreaCutoff) : f v u ≤ liminf (fun n => f (vs n) u) atTop := by
    apply iSup_le
    intro X
    have ht := ((areaCutoffTrial_continuous_vector b o X.1 u).tendsto v).comp hv
    rw [← ht.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      le_iSup (fun Y : {Y : Op K | Y.adjoint ∈ M} => areaCutoffTrial b (vs n) o Y.1 u) X)
  calc
    _ = ∫⁻ u, f v u ∂μ := hEq v
    _ ≤ ∫⁻ u, liminf (fun n => f (vs n) u) atTop ∂μ := lintegral_mono hPoint
    _ ≤ liminf (fun n => ∫⁻ u, f (vs n) u ∂μ) atTop :=
      lintegral_liminf_le (fun n => hf (vs n))
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
      rw [← hEq]
      exact hBound n)


private theorem relativeReadSpace_le_of_reads (M : Algebra K) (w : K.E)
    (P : Submodule ℂ K.E) (hP : IsClosed (P : Set K.E))
    (hReads : ∀ T : commutant M, (T.val.adjoint w) ∈ P) :
    relativeReadSpace M w ≤ P := by
  unfold relativeReadSpace
  rw [Finsupp.range_linearCombination]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
    rintro _ ⟨T,rfl⟩
    exact hReads T)) hP

/-- The equal commutant state provides a contraction inside the generated
algebra carrying the replacement vector to the original vector. -/
theorem generated_contraction_of_equal_commutant_state (G : Algebra K) {v η : K.E}
    (hEq : ∀ T ∈ commutant (generated G), ⟪v,T v⟫_ℂ = ⟪η,T η⟫_ℂ) :
    ∃ V : Op K, V ∈ generated G ∧ ‖V‖ ≤ 1 ∧ V η = v := by
  let : CompleteSpace K.E := K.complete
  let M := generated G
  let A := relativeReadSpace M η
  let B := relativeReadSpace M v
  have hAdj (U : Op K) (hU : U ∈ commutant M) : U.adjoint ∈ commutant M :=
    commutant_adjoint (fun _ hT => generated_adjoint hT) hU
  have hMul (U V : Op K) (hU : U ∈ commutant M) (hV : V ∈ commutant M) :
      U * V ∈ commutant M := fun T hT => (hU T hT).mul_left (hV T hT)
  have hA : IsClosed (A : Set K.E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace A := hA.completeSpace_coe
  obtain ⟨E,hE⟩ := relativeReadSpace_iso (M := M) (fun _ hT => generated_adjoint hT)
    (fun U hU => (hEq U hU).symm)
  let V : Op K := B.subtypeL.comp (E.toLinearIsometry.toContinuousLinearMap.comp A.orthogonalProjectionOnto)
  have hBound (x : K.E) : ‖V x‖ ≤ 1 * ‖x‖ := by
    change ‖E (A.orthogonalProjectionOnto x)‖ ≤ _
    rw [E.norm_map, one_mul]
    exact A.norm_orthogonalProjectionOnto_apply_le x
  have hCol (T : commutant M) : V (T.val.adjoint η) = T.val.adjoint v := by
    change ((E (A.orthogonalProjectionOnto (T.val.adjoint η))) : K.E) = _
    have hp : A.orthogonalProjectionOnto (T.val.adjoint η) = relativeReadCol M η T :=
      A.orthogonalProjectionOnto_mem_subspace_eq_self (relativeReadCol M η T)
    rw [hp,hE]
    rfl
  have hReorder (C : Op K) (T : commutant M) (w : K.E) :
      C (T.val.adjoint w) = (T.val * C.adjoint).adjoint w := by
    change (C * T.val.adjoint) w = _
    rw [show (T.val * C.adjoint).adjoint = C * T.val.adjoint from by
      change star (T.val * star C) = C * star T.val
      rw [star_mul, star_star]]
  have hPres (C : Op K) (hC : C ∈ commutant M) : A ≤ A.comap C.toLinearMap := by
    apply relativeReadSpace_le_of_reads M η _ (hA.preimage C.continuous)
    intro T
    change C (T.val.adjoint η) ∈ A
    rw [hReorder C T η]
    exact (relativeReadCol M η ⟨T.val * C.adjoint,hMul _ _ T.property (hAdj C hC)⟩).property
  have hInter (C : Op K) (hC : C ∈ commutant M) :
      ∀ x ∈ A, V (C x) = C (V x) := by
    let P := ((V.comp C) - (C.comp V)).ker
    have hP : A ≤ P := by
      apply relativeReadSpace_le_of_reads M η _ (ContinuousLinearMap.isClosed_ker _)
      intro T
      change V (C (T.val.adjoint η)) - C (V (T.val.adjoint η)) = 0
      rw [hCol T, hReorder C T η, hReorder C T v]
      have he := hCol ⟨T.val * C.adjoint,hMul _ _ T.property (hAdj C hC)⟩
      rw [he, sub_self]
    intro x hx
    exact sub_eq_zero.mp (hP hx)
  have hComm (C : Op K) (hC : C ∈ commutant M) : Commute V C := by
    apply ContinuousLinearMap.ext
    intro x
    have hProj : C (A.starProjection x) = A.starProjection (C x) := by
      symm
      apply A.eq_starProjection_of_mem_of_inner_eq_zero
      · exact hPres C hC (A.starProjection_apply_mem x)
      · intro y hy
        rw [← map_sub, ← C.adjoint_inner_right]
        exact A.starProjection_inner_eq_zero _ _ (hPres C.adjoint (hAdj C hC) hy)
    have hVP (z : K.E) : V (A.starProjection z) = V z := by
      change ((E (A.orthogonalProjectionOnto (A.orthogonalProjectionOnto z))) : K.E) = _
      rw [A.orthogonalProjectionOnto_mem_subspace_eq_self]
      rfl
    change V (C x) = C (V x)
    rw [← hVP (C x), ← hProj, hInter C hC _ (A.starProjection_apply_mem x), hVP]
  have hV : V ∈ generated G := by
    intro C hC
    exact hComm C fun T hT => (hT C hC).symm
  have hOne : (1 : Op K) ∈ commutant M := fun _ _ => Commute.one_left _
  refine ⟨V,hV,V.opNorm_le_bound zero_le_one hBound,?_⟩
  simpa only [ContinuousLinearMap.adjoint_one, one_apply_eq_self] using hCol ⟨1,hOne⟩

/-- The original vector's primal trials on a smaller algebra are bounded
by the representative's trials on the full generated algebra. -/
theorem areaPrimalColumn_le_of_equal_commutant_state (G N : Algebra K) (hZero : 0 ∈ N)
    (hN : N ⊆ generated G) {v η : K.E}
    (hEq : ∀ T ∈ commutant (generated G), ⟪v,T v⟫_ℂ = ⟪η,T η⟫_ℂ)
    {s : ℝ} (hs : 0 ≤ s) (b o : K.E) :
    areaPrimalColumn N s b v o ≤ areaPrimalColumn (generated G) s b η o := by
  obtain ⟨V,hV,hNorm,hVη⟩ := generated_contraction_of_equal_commutant_state G hEq
  apply csSup_le (areaTrial_nonempty hZero s b v o)
  rintro _ ⟨X,hX,rfl⟩
  have hAd : (X * V).adjoint = V.adjoint * X.adjoint := star_mul X V
  have hXV : (X * V).adjoint ∈ generated G := by
    rw [hAd]
    intro T hT
    exact ((generated_adjoint hV) T hT).mul_left (hN hX T hT)
  have hNorm' : ‖V.adjoint‖ ≤ 1 := (norm_star V).trans_le hNorm
  have hRead : ‖(X * V).adjoint o‖ ≤ ‖X.adjoint o‖ := by
    rw [hAd]
    change ‖V.adjoint (X.adjoint o)‖ ≤ _
    calc
      _ ≤ ‖V.adjoint‖ * ‖X.adjoint o‖ := V.adjoint.le_opNorm _
      _ ≤ 1 * ‖X.adjoint o‖ := mul_le_mul_of_nonneg_right hNorm' (norm_nonneg _)
      _ = _ := one_mul _
  have hValue : (X * V) η = X v := congrArg (fun w : K.E => X w) hVη
  have hle : areaColumnTrial s b v o X ≤ areaColumnTrial s b η o (X * V) := by
    unfold areaColumnTrial
    rw [hValue]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hRead 2) hs]
  exact hle.trans (le_csSup (areaTrial_bddAbove (generated G) hs b η o) ⟨X * V,hXV,rfl⟩)


/-- A commutant-state representative with uniformly bounded approximant
costs supplies the original vector's primal cost on the same cutoff. -/
theorem areaPrimalColumn_cutoff_le_of_equal_state_tendsto (G N : Algebra K)
    (hZero : 0 ∈ N) (hN : N ⊆ generated G) (b o : K.E) {v η : K.E}
    (hEq : ∀ T ∈ commutant (generated G), ⟪v,T v⟫_ℂ = ⟪η,T η⟫_ℂ)
    {ηs : ℕ → K.E} (hη : Tendsto ηs atTop (𝓝 η)) (C : ℝ≥0∞)
    (hBound : ∀ n, (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
      (u⁻¹ * areaPrimalColumn (generated G) u⁻¹ b (ηs n) o)) ≤ C) :
    (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u⁻¹ * areaPrimalColumn N u⁻¹ b v o)) ≤ C := by
  have hZeroM : 0 ∈ generated G := fun _ _ => Commute.zero_left _
  have hTransfer :
      (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u⁻¹ * areaPrimalColumn N u⁻¹ b v o)) ≤
        (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
          (u⁻¹ * areaPrimalColumn (generated G) u⁻¹ b η o)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu
    have hs := inv_nonneg.mpr hu.1.le
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (areaPrimalColumn_le_of_equal_commutant_state G N hZero hN
        hEq hs b o) hs)
  exact hTransfer.trans (areaPrimalColumn_cutoff_le_of_tendsto hZeroM b o hη C hBound)

end QG.Scalar.Laboratory.Enlargement
