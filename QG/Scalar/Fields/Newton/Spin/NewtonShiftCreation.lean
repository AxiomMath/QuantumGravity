import QG.Scalar.Fields.Newton.Spin.NewtonOneCreation
import QG.Scalar.Fields.Newton.Spin.NewtonCountWindow

/-! A count window on the input shifts by one on the active creation leg. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Scattering

set_option autoImplicit false

section FixedWindow

variable {H : Hilbert} {h : ℝ} (F : Fock H h) {V : Set Space3} (hV : MeasurableSet V)

private abbrev shiftProjection (z : ℕ × ℕ) := trialAnnularProjection F hV z.1 z.2

local notation "P" => shiftProjection F hV
local notation "G" => Lp (EuclideanSpace ℂ (Spins 1)) 2 (volume : Measure (Shell 1))

private theorem shift_coherent_count_bound {f : Amp} (hf : Amplitude f) (D : Finset (ℕ × ℕ)) :
    (∑ z ∈ D, (1+(z.1 : ℝ)) * ‖P z (F.expVec f)‖ ^ 2) ≤
      (1+‖newtonSpinProduct 1 (newton_indicator_amp hV hf)‖ ^ 2) * ‖F.expVec f‖ ^ 2 := by
  let u := F.expVec f
  let A := ‖newtonSpinProduct 1 (newton_indicator_amp hV hf)‖ ^ 2
  have hP (E : Finset (ℕ × ℕ)) : (∑ z ∈ E, ‖P z u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    have hs := (trialAnnularProjection_sq_summable F hV 0 u).sum_le_tsum E
      (fun _ _ => sq_nonneg _)
    simpa only [Nat.add_zero] using hs.trans (trialAnnularProjection_sq_tsum_le F hV 0 u)
  have hStep (s d : ℕ) :
      (1+(s : ℝ)) * ‖P (s+1,d) u‖ ^ 2 = A * ‖P (s,d) u‖ ^ 2 := by
    have ht := newton_one_creation_tensor_norm F hV s d (fun _ : Unit => f)
      (fun _ => hf) (fun _ => 1)
    have hs := congrArg (fun x : ℝ => x ^ 2) ht.symm
    simpa only [Fintype.sum_unique, one_smul, TensorProduct.norm_tmul, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1+(s : ℝ)), u, A] using hs
  let E := D.filter fun z => 0 < z.1
  let pred (z : ℕ × ℕ) := (z.1-1,z.2)
  have hPred : Set.InjOn pred (E : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp (show x ∈ E from hx)).2
    have hy' := (Finset.mem_filter.mp (show y ∈ E from hy)).2
    have hp : x.1-1 = y.1-1 := congrArg Prod.fst hxy
    have hd := congrArg Prod.snd hxy
    exact Prod.ext (by omega) hd
  have hCount : (∑ z ∈ D, (z.1 : ℝ) * ‖P z u‖ ^ 2) ≤ A * ‖u‖ ^ 2 := calc
    _ = ∑ z ∈ E, (z.1 : ℝ) * ‖P z u‖ ^ 2 := by
      rw [show E = D.filter (fun z => 0 < z.1) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : 0 < z.1
      · rw [ite_eq_left hz]
      · rw [ite_eq_right hz, show z.1 = 0 by omega, Nat.cast_zero, zero_mul]
    _ = ∑ z ∈ E.image pred, A * ‖P z u‖ ^ 2 := by
      rw [Finset.sum_image hPred]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz₀ := (Finset.mem_filter.mp (show z ∈ D.filter (fun z => 0 < z.1) from hz)).2
      have hz₁ : z.1-1+1 = z.1 := by omega
      have hCast : 1+((z.1-1 : ℕ) : ℝ) = (z.1 : ℝ) := by
        exact_mod_cast (show 1+(z.1-1) = z.1 by omega)
      have hs := hStep (z.1-1) z.2
      rw [hz₁, hCast] at hs
      exact hs
    _ ≤ A * ‖u‖ ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hP (E.image pred)) (sq_nonneg _)
  change (∑ z ∈ D, (1+(z.1 : ℝ)) * ‖P z u‖ ^ 2) ≤ (1+A) * ‖u‖ ^ 2
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  exact add_le_add (hP D) hCount

private theorem shift_finite_count_bound {ι : Type} [Fintype ι]
    (f : ι → Amp) (hf : ∀ i, Amplitude (f i)) (d : ι → ℂ) :
    ∃ M ≥ (0 : ℝ), ∀ D : Finset (ℕ × ℕ),
      (∑ z ∈ D, (1+(z.1 : ℝ)) * ‖P z (∑ i, d i • F.expVec (f i))‖ ^ 2) ≤ M := by
  let U (i : ι) := F.expVec (f i)
  let B (i : ι) := (1+‖newtonSpinProduct 1 (newton_indicator_amp hV (hf i))‖ ^ 2) * ‖U i‖ ^ 2
  let C := ∑ i, ‖d i‖ ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨C * (∑ i, B i), mul_nonneg hC (Finset.sum_nonneg fun i _ => by dsimp [B]; positivity), ?_⟩
  intro D
  have hTerm (z : ℕ × ℕ) : ‖P z (∑ i, d i • U i)‖ ^ 2 ≤ C * ∑ i, ‖P z (U i)‖ ^ 2 := by
    have hNorm : ‖P z (∑ i, d i • U i)‖ ≤ ∑ i, ‖d i‖ * ‖P z (U i)‖ := by
      simpa only [map_sum, map_smul, norm_smul] using
        norm_sum_le Finset.univ (fun i => d i • P z (U i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖d i‖) (fun i => ‖P z (U i)‖))
  calc
    _ ≤ ∑ z ∈ D, (1+(z.1 : ℝ)) * (C * ∑ i, ‖P z (U i)‖ ^ 2) := by
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hTerm z) (by positivity)
    _ = C * ∑ i, ∑ z ∈ D, (1+(z.1 : ℝ)) * ‖P z (U i)‖ ^ 2 := by
      simp only [mul_left_comm (1+(_ : ℝ)) C, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      shift_coherent_count_bound F hV (hf i) D) hC

private theorem shift_creation_difference (j : ℕ) (a r : ℝ) (l : ℕ)
    {u : H.E} {M : ℝ} (hM : ∀ D : Finset (ℕ × ℕ),
      (∑ z ∈ D, (1+(z.1 : ℝ)) * ‖P z u‖ ^ 2) ≤ M)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ)
    (g' : κ → Amp) (hg' : ∀ i, Amplitude (g' i)) (c' : κ → ℂ) :
    ‖(∑ i, c i • (⟪u, newtonCountWindow F hV j a r (l+1) (F.expVec (g i))⟫_ℂ •
      newtonSpinProduct 1 (newton_indicator_amp hV (hg i)))) -
      (∑ i, c' i • (⟪u, F.expVec (g' i)⟫_ℂ • newtonSpinProduct 1 (newton_indicator_amp hV (hg' i))))‖ ≤
      Real.sqrt M * ‖newtonCountWindow F hV j a r l (∑ i, c i • F.expVec (g i)) -
        ∑ i, c' i • F.expVec (g' i)‖ := by
  let W := newtonCountWindow F hV j a r
  let Z (i : ι) := F.expVec (g i)
  let Z' (i : κ) := F.expVec (g' i)
  let X (i : ι) : G := newtonSpinProduct 1 (newton_indicator_amp hV (hg i))
  let X' (i : κ) : G := newtonSpinProduct 1 (newton_indicator_amp hV (hg' i))
  let U := W l (∑ i, c i • Z i) - ∑ i, c' i • Z' i
  let term (z : ℕ × ℕ) := (∑ i, c i • (⟪P z u, P z (W (l+1) (Z i))⟫_ℂ • X i)) -
    ∑ i, c' i • (⟪P z u, P z (Z' i)⟫_ℂ • X' i)
  have hSum : HasSum term ((∑ i, c i • (⟪u, W (l+1) (Z i)⟫_ℂ • X i)) -
      ∑ i, c' i • (⟪u, Z' i⟫_ℂ • X' i)) :=
    (hasSum_sum (s := Finset.univ) fun i _ =>
      ((newton_annular_pair F hV u (W (l+1) (Z i))).smul_const (X i)).const_smul (c i)).sub
    (hasSum_sum (s := Finset.univ) fun i _ =>
      ((newton_annular_pair F hV u (Z' i)).smul_const (X' i)).const_smul (c' i))
  let χ (z : ℕ × ℕ) (m : ℕ) := trialAnnularEnergyWindow j a (((z.1 + m : ℕ) : ℝ) / r ^ 2)
  let next (z : ℕ × ℕ) := (z.1+1,z.2)
  have hProj (z : ℕ × ℕ) (m : ℕ) (v : H.E) : P z (W m v) = (χ z m : ℂ) • P z v := by
    dsimp only [W, newtonCountWindow]
    rw [trialAnnularProjection_window F hV _ r
      (fun t => trialAnnularEnergyWindow_bound j a (t + (m : ℝ) / r ^ 2))]
    simp only [χ, Nat.cast_add, add_div]
  let family : ι ⊕ κ → Amp := Sum.elim g g'
  let hFamily : ∀ i, Amplitude (family i) := fun i => by cases i <;> first | exact hg _ | exact hg' _
  let p (z : ℕ × ℕ) : ι ⊕ κ → ℂ := Sum.elim (fun i => (χ z (l+1) : ℂ) * c i) (fun i => -c' i)
  have hTerm (z : ℕ × ℕ) : ‖term z‖ ≤
      (Real.sqrt (1+(z.1 : ℝ)) * ‖P z u‖) * ‖P (next z) U‖ := by
    let T := ∑ i, p z i • (newtonSpinProduct 1 (newton_indicator_amp hV (hFamily i)) ⊗ₜ[ℂ]
      P z (F.expVec (family i)))
    let L := (innerSL ℂ (P z u)).lTensor G
    have hT : ‖T‖ = Real.sqrt (1+(z.1 : ℝ)) * ‖P (next z) U‖ := by
      have ht := newton_one_creation_tensor_norm F hV z.1 z.2 family hFamily (p z)
      change ‖T‖ = Real.sqrt (1+(z.1 : ℝ)) * ‖P (next z) (∑ i, p z i • F.expVec (family i))‖ at ht
      rw [ht]
      congr 2
      simp only [U, Fintype.sum_sum_type, p, family, Sum.elim_inl, Sum.elim_inr,
        map_sub, map_sum, map_smul, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
        hProj, next, χ, Nat.add_assoc, Nat.add_comm 1 l, smul_smul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    have hValue : term z = TensorProduct.rid ℂ G (L T) := by
      simp only [term, T, L, map_add, map_sub, map_sum, map_smul, ContinuousLinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, innerSL_apply_apply, hProj, inner_smul_right, Fintype.sum_sum_type,
        p, family, Sum.elim_inl, Sum.elim_inr, Z, Z', X, X', neg_smul, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        simp only [smul_smul, mul_left_comm, mul_assoc]
    rw [hValue, TensorProduct.norm_rid]
    calc
      _ ≤ ‖L‖ * ‖T‖ := L.le_opNorm T
      _ ≤ ‖P z u‖ * ‖T‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [L, innerSL_apply_norm] using
          ContinuousLinearMap.norm_lTensor_le G (innerSL ℂ (P z u))
      _ = _ := by rw [hT, ← mul_assoc, mul_comm ‖P z u‖]
  change ‖(∑ i, c i • (⟪u, W (l+1) (Z i)⟫_ℂ • X i)) -
    ∑ i, c' i • (⟪u, Z' i⟫_ℂ • X' i)‖ ≤ Real.sqrt M * ‖U‖
  apply le_of_tendsto' hSum.norm
  intro D
  let A (z : ℕ × ℕ) := Real.sqrt (1+(z.1 : ℝ)) * ‖P z u‖
  let B (z : ℕ × ℕ) := ‖P (next z) U‖
  have hA : (∑ z ∈ D, A z ^ 2) ≤ M := by
    have hPos (z : ℕ × ℕ) : 0 ≤ 1+(z.1 : ℝ) := by positivity
    simpa only [A, mul_pow, Real.sq_sqrt (hPos _)] using hM D
  have hB : (∑ z ∈ D, B z ^ 2) ≤ ‖U‖ ^ 2 :=
    ((trialAnnularProjection_sq_summable F hV 1 U).sum_le_tsum D (fun _ _ => sq_nonneg _)).trans
      (trialAnnularProjection_sq_tsum_le F hV 1 U)
  calc
    ‖∑ z ∈ D, term z‖ ≤ ∑ z ∈ D, ‖term z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ D, A z * B z := Finset.sum_le_sum fun z _ => hTerm z
    _ ≤ Real.sqrt (∑ z ∈ D, A z ^ 2) * Real.sqrt (∑ z ∈ D, B z ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt D A B
    _ ≤ Real.sqrt M * ‖U‖ := by
      rw [← Real.sqrt_sq (norm_nonneg U)]
      exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem shift_coherent_approx (v : H.E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (inst : Fintype ι) (g : ι → Amp) (_ : ∀ i, Amplitude (g i)) (c : ι → ℂ),
      letI := inst
      ‖v - ∑ i, c i • F.expVec (g i)‖ < ε := by
  let A := {f : Amp // Amplitude f}
  let Z (f : A) := F.expVec f.val
  have he : Set.range Z = F.expVec '' {f : Amp | Amplitude f} := by
    ext w
    exact ⟨fun ⟨f, h⟩ => ⟨f.val, f.property, h⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩
  have hDense : Dense (Submodule.span ℂ (Set.range Z) : Set H.E) := by rw [he]; exact F.total
  obtain ⟨w, hw, hNear⟩ := hDense.exists_dist_lt v hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  let ι := ↥c.support
  let g (i : ι) := i.val.val
  let d (i : ι) := c i.val
  refine ⟨ι, inferInstance, g, fun i => i.val.property, d, ?_⟩
  have hw' : (∑ i, d i • F.expVec (g i)) = w := by
    change (∑ i : ↥c.support, c i.val • Z i.val) = w
    rw [← hc, Finsupp.sum]
    simpa only [Finset.attach_eq_univ] using
      Finset.sum_attach c.support (fun i => c i • Z i)
  rw [hw']
  simpa only [dist_eq_norm, norm_sub_rev] using hNear

end FixedWindow

/-- A bound on the centered creation combination persists on count-windowed
inputs, with an offset of one on the created leg. -/
theorem newton_shift_creation {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) (a r : ℝ)
    {ι₀ : Type} [Fintype ι₀] (f : ι₀ → Amp) (hf : ∀ i, Amplitude (f i)) (d : ι₀ → ℂ)
    {u : H.E} (hu : u = ∑ i, d i • F.expVec (f i))
    (b : Lp (EuclideanSpace ℂ (Spins 1)) 2 (volume : Measure (Shell 1))) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ {ι : Type} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ),
      ‖∑ i, c i • (⟪u, F.expVec (g i)⟫_ℂ • (newtonSpinProduct 1 (newton_indicator_amp hV (hg i)) - b))‖ ≤
        K * ‖∑ i, c i • F.expVec (g i)‖)
    (l : ℕ) {ι : Type} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ) :
    ‖∑ i, c i • (⟪u, newtonCountWindow F hV j a r (l+1) (F.expVec (g i))⟫_ℂ •
        newtonSpinProduct 1 (newton_indicator_amp hV (hg i)) -
      ⟪u, newtonCountWindow F hV j a r l (F.expVec (g i))⟫_ℂ • b)‖ ≤
      K * ‖∑ i, c i • newtonCountWindow F hV j a r l (F.expVec (g i))‖ := by
  let W := newtonCountWindow F hV j a r
  let U := W l (∑ i, c i • F.expVec (g i))
  let T := ∑ i, c i • (⟪u, W (l+1) (F.expVec (g i))⟫_ℂ • newtonSpinProduct 1
    (newton_indicator_amp hV (hg i)))
  have hU : U = ∑ i, c i • W l (F.expVec (g i)) := by simp only [U, map_sum, map_smul]
  suffices h : ‖T - ⟪u, U⟫_ℂ • b‖ ≤ K * ‖U‖ by
    simpa only [hU, T, W, inner_sum, inner_smul_right, Finset.sum_smul,
      smul_sub, smul_smul, Finset.sum_sub_distrib] using h
  obtain ⟨M, _, hM⟩ := shift_finite_count_bound F hV f hf d
  rw [← hu] at hM
  let C := Real.sqrt M + ‖u‖ * ‖b‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  have hDen : 0 < K+C+1 := by positivity
  obtain ⟨κ, hκ, g', hg', c', hNear⟩ := shift_coherent_approx F U (div_pos hε hDen)
  let _ : Fintype κ := hκ
  let U' := ∑ i, c' i • F.expVec (g' i)
  let T' := ∑ i, c' i • (⟪u, F.expVec (g' i)⟫_ℂ • newtonSpinProduct 1
    (newton_indicator_amp hV (hg' i)))
  have hT' : ‖T' - ⟪u, U'⟫_ℂ • b‖ ≤ K * ‖U'‖ := by
    simpa only [T', U', inner_sum, inner_smul_right, Finset.sum_smul,
      smul_sub, smul_smul, Finset.sum_sub_distrib] using hBound g' hg' c'
  have hT : ‖T-T'‖ ≤ Real.sqrt M * ‖U-U'‖ :=
    shift_creation_difference F hV j a r l hM g hg c g' hg' c'
  have hCenter : ‖⟪u, U-U'⟫_ℂ • b‖ ≤ (‖u‖ * ‖b‖) * ‖U-U'‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)).trans_eq (by ring)
  have hU' : ‖U'‖ ≤ ‖U‖ + ‖U-U'‖ := by
    calc
      ‖U'‖ = ‖U + (U'-U)‖ := by rw [show U + (U'-U) = U' by abel]
      _ ≤ ‖U‖ + ‖U-U'‖ := by simpa only [norm_sub_rev U' U] using norm_add_le U (U'-U)
  have hErr : (K+C) * ‖U-U'‖ ≤ ε := by
    change ‖U-U'‖ < ε / (K+C+1) at hNear
    have h := (lt_div_iff₀ hDen).mp hNear
    nlinarith only [h, norm_nonneg (U-U')]
  calc
    ‖T - ⟪u, U⟫_ℂ • b‖ =
        ‖(T' - ⟪u, U'⟫_ℂ • b) + ((T-T') - ⟪u, U-U'⟫_ℂ • b)‖ := by
      congr 1
      rw [inner_sub_right, sub_smul]
      abel
    _ ≤ ‖T' - ⟪u, U'⟫_ℂ • b‖ + (‖T-T'‖ + ‖⟪u, U-U'⟫_ℂ • b‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ K * ‖U'‖ + C * ‖U-U'‖ := by
      rw [show C * ‖U-U'‖ = Real.sqrt M * ‖U-U'‖ + (‖u‖ * ‖b‖) * ‖U-U'‖ from add_mul _ _ _]
      exact add_le_add hT' (add_le_add hT hCenter)
    _ ≤ K * ‖U‖ + (K+C) * ‖U-U'‖ := by
      have h := mul_le_mul_of_nonneg_left hU' hK
      linarith only [h]
    _ ≤ K * ‖U‖ + ε := add_le_add_right hErr _

end QG.Scalar.Fields
