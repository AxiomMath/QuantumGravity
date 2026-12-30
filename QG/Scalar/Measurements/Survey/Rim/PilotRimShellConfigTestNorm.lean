import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigIntegral

/-! Norms of the exact value and rate tests. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry Set Metric Filter MeasureTheory Matrix
open scoped ENNReal

open private RimJet from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private rimConfigDirection rimAuxDirection from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
open private configurationValue configurationRate from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAction
open private auxiliaryJet_continuous from QG.Scalar.Geometry.Dirichlet.PerturbAction

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem rimShell_sum_norm {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ι → Function3} (hf : ∀ i, MemLp (f i) p volume) :
    let g := fun x => ∑ i, ‖f i x‖
    MemLp g p volume ∧ lpNorm g p volume ≤ ∑ i, lpNorm (f i) p volume := by
  let F (i : ι) : Function3 := fun x => ‖f i x‖
  have hF (i : ι) : MemLp (F i) p volume := (hf i).norm
  have hm := memLp_finsetSum' Finset.univ (fun i _ => hF i)
  have h := lpNorm_sum_le (s := Finset.univ) (fun i _ => hF i) hp
  have he : (∑ i, F i) = fun x => ∑ i, ‖f i x‖ :=
    funext fun x => Finset.sum_apply x _ _
  rw [he] at hm h
  simp_rw [F,lpNorm_norm (hf _).aestronglyMeasurable] at h
  exact ⟨hm,h⟩

private theorem rimShell_Lp_dominated {p : ℝ≥0∞} {g d : Function3} {C : ℝ}
    (hC : 0 ≤ C) (hg : AEStronglyMeasurable g volume) (hd : MemLp d p volume)
    (h : ∀ x, ‖g x‖ ≤ C * d x) :
    MemLp g p volume ∧ lpNorm g p volume ≤ C * lpNorm d p volume := by
  let D : Function3 := C • d
  have hD : MemLp D p volume := hd.const_smul C
  have hb (x : Space3) : ‖g x‖ ≤ D x := h x
  exact ⟨hD.mono' hg (.of_forall hb), (lpNorm_mono_real hD hb).trans_eq
    (by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC])⟩

/-- Componentwise bounds for the position test in the density coordinates. -/
theorem rimShell_configurationTest_norm (c : Constants) (q : TT) {K : Set Space3}
    (hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ K) :
    let u := rimConfigDirection c q
    let a := fun x => ‖(u x).1‖
    let b := fun x => ‖(u x).2‖
    (∀ x ∉ K, u x = 0) ∧ Continuous a ∧ Continuous b ∧
      MemLp a 2 volume ∧ lpNorm a 2 volume ≤
        |c.kappa| * (∑ i, ∑ j, lpNorm (q.val i j : Function3) 2 volume) ∧
      MemLp b 2 volume ∧ lpNorm b 2 volume ≤
        |c.kappa| * ∑ k, ∑ i, ∑ j, lpNorm (partialD (q.val i j) k) 2 volume := by
  intro u a b
  have hOff (i j : Axis) (x : Space3) (hx : x ∉ K) : q.val i j x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hq i j h))
  have hDOff (k i j : Axis) (x : Space3) (hx : x ∉ K) : partialD (q.val i j) k x = 0 := by
    rw [partialD, fderiv_of_notMem_tsupport ℝ (fun h => hx (hq i j h)),_root_.zero_apply]
  have ha : Continuous a := by
    apply Continuous.norm
    exact (continuous_pi fun i => continuous_pi fun j =>
      continuous_const.mul (q.val i j).continuous).prodMk
        (continuous_const.prodMk continuous_const)
  have hb : Continuous b := by
    apply Continuous.norm
    apply continuous_pi
    rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩)
    · exact continuous_const.mul (partialD_continuous ((q.val i j).smooth 1) k)
    all_goals exact continuous_const
  have hV : ∀ i j x, ‖q.val i j x‖ ≤ ∑ l, ∑ m, ‖q.val l m x‖ :=
    fun i j x => (Finset.single_le_sum (fun m _ => norm_nonneg (q.val i m x)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => norm_nonneg (q.val l m x))
        (Finset.mem_univ i))
  have hR : ∀ k i j x, ‖partialD (q.val i j) k x‖ ≤ ∑ l, ∑ m, ∑ n, ‖partialD (q.val m n) l x‖ := by
    intro k i j x
    exact (Finset.single_le_sum (fun m _ => norm_nonneg (partialD (q.val i m) k x)) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun n _ => norm_nonneg (partialD (q.val m n) k x))
        (Finset.mem_univ i)).trans (Finset.single_le_sum
          (fun l _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => norm_nonneg (partialD (q.val m n) l x))
          (Finset.mem_univ k)))
  let F (ij : Axis × Axis) : Function3 := q.val ij.1 ij.2
  let G (kij : Axis × Axis × Axis) : Function3 := partialD (q.val kij.2.1 kij.2.2) kij.1
  have hG (kij : Axis × Axis × Axis) : MemLp (G kij) 2 volume := by
    rw [show G kij = ⇑(testD kij.1 (q.val kij.2.1 kij.2.2)) from rfl]
    exact (testD kij.1 (q.val kij.2.1 kij.2.2)).memLp 2
  obtain ⟨hF,hFB⟩ := rimShell_sum_norm (f := F) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (fun i => (q.val i.1 i.2).memLp 2)
  obtain ⟨hG',hGB⟩ := rimShell_sum_norm (f := G) (by norm_num : (1:ℝ≥0∞) ≤ 2) hG
  have hA (x : Space3) : ‖a x‖ ≤ |c.kappa| * ∑ i, ‖F i x‖ := by
    simp only [a,u,rimConfigDirection,configurationValue,DensityValues.coords,Real.norm_eq_abs,
      abs_norm,F,Fintype.sum_prod_type]
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,norm_zero,norm_zero,max_self]
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_,by positivity⟩
    change ‖c.kappa * q.val i j x‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs c.kappa]
    exact mul_le_mul_of_nonneg_left (hV i j x) (abs_nonneg _)
  have hB (x : Space3) : ‖b x‖ ≤ |c.kappa| * ∑ i, ‖G i x‖ := by
    simp only [b,u,rimConfigDirection,configurationRate,Real.norm_eq_abs,abs_norm,G,Fintype.sum_prod_type]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩)
    · change ‖c.kappa * partialD (q.val i j) k x‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs c.kappa]
      exact mul_le_mul_of_nonneg_left (hR k i j x) (abs_nonneg _)
    all_goals exact (norm_zero.trans_le (by positivity : (0:ℝ) ≤ _))
  obtain ⟨haMem,haB⟩ := rimShell_Lp_dominated (abs_nonneg c.kappa) ha.aestronglyMeasurable hF hA
  obtain ⟨hbMem,hbB⟩ := rimShell_Lp_dominated (abs_nonneg c.kappa) hb.aestronglyMeasurable hG' hB
  refine ⟨?_,ha,hb,haMem,haB.trans ?_,hbMem,hbB.trans ?_⟩
  · intro x hx
    apply Prod.ext
    · ext i j <;> simp [u,rimConfigDirection,configurationValue,DensityValues.coords,tensorAt,hOff _ _ _ hx]
    · funext i
      rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩
      · change c.kappa * partialD (q.val i j) k x = 0
        rw [hDOff _ _ _ _ hx,mul_zero]
      all_goals rfl
  · simpa only [F,Fintype.sum_prod_type] using mul_le_mul_of_nonneg_left hFB (abs_nonneg c.kappa)
  · simpa only [G,Fintype.sum_prod_type] using mul_le_mul_of_nonneg_left hGB (abs_nonneg c.kappa)


end QG.Scalar.Geometry.Dirichlet
