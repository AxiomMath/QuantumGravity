import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigTestNorm

/-! Dirichlet prices of the value and rate slots of compact auxiliary tests. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry Set Metric Filter MeasureTheory Matrix
open scoped ENNReal

open private RimJet from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private rimAuxDirection from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
open private rimShell_sum_norm rimShell_Lp_dominated from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigTestNorm

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem rimShell_kr_abs (i j : Axis) : |kr i j| ≤ (1:ℝ) := by
  by_cases h : i = j <;> simp [kr,h]

/-- The exact auxiliary direction has an L⁶ value price and an L² rate
price, both independent of its compact support and controlled by the
Dirichlet norm. -/
theorem rimShell_configurationAux_norm :
    ∃ C ≥ (0:ℝ), ∀ {a : Aux}, QG.ScalarModel.variation a →
      let u := rimAuxDirection a
      let v := fun x => ‖(u x).1‖
      let d := fun x => ‖(u x).2‖
      MemLp v 6 volume ∧ lpNorm v 6 volume ≤ C * dirichlet a ∧
      MemLp d 2 volume ∧ lpNorm d 2 volume ≤ C * dirichlet a := by
  let C₁ : ℝ := (Fintype.card AuxiliarySlot : ℝ) * (3 * compactSobolevConstant)
  let C₂ : ℝ := 4 * (Fintype.card (AuxiliarySlot × Axis) : ℝ)
  have hS₀ := compactSobolevConstant_nonneg
  refine ⟨max C₁ C₂, le_max_of_le_right (by dsimp [C₂]; positivity),?_⟩
  intro a ha u v d
  let V (i : AuxiliarySlot) := auxiliarySlot a i
  let D (i : AuxiliarySlot × Axis) := partialD (V i.1) i.2
  have hV (i : AuxiliarySlot) := auxField_sobolev ha (auxiliarySlot_mem a i)
  have hD (i : AuxiliarySlot × Axis) :=
    auxField_partialD_le_dirichlet ha (auxiliarySlot_mem a i.1) i.2
  obtain ⟨hVM,hVB⟩ := rimShell_sum_norm (f := V) (by norm_num : (1:ℝ≥0∞) ≤ 6)
    (fun i => (hV i).1)
  obtain ⟨hDM,hDB⟩ := rimShell_sum_norm (f := D) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (fun i => compact_partialD_memLp ((ha _ (auxiliarySlot_mem a i.1)).2 1)
      (ha _ (auxiliarySlot_mem a i.1)).1 2 i.2)
  have hVC (i : AuxiliarySlot) : Continuous (V i) := ((ha _ (auxiliarySlot_mem a i)).2 1).continuous
  have hDC (i : AuxiliarySlot) (j : Axis) : Continuous (D (i,j)) :=
    partialD_continuous ((ha _ (auxiliarySlot_mem a i)).2 1) j
  have hVCont : Continuous v :=
    ((continuous_pi fun i => continuous_pi fun j => (hVC (false,none)).mul continuous_const).prodMk
      ((hVC (true,none)).prodMk (continuous_pi fun j => hVC (true,some j)))).norm
  have hDCont : Continuous d := by
    apply Continuous.norm
    apply continuous_pi
    rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩)
    · exact (hDC (false,none) k).mul continuous_const
    · exact ((hDC (false,some j) i).add (hDC (false,some i) j)).sub
        (continuous_const.mul (continuous_finsetSum _ fun k _ => hDC (false,some k) k))
    · exact continuous_const
    · exact continuous_const
    · exact hDC (true,none) i
    · exact hDC (true,some j) i
  have hVn (i : AuxiliarySlot) (x : Space3) : ‖V i x‖ ≤ ∑ j, ‖V j x‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (V j x)) (Finset.mem_univ i)
  have hDn (i : AuxiliarySlot × Axis) (x : Space3) : ‖D i x‖ ≤ ∑ j, ‖D j x‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (D j x)) (Finset.mem_univ i)
  have hVpoint (x : Space3) : ‖v x‖ ≤ 1 * (∑ i, ‖V i x‖) := by
    rw [one_mul,show ‖v x‖ = v x from Real.norm_of_nonneg (norm_nonneg _)]
    change ‖(densityValuesDirection a x).coords‖ ≤ _
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_,
      hVn (true,none) x,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => hVn (true,some j) x⟩
    change ‖V (false,none) x * kr i j‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (kr i j)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (rimShell_kr_abs i j)).trans (hVn _ _)
  have hDpoint (x : Space3) : ‖d x‖ ≤ 4 * (∑ i, ‖D i x‖) := by
    rw [show ‖d x‖ = d x from Real.norm_of_nonneg (norm_nonneg _)]
    change ‖(densityRatesDirection a x).entry‖ ≤ _
    set L : ℝ := ∑ i, ‖D i x‖
    have hL : 0 ≤ L := by positivity
    have hLe : L ≤ 4*L := by linarith only [hL]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩)
    · change ‖D ((false,none),k) x * kr i j‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (kr i j)]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (rimShell_kr_abs i j)).trans (hDn _ _)).trans hLe
    · change ‖D ((false,some j),i) x + D ((false,some i),j) x -
          (2/3) * kr i j * ∑ k, D ((false,some k),k) x‖ ≤ _
      have hSum : ‖∑ k, D ((false,some k),k) x‖ ≤ 3*L := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _k : Axis, L := Finset.sum_le_sum fun k _ => hDn ((false,some k),k) x
          _ = _ := by simp
      have hk : ‖(2/3:ℝ) * kr i j‖ ≤ 2/3 := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3), Real.norm_eq_abs (kr i j)]
        exact mul_le_of_le_one_right (by norm_num) (rimShell_kr_abs i j)
      calc
        _ ≤ ‖D ((false,some j),i) x‖ + ‖D ((false,some i),j) x‖ +
            ‖(2/3:ℝ) * kr i j‖ * ‖∑ k, D ((false,some k),k) x‖ := by
          rw [← norm_mul]
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ L+L+(2/3)*(3*L) := add_le_add (add_le_add (hDn _ _) (hDn _ _))
          (mul_le_mul hk hSum (norm_nonneg _) (by norm_num))
        _ = _ := by ring
    · exact norm_zero.trans_le (by positivity)
    · exact norm_zero.trans_le (by positivity)
    · exact (hDn ((true,none),i) x).trans hLe
    · exact (hDn ((true,some j),i) x).trans hLe
  obtain ⟨hVm,hVb⟩ := rimShell_Lp_dominated zero_le_one hVCont.aestronglyMeasurable hVM hVpoint
  obtain ⟨hDm,hDb⟩ := rimShell_Lp_dominated (by norm_num : (0:ℝ) ≤ 4) hDCont.aestronglyMeasurable hDM hDpoint
  have hD₀ : 0 ≤ dirichlet a := Real.sqrt_nonneg _
  refine ⟨hVm,?_,hDm,?_⟩
  · rw [one_mul] at hVb
    refine hVb.trans (hVB.trans ?_)
    calc
      _ ≤ ∑ _i : AuxiliarySlot, (3 * compactSobolevConstant) * dirichlet a :=
        Finset.sum_le_sum fun i _ => (hV i).2
      _ = C₁ * dirichlet a := by simp [C₁,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hD₀
  · refine hDb.trans ((mul_le_mul_of_nonneg_left hDB (by norm_num)).trans ?_)
    calc
      _ ≤ 4 * ∑ _i : AuxiliarySlot × Axis, dirichlet a :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hD i) (by norm_num)
      _ = C₂ * dirichlet a := by simp [C₂,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hD₀


end QG.Scalar.Geometry.Dirichlet
