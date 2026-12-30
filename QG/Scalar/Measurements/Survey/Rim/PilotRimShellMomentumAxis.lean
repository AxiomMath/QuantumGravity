import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumBound
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellSeed

/-! Uniform normalization and spatial price on the actual momentum axis. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Laboratory.PilotGrazingAmbient
open Filter Set Metric MeasureTheory Matrix
open scoped Topology BoundedContinuousFunction

open private norm_slot_le from QG.Scalar.Geometry.Dirichlet.FieldMargins

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

private theorem rimShell_l2_sum_bound (q : TT)
    (hFlat : flat (q,0) (q,0) = 1) :
    (∑ i, ∑ j, lpNorm (q.val i j : Function3) 2 volume) ≤ 9 := by
  have hPair (i j : Axis) : lpNorm (q.val i j : Function3) 2 volume ^ 2 =
      ∫ x, q.val i j x * q.val i j x := by
    simpa only [pow_two] using lpNorm_two_sq (q.val i j).continuous.aestronglyMeasurable
  have hInt (i j : Axis) : Integrable (fun x => q.val i j x * q.val i j x) :=
    ((q.val i j).memLp 2).integrable_mul ((q.val i j).memLp 2)
  have hSum : (∑ i, ∑ j, ∫ x, q.val i j x * q.val i j x) = 1 := by
    calc
      _ = ∑ i, ∫ x, ∑ j, q.val i j x * q.val i j x := by
        apply Finset.sum_congr rfl
        intro i _
        exact (integral_finsetSum Finset.univ (fun j _ => hInt i j)).symm
      _ = ∫ x, ∑ i, ∑ j, q.val i j x * q.val i j x :=
        (integral_finsetSum Finset.univ
          (fun i _ => integrable_finsetSum Finset.univ fun j _ => hInt i j)).symm
      _ = 1 := by simpa [flat] using hFlat
  have hOne (i j : Axis) : lpNorm (q.val i j : Function3) 2 volume ≤ 1 := by
    have hNonneg (i j : Axis) : 0 ≤ ∫ x, q.val i j x * q.val i j x :=
      integral_nonneg fun _ => mul_self_nonneg _
    have h := (Finset.single_le_sum (fun l _ => hNonneg i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hNonneg k l) (Finset.mem_univ i))
    rw [← hPair, hSum] at h
    nlinarith only [h, show 0 ≤ lpNorm (q.val i j : Function3) 2 volume from lpNorm_nonneg]
  calc
    _ ≤ ∑ _i : Axis, ∑ _j : Axis, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hOne i j
    _ = 9 := by norm_num

private theorem rimShell_coefficient_gradients (c : Constants) :
    ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (p : Auxiliary 2) (_hp : ‖p‖ < δ)
      (ψ : Function3) (_hψ : ∀ x, 0 < ψ x) (_hψS : ContDiff ℝ 2 ψ),
      let a := realizeAux p
      (∀ x, ψ x^4 = 1+a.1.1 x) →
      ∀ (j : Axis) (x : Space3),
        ‖partialD (fun x => (1+a.2.1 x) * (2*c.gamma*ψ x^2)) j x‖ ≤ M ∧
        ‖partialD (fun x => ψ x^4) j x‖ ≤ M := by
  let D := 1 + ‖scalarDerivativeBCF [] (by simp)‖ +
    ∑ j : Axis, ‖scalarDerivativeBCF [j] (by simp)‖
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  refine ⟨1/(2*D),div_pos one_pos (mul_pos (by norm_num) hD), max 1 (4*c.gamma),
    zero_le_one.trans (le_max_left _ _),?_⟩
  intro p hp ψ hψ hψS a hConf j x
  have hBudget : D * ‖p‖ ≤ 1/2 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hD)).mp hp
    linarith only [h, show ‖p‖ * (2*D) = 2*(D*‖p‖) by ring]
  have hVal (i : AuxiliarySlot) : ‖auxiliarySlot a i x‖ ≤ 1/2 := by
    refine (realizeAux_pointwise p i x).trans ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hBudget)
    dsimp only [D]
    have hs : 0 ≤ ∑ j : Axis, ‖scalarDerivativeBCF [j] (by simp)‖ :=
      Finset.sum_nonneg (s := Finset.univ) fun j _ => norm_nonneg (scalarDerivativeBCF [j] (by simp))
    linarith only [hs]
  have hGrad (i : AuxiliarySlot) : ‖partialD (auxiliarySlot a i) j x‖ ≤ 1/2 := by
    rw [show a = realizeAux p from rfl, auxiliarySlot_realizeAux, scalarDerivativeBCF_partialD]
    let A := scalarDerivativeBCF [j] (by simp)
    calc
      _ ≤ ‖A (slot i p)‖ := (A (slot i p)).norm_coe_le_norm x
      _ ≤ ‖A‖ * ‖p‖ := A.le_opNorm_of_le (norm_slot_le p i)
      _ ≤ 1/2 := by
        refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hBudget
        have h := Finset.single_le_sum (fun k _ => norm_nonneg (scalarDerivativeBCF [k] (by simp)))
          (Finset.mem_univ j)
        dsimp only [D,A]
        linarith only [h, norm_nonneg (scalarDerivativeBCF [] (by simp))]
  let μ : Function3 := fun x => 1+a.1.1 x
  let n : Function3 := fun x => 1+a.2.1 x
  have hμ : μ x ∈ Icc (1/2 : ℝ) (3/2) := by
    have h := abs_le.mp (show |a.1.1 x| ≤ 1/2 from hVal (false,none))
    change 1+a.1.1 x ∈ _
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hn : ‖n x‖ ≤ 3/2 := by
    apply (norm_add_le (1 : ℝ) (a.2.1 x)).trans
    rw [norm_one]
    linarith only [show ‖a.2.1 x‖ ≤ 1/2 from hVal (true,none)]
  have hμD : ‖partialD μ j x‖ ≤ 1/2 := by
    simpa only [μ,partialD,fderiv_const_add] using
      (show ‖partialD a.1.1 j x‖ ≤ 1/2 from hGrad (false,none))
  have hnD : ‖partialD n j x‖ ≤ 1/2 := by
    simpa only [n,partialD,fderiv_const_add] using
      (show ‖partialD a.2.1 j x‖ ≤ 1/2 from hGrad (true,none))
  have hSqrt : (fun x => ψ x^2) = fun x => Real.sqrt (μ x) := by
    funext x
    change ψ x^2 = Real.sqrt (1+a.1.1 x)
    rw [← hConf x, show ψ x^4 = (ψ x^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have hRootLow : (1/2 : ℝ) ≤ Real.sqrt (μ x) := by
    rw [Real.le_sqrt (by norm_num) (by linarith [hμ.1])]
    linarith [hμ.1]
  have hRootHigh : Real.sqrt (μ x) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith [hμ.2]⟩
  have hRootPos := (by norm_num : (0 : ℝ) < 1/2).trans_le hRootLow
  have hAux := realizeAux_contDiff_one p
  have hμS : DifferentiableAt ℝ μ x :=
    (contDiff_const.add (hAux _ (auxiliarySlot_mem a (false,none)))).differentiable_one x
  have hnS : DifferentiableAt ℝ n x :=
    (contDiff_const.add (hAux _ (auxiliarySlot_mem a (true,none)))).differentiable_one x
  have hRootD : ‖partialD (fun x => ψ x^2) j x‖ ≤ 1/2 := by
    rw [hSqrt,partialD,fderiv_sqrt hμS (by linarith [hμ.1] : μ x ≠ 0),_root_.smul_apply,norm_smul]
    have hh : ‖(1/(2*Real.sqrt (μ x)) : ℝ)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (by simpa [partialD] using hμD)
  have he : (fun x => (1+a.2.1 x) * (2*c.gamma*ψ x^2)) =
      fun x => (2*c.gamma) * (n x * ψ x^2) := by
    funext x
    dsimp only [n]
    ring
  refine ⟨?_,?_⟩
  · rw [he]
    rw [congrFun (QG.Geometry.partialD_scale (2*c.gamma) (fun u => n u * ψ u^2) j) x,
      QG.Geometry.partialD_mul (f := n) (g := fun u => ψ u^2)
        hnS ((hψS.pow 2).differentiable (by norm_num) x) j]
    have hg : 0 ≤ 2*c.gamma := mul_nonneg (by norm_num) (QG.Geometry.gamma_pos c).le
    rw [norm_mul,Real.norm_of_nonneg hg]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hg).trans
    simp only [norm_mul]
    have hRootNorm : ‖ψ x^2‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), congrFun hSqrt x]
      exact hRootHigh
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hn hRootD (norm_nonneg _) (by norm_num))
      (mul_le_mul hRootNorm hnD (norm_nonneg _) (by norm_num))) hg).trans
    apply le_trans _ (le_max_right _ _)
    nlinarith only [(QG.Geometry.gamma_pos c).le]
  · rw [show (fun x => ψ x^4) = μ from funext hConf]
    exact hμD.trans ((by norm_num : (1/2:ℝ) ≤ 1).trans (le_max_left _ _))

end QG.Scalar.Measurements.Stations
