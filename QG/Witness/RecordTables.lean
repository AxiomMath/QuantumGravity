import QG.Witness.Sections
import QG.Spectral.Diagonal

/-! A single finite partition approximates a countable list of
bounded weakly measurable fields. Evaluate every field at one
representative on a cell, preserving matrix positivity. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H : Hilbert} {X ι J : Type} [MeasurableSpace X]

private theorem measurableVector {v : X → H.E}
    (h : ∀ u, Measurable fun x => ⟪u,v x⟫_ℂ) : StronglyMeasurable v := by
  obtain ⟨β,b,_⟩ := exists_hilbertBasis ℂ H.E
  let _ := Registration.countableBasisIndex b
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun s x => truncate b s (v x)) (fun s => ?_)
    (tendsto_pi_nhds.mpr fun x => truncateStrong b (v x))
  simp only [truncateApply]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (h (b i)).stronglyMeasurable.smul stronglyMeasurable_const

private theorem onBasis (b : HilbertBasis ι ℂ H.E) (T : ℕ → Op H) (A : Op H)
    {M : ℝ} (hb : ∀ n, ‖T n‖ ≤ M) (ha : ‖A‖ ≤ M)
    (h : ∀ i, Tendsto (fun n => T n (b i)) atTop (𝓝 (A (b i)))) (v : H.E) :
    Tendsto (fun n => T n v) atTop (𝓝 (A v)) := by
  have hm := (norm_nonneg _).trans ha
  have hp : 0 < M + 1 := by positivity
  let c := M+1
  have hc (B : Op H) (hB : ‖B‖ ≤ M) (w : H.E) : ‖(c⁻¹ • B) w‖ ≤ ‖w‖ := by
    rw [smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp]
    exact (B.le_opNorm w).trans (mul_le_mul_of_nonneg_right (hB.trans
      (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
  have ht := contractionsOnTotal (Spectral.basisTotal b)
    (fun n => c⁻¹ • T n) (c⁻¹ • A) (fun n => hc _ (hb n)) (hc _ ha)
    (fun i => (h i).const_smul c⁻¹) v
  simpa only [smul_apply,smul_inv_smul₀ (show c ≠ 0 from hp.ne')] using ht.const_smul c

theorem recordSamples [Countable J] (F : J → X → Op H)
    (hF : ∀ j u v, Measurable fun x => ⟪u,F j x v⟫_ℂ)
    (M : J → ℝ) (hM : ∀ j x, ‖F j x‖ ≤ M j) :
    ∃ a : ℕ → SimpleFunc X X,
      ∀ j x v, Tendsto (fun n => F j (a n x) v) atTop (𝓝 (F j x v)) := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H.E
  let _ := Registration.countableBasisIndex b
  let : MeasurableSpace H.E := borel _
  have : BorelSpace H.E := ⟨rfl⟩
  let f (x : X) (i : J × ι) := F i.1 x (b i.2)
  have hm : Measurable f := Measurable.of_eval fun i =>
    (measurableVector (v := fun x => f x i) (fun u => hF _ u _)).measurable
  have hr := hm.rangeFactorization.stronglyMeasurable
  refine ⟨fun n => (hr.approx n).map (Set.rangeSplitting f),
    fun j x => onBasis b _ _ (fun _ => hM _ _) (hM _ _) (fun i => ?_)⟩
  have h : Tendsto (fun n => f (Set.rangeSplitting f (hr.approx n x))) atTop (𝓝 (f x)) :=
    ((continuous_subtype_val.tendsto _).comp (hr.tendsto_approx x)).congr
      fun n => (Set.apply_rangeSplitting f _).symm
  exact tendsto_pi_nhds.mp h (j,i)

end QG.Witness
