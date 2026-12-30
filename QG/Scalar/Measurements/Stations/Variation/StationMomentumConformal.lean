import QG.Scalar.Measurements.Stations.Variation.StationMomentumWeight
import QG.Scalar.Geometry.Dirichlet.WeakDerivatives

/-! Bounded conformal values and multiplier weights from the strong auxiliary space. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open QG.Geometry (partialD_smooth)
open scoped BoundedContinuousFunction Classical ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local instance stationMomentumThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

open QG.Scalar.Geometry.Dirichlet in
theorem stationMomentum_conformal :
    ∃ C > (0:ℝ), ∀ p : Auxiliary 2, let f := (realizeAux p).1.1
      (∀ n : ℕ, ContDiff ℝ n f) →
      (∀ x, |f x| ≤ C * ‖p‖) ∧
        ∀ i, StationMomentumWeight (partialD f i) (C * ‖p‖) := by
  let s := slot (false,none)
  let B₀ := scalarDerivativeBCF [] (by simp) ∘L s
  let B₁ (i : Axis) := scalarDerivativeBCF [i] (by simp) ∘L s
  let L (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2) :=
    scalarDerivativeL3 a h₀ h₂ ∘L s
  let L₁ (i : Axis) := L [i] (by simp) (by simp)
  let L₂ (i j : Axis) := L [j,i] (by simp) (by simp)
  let M (i : Axis) := ‖B₁ i‖ + ‖L₁ i‖ + ∑ j, ‖L₂ i j‖
  let C := 1 + ‖B₀‖ + ∑ i, M i
  have hM (i : Axis) : 0 ≤ M i := by unfold M; positivity
  have hC₀ : ‖B₀‖ ≤ C := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hM i)
    unfold C
    linarith only [h]
  have hC₁ (i : Axis) : M i ≤ C :=
    (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + ‖B₀‖))
  have hB₁ (i : Axis) : ‖B₁ i‖ ≤ C := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => norm_nonneg (L₂ i j))
    unfold M at hC₁
    linarith only [hC₁ i, h, norm_nonneg (L₁ i)]
  have hL₁ (i : Axis) : ‖L₁ i‖ ≤ C := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => norm_nonneg (L₂ i j))
    unfold M at hC₁
    linarith only [hC₁ i, h, norm_nonneg (B₁ i)]
  have hL₂ (i j : Axis) : ‖L₂ i j‖ ≤ C := by
    have h := Finset.single_le_sum (fun k _ => norm_nonneg (L₂ i k)) (Finset.mem_univ j)
    unfold M at hC₁
    linarith only [hC₁ i, h, norm_nonneg (B₁ i), norm_nonneg (L₁ i)]
  refine ⟨C, ?_, ?_⟩
  · unfold C
    exact add_pos_of_pos_of_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => hM i)
  intro p f hf
  have hAt₀ (x : Space3) : f x = B₀ p x := rfl
  have hAt₁ (i : Axis) : partialD f i = ⇑(B₁ i p) := scalarDerivativeBCF_partialD i (s p)
  have hDerivatives (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2) :
      MemLp (spatialDerivative f a) 3 volume ∧
        lpNorm (spatialDerivative f a) 3 volume = ‖L a h₀ h₂ p‖ := by
    have ha := (scalarDerivativeL2_ae_L3 a h₀ h₂ (s p)).symm.trans
      (scalarDerivativeL2_of_smooth (s p) hf a h₀ (h₂.trans (by decide)))
    change ⇑(L a h₀ h₂ p) =ᵐ[volume] spatialDerivative f a at ha
    refine ⟨(memLp_congr_ae ha).mp (Lp.memLp _), ?_⟩
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae ha, ← Lp.norm_def]
  constructor
  · intro x
    rw [hAt₀, ← Real.norm_eq_abs]
    exact ((B₀ p).norm_coe_le_norm x).trans
      ((B₀.le_opNorm p).trans (mul_le_mul_of_nonneg_right hC₀ (norm_nonneg p)))
  · intro i
    have hFirst : MemLp (partialD f i) 3 volume ∧ lpNorm (partialD f i) 3 volume = ‖L₁ i p‖ :=
      hDerivatives [i] (by simp) (by simp)
    refine ⟨partialD_smooth (hf 2) i, ?_, hFirst.1, ?_, ?_⟩
    · intro x
      rw [hAt₁, ← Real.norm_eq_abs]
      exact ((B₁ i p).norm_coe_le_norm x).trans
        (((B₁ i).le_opNorm p).trans (mul_le_mul_of_nonneg_right (hB₁ i) (norm_nonneg p)))
    · rw [hFirst.2]
      exact ((L₁ i).le_opNorm p).trans (mul_le_mul_of_nonneg_right (hL₁ i) (norm_nonneg p))
    · intro j
      have hSecond : MemLp (partialD (partialD f i) j) 3 volume ∧
          lpNorm (partialD (partialD f i) j) 3 volume = ‖L₂ i j p‖ :=
        hDerivatives [j,i] (by simp) (by simp)
      refine ⟨hSecond.1, ?_⟩
      rw [hSecond.2]
      exact ((L₂ i j).le_opNorm p).trans (mul_le_mul_of_nonneg_right (hL₂ i j) (norm_nonneg p))

end QG.Scalar.Measurements.Stations
