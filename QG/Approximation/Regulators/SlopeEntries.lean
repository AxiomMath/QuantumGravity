import QG.Approximation.Regulators.Benchmark

/-! Keep the constant part and the coefficient of the exterior slope separate. Both have a single finite shift and order one in total occupation. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

namespace BandList

variable {A : Counts} (I : BandList A) {j : ℕ}

theorem shift_linear (t : Parameter × Parameter) (δ : ℝ) (i k : Occupation (A.g+A.s)) :
    I.shifted δ t i k - I.matrix t i k =
      (δ:ℂ) * (I.shifted 1 t i k - I.matrix t i k) := by
  have h₁ : bandSlope I.r δ = δ * bandSlope I.r 1 := by unfold bandSlope; ring
  have h₂ : bandEnergy I.r δ = δ * bandEnergy I.r 1 := by unfold bandEnergy; rw [h₁,mul_assoc]
  simp only [shifted,translateEntries,raisedReference,QG.Oscillator.reference,Pi.add_apply,
    raisedMatrix,diagEntry,bandIncrement,h₁,h₂]
  split_ifs <;> push_cast <;> ring

theorem shift_zero (t : Parameter × Parameter) : I.shifted 0 t = I.matrix t := by
  funext i k
  exact sub_eq_zero.mp (by rw [I.shift_linear,Complex.ofReal_zero,zero_mul])

theorem support (t : Parameter × Parameter) (δ : ℝ) (i k : Occupation (A.g+A.s))
    (h : I.shifted δ t i k ≠ 0) : Shift I.r i k := by
  by_cases he : i = k
  · subst i; exact .refl _ _
  rw [shifted,translateEntries_ne _ _ he,raisedReference,QG.Oscillator.reference,Pi.add_apply,
    Pi.add_apply,diagEntry_ne _ he,zero_add] at h
  obtain ⟨hi,hk⟩ := ((I.valid t).raised (scalarSigns_sq _ _) δ).band i k h
  exact .band hi hk

theorem high (δ : ℝ) (t : Parameter × Parameter) (i k : Occupation (A.g+A.s)) (hk : I.r < level k) :
    I.shifted δ t i k =
      diagEntry (fun m => bandSlope I.r δ * level m - bandEnergy I.r δ) i k := by
  have h : raisedMatrix I.r δ (I.matrix t) (I.f t) i k = 0 := by
    by_contra hn
    exact hk.not_ge (((I.valid t).raised (scalarSigns_sq _ _) δ).band i k hn).2
  simp only [shifted,translateEntries,raisedReference,QG.Oscillator.reference,Pi.add_apply,h,
    diagEntry,add_zero]
  split <;> simp [sub_eq_add_neg]

theorem shift_one_bound (j : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (θ : Box j j) i k,
      ‖I.shifted 1 (boxParameters θ) i k‖ ≤ M * shiftLevel k := by
  obtain ⟨B,hB,hb⟩ := band_uniform (X := Box j j)
    (fun θ => (I.valid (boxParameters θ)).raised (scalarSigns_sq _ _) 1)
    (fun i k => (raised_continuous I.entries I.vector I.r 1 i k).comp (continuous_box j j))
  let C := max B (bandSlope I.r 1)
  have hs := bandSlope_pos I.r zero_lt_one
  have hc : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨C + |(-bandEnergy I.r 1)|,by positivity,fun θ => ?_⟩
  have h : BandBounds (scalarSigns A.g A.s) I.r (bandSlope I.r 1) C (bandSlope I.r 1)
      (raisedMatrix I.r 1 (I.matrix (boxParameters θ)) (I.f (boxParameters θ))) :=
    ⟨(I.valid _).raised (scalarSigns_sq _ _) _,(I.valid _).raised_nonneg zero_lt_one,le_rfl,
      le_max_right _ _,fun i k => (hb θ i k).trans (le_max_left _ _)⟩
  exact translateEntries_bound _ (h.reference_entry hs) shiftLevel_one

theorem orders (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Set.Icc (0:ℝ) 1, ∀ θ : Box j j,
      let t := boxParameters θ
      EntryOrder I.r 1 C (I.shifted δ t) ∧
      EntryOrder I.r 1 (C*δ) (I.shifted δ t - I.matrix t) := by
  obtain ⟨B,hB,hb⟩ := band_uniform (X := Box j j)
    (fun θ => (I.valid (boxParameters θ)).matrix)
    (fun i k => (I.entries i k).comp (continuous_box j j))
  obtain ⟨M,hM,hm⟩ := I.shift_one_bound j
  refine ⟨M+B+B,by positivity,fun δ hδ θ => ?_⟩
  let t := boxParameters θ
  have hd := hδ.1
  have he (i k) : ‖I.shifted δ t i k - I.matrix t i k‖ ≤ (M+B)*δ*shiftLevel k := by
    rw [I.shift_linear,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd,
      mul_comm (M+B),mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
      (add_le_add (hm θ i k) ((hb θ i k).trans (le_mul_of_one_le_right hB.le (shiftLevel_one k))))) hd
  refine ⟨⟨by positivity,I.support _ _,fun i k => ?_⟩,⟨by positivity,fun i k h => ?_,fun i k => ?_⟩⟩
  · have hl := (mul_le_of_le_one_right (add_nonneg hM.le hB.le) hδ.2)
    rw [pow_one,add_mul]
    exact (norm_le_norm_sub_add _ (I.matrix t i k)).trans
      (add_le_add ((he _ _).trans (mul_le_mul_of_nonneg_right hl (shiftLevel_pos _).le))
        ((hb θ i k).trans (le_mul_of_one_le_right hB.le (shiftLevel_one k))))
  · by_cases h₀ : I.shifted δ t i k = 0
    · have hn : I.matrix t i k ≠ 0 := fun h' => h (by
        change I.shifted δ t i k - I.matrix t i k = 0; rw [h₀,h',sub_zero])
      rw [← I.shift_zero t] at hn
      exact I.support _ _ _ _ hn
    exact I.support _ _ _ _ h₀
  rw [pow_one]
  exact (he i k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hB.le) hd) (shiftLevel_pos _).le)

end BandList
end QG.Approximation
