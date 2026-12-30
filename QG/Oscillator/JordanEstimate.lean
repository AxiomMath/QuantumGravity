import QG.Oscillator.EntryBounds
import QG.Oscillator.Family

/-! Control of the two-sided canonical action. Multiplication of
commutative symbols only uses the width of the outer polynomial. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel MvPolynomial

variable {n r w : ℕ} {H : Hilbert} {hbar a C ε : ℝ} {i j : Occupation n}
  {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}

private theorem lower_bound (hh : 0 < hbar) (v : Variable n) (m : Occupation n) :
    ‖lowerCoeff hbar v m‖ ≤ scale hbar * shiftLevel m := by
  have h := (le_add_of_nonneg_left zero_le_one).trans (coord_le_shiftLevel m (direction v))
  have hl := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr (shiftLevel_one m)))) (scale_pos hh).le
  cases v <;> simpa [lowerCoeff, Real.norm_of_nonneg (scale_pos hh).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hl

private theorem upper_bound (hh : 0 < hbar) (v : Variable n) (m : Occupation n) :
    ‖upperCoeff hbar v m‖ ≤ scale hbar * shiftLevel m := by
  have h := coord_le_shiftLevel m (direction v)
  rw [add_comm] at h
  have hl := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr (shiftLevel_one m)))) (scale_pos hh).le
  cases v <;> simpa [upperCoeff, Real.norm_of_nonneg (scale_pos hh).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hl

private def stepCost (hbar a : ℝ) (w : ℕ) : ℝ :=
  scale hbar * (1 + ((w+1 : ℕ) : ℝ)) * 2 ^ w * Real.exp a

private theorem stepCost_pos (hh : 0 < hbar) (a : ℝ) (w : ℕ) : 0 < stepCost hbar a w := by
  have := scale_pos hh
  unfold stepCost
  positivity

private theorem neighbor {i' j' : Occupation n} {c z : ℂ}
    (hh : 0 < hbar) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : EntryBound w r a C i' j' z)
    (hs : (Shift 1 i i' ∧ j' = j) ∨ (i' = i ∧ Shift 1 j' j))
    (hc : ‖c‖ ≤ scale hbar * shiftLevel i ∨ ‖c‖ ≤ scale hbar * shiftLevel j) :
    EntryBound (w+1) (r-1) a (stepCost hbar a w * C) i j (c*z) := by
  apply EntryBound.of_ne (mul_nonneg (stepCost_pos hh _ _).le hC)
  intro he
  obtain ⟨hw,hr⟩ := h.support (right_ne_zero_of_mul he)
  have hsj : Shift 1 j' j := hs.elim (fun h => h.2 ▸ Shift.refl _ _) And.right
  have hij : Shift (w+1) i j := by
    rcases hs with ⟨hi,rfl⟩|⟨rfl,hj⟩
    · simpa only [Nat.add_comm 1] using hi.trans hw
    exact hw.trans hj
  refine ⟨hij,by have := hsj.level_le; omega,?_⟩
  let D := shiftLevel j
  let M := 1 + ((w+1 : ℕ) : ℝ)
  have hD : 0 < D := shiftLevel_pos j
  have hM : 0 < M := by unfold M; positivity
  have hp := scale_pos hh
  have hb : ‖c‖ ≤ scale hbar * (M * D) := by
    rcases hc with hc|hc
    · exact hc.trans (mul_le_mul_of_nonneg_left hij.shiftLevel_mul hp.le)
    exact hc.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hD.le (le_add_of_nonneg_right (Nat.cast_nonneg _))) hp.le)
  have hd : shiftLevel j' ≤ 2*D := by simpa [one_add_one_eq_two] using hsj.shiftLevel_mul
  have hg : growth a j' ≤ Real.exp a * growth a j := by simpa using hsj.growth_le ha
  have hx := growth_pos a j
  rw [norm_mul]
  calc
    _ ≤ (scale hbar * (M * D)) * (C * (2*D)^w * (Real.exp a * growth a j)) := by
      refine mul_le_mul hb (h.bound.trans ?_) (norm_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (shiftLevel_pos j').le hd w) hC) hg (growth_pos _ _).le (by positivity)
    _ = _ := by rw [stepCost,pow_succ,mul_pow]; unfold M D; ring

private theorem jordan_bound {A : CoreOp n} (hh : 0 < hbar) (v : Variable n)
    (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : ∀ i j, EntryBound w r a C i j (coreEntry hh U A i j)) (i j : Occupation n) :
    EntryBound (w+1) (r-1) a (2 * stepCost hbar a w * C) i j
      (coreEntry hh U (jordan (polyOp hbar v) A) i j) := by
  have h₁ := neighbor hh ha hC (h (i - step (direction v)) j)
    (.inl ⟨(Shift.down _ _).symm,rfl⟩)
    (c := star (lowerCoeff hbar v i)) (.inl (by rw [norm_star]; exact lower_bound hh _ _))
  have h₂ := neighbor hh ha hC (h (i + step (direction v)) j)
    (.inl ⟨(Shift.up _ _).symm,rfl⟩)
    (c := star (upperCoeff hbar v i)) (.inl (by rw [norm_star]; exact upper_bound hh _ _))
  have h₃ := neighbor hh ha hC (h i (j - step (direction v)))
    (.inr ⟨rfl,Shift.down _ _⟩) (.inr (lower_bound hh v j))
  have h₄ := neighbor hh ha hC (h i (j + step (direction v)))
    (.inr ⟨rfl,Shift.up _ _⟩) (.inr (upper_bound hh v j))
  rw [coreEntry_jordan]
  convert ((h₁.add h₂).add (h₃.add h₄)).mul (2:ℂ)⁻¹ using 1
  norm_num [norm_inv]
  ring

def JordanEstimate (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (P : PhasePoly n)
    (w : ℕ) (a A : ℝ) : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∀ f : Occupation n → ℝ,
    (∀ j, level j < r → f j = 0) → (∀ j, |f j| ≤ ε * growth a j) →
    ∀ i j, EntryBound w (r-w) a (A*ε) i j
      (coreEntry hh U (jordanAction hbar P (weight hh U f)) i j)

variable {P Q : PhasePoly n} {k : ℕ} {D : ℝ}

private theorem JordanEstimate.add (h : JordanEstimate hh U P w a C)
    (h' : JordanEstimate hh U Q k a D) (hC : 0 < C) (hD : 0 < D) :
    JordanEstimate hh U (P+Q) (max w k) a (C+D) := by
  intro r ε he f h0 hf i j
  have h₁ := h r ε he f h0 hf i j
  have h₂ := h' r ε he f h0 hf i j
  rw [map_add,LinearMap.add_apply,coreEntry_add,add_mul]
  exact (h₁.mono (le_max_left _ _) (by omega) (by positivity) le_rfl).add
    (h₂.mono (le_max_right _ _) (by omega) (by positivity) le_rfl)

private theorem JordanEstimate.smul (h : JordanEstimate hh U P w a C) (hC : 0 < C)
    (z : ℂ) (hz : ‖z‖ ≤ D) : JordanEstimate hh U (z • P) w a (D*C) := by
  intro r ε he f h0 hf i j
  rw [map_smul,LinearMap.smul_apply,coreEntry_smul,mul_assoc]
  have hD := (norm_nonneg z).trans hz
  exact ((h r ε he f h0 hf i j).mul z).mono le_rfl le_rfl (by positivity)
    (mul_le_mul_of_nonneg_right hz (by positivity))

private theorem jordan_estimate (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (P : PhasePoly n) (ha : 0 ≤ a) :
    ∃ (w : ℕ) (C : ℝ), 0 < C ∧ JordanEstimate hh U P w a C := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    have h : JordanEstimate hh U 1 0 a 1 := by
      intro r ε he f h0 hf i j
      rw [map_one,Module.End.one_apply,coreEntry_weight,one_mul]
      apply EntryBound.of_ne he.le
      intro hij
      have e : i = j := by
        by_contra h
        exact hij (diagEntry_ne _ h)
      subst i
      rw [diagEntry_self] at hij ⊢
      refine ⟨Shift.refl _ _,le_of_not_gt (fun h => hij ?_),?_⟩
      · simp [h0 j h]
      · simpa [Real.norm_eq_abs] using hf j
    refine ⟨0,max 1 ‖z‖ * 1,by positivity,?_⟩
    rw [show (C z : PhasePoly n) = z • 1 by simp [smul_eq_C_mul]]
    exact h.smul one_pos z (le_max_right _ _)
  | add P Q ih ik =>
    obtain ⟨w,C,hC,h⟩ := ih
    obtain ⟨k,D,hD,h'⟩ := ik
    exact ⟨_,_,add_pos hC hD,h.add h' hC hD⟩
  | mul_X P v ih =>
    obtain ⟨w,C,hC,h⟩ := ih
    have hp := stepCost_pos hh a w
    refine ⟨w+1,2 * stepCost hbar a w * C,by positivity,?_⟩
    intro r ε he f h0 hf i j
    rw [mul_comm P,map_mul,jordanAction_X,Module.End.mul_apply,mul_assoc _ C,← Nat.sub_sub]
    exact jordan_bound hh v ha (by positivity)
      (h r ε he f h0 hf) i j

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem SymbolFamily.jordan {P : X → PhasePoly n} (h : SymbolFamily P)
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (ha : 0 ≤ a) :
    ∃ (w : ℕ) (C : ℝ), 0 < C ∧ ∀ x, JordanEstimate hh U (P x) w a C := by
  induction h with
  | term p hc =>
    obtain ⟨w,C,hC,h⟩ := jordan_estimate hh U p ha
    obtain ⟨D,hD,hd⟩ := compact_coeff_bound hc
    exact ⟨w,D*C,mul_pos hD hC,fun x => h.smul hC _ (hd x)⟩
  | add _ _ ih ik =>
    obtain ⟨w,C,hC,h⟩ := ih
    obtain ⟨k,D,hD,h'⟩ := ik
    exact ⟨_,_,add_pos hC hD,fun x => (h x).add (h' x) hC hD⟩

theorem SymbolFamily.entries {P : X → PhasePoly n} (h : SymbolFamily P)
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) :
    ∃ (w : ℕ) (C : ℝ), 0 < C ∧ ∀ x i j, ‖weylEntry hh U (P x) i j‖ ≤ C * shiftLevel j ^ w := by
  obtain ⟨w,C,hC,he⟩ := h.jordan hh U (a := 0) le_rfl
  refine ⟨w,C,hC,fun x i j => ?_⟩
  let f := fun _ : Occupation n => (1:ℝ)
  have ht := he x 0 1 one_pos f (by simp) (by simp [f,growth]) i j
  change ‖coreEntry hh U (jordanAction hbar (P x) 1) i j‖ ≤ _
  simpa only [f, weight_one,mul_one,growth,zero_mul,Real.exp_zero] using ht.bound

end QG.Oscillator
