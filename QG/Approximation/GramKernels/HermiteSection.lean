import QG.Approximation.GramKernels.ShapedMixture

/-! Finite Hermite sections in every number graph. A single surplus power controls the entire omitted tail. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {X : Type} [TopologicalSpace X] {h : ℝ}
    {n p : ℕ} {b : HilbertBasis (Occupation n) ℂ H.E}
    {x y : H.E} {σ : Fin n → ℂ} {s : ℂ} {ε : ℝ}

def sectionAt (b : HilbertBasis (Occupation n) ℂ H.E) (r : ℕ) (x : H.E) :=
  bandVector b r (b.repr x)

theorem section_support (b : HilbertBasis (Occupation n) ℂ H.E) (r : ℕ) (x : H.E) :
    BandSupport b r (sectionAt b r x) := by
  intro i hi
  rw [sectionAt,repr_bandVector,ite_eq_right (not_le.mpr hi)]

theorem sectionAt_continuous (b : HilbertBasis (Occupation n) ℂ H.E) (r : ℕ) :
    Continuous (sectionAt b r) := by
  unfold sectionAt bandVector
  simp only [HilbertBasis.repr_apply_apply]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.inner continuous_id').smul continuous_const

theorem SignedLine.section (hx : SignedLine b σ s x) (r : ℕ) :
    SignedLine b σ s (sectionAt b r x) := by
  constructor <;> intro i <;> rw [sectionAt,repr_bandVector] <;> split
  · exact hx.real i
  · rw [map_zero]
  · exact hx.sign i
  rw [mul_zero,mul_zero]

variable {hh : 0 < h} {U : H.E ≃ₗᵢ[ℂ] Osc n}

theorem section_graph (hg : Graph (numberOp hh U p) x y) (r : ℕ) :
    Graph (numberOp hh U p) (sectionAt (occupationBasis hh U) r x)
      (sectionAt (occupationBasis hh U) r y) := by
  apply (numberOp_graph hh U p _ _).mpr
  intro i
  simp only [sectionAt,repr_bandVector,(numberOp_graph hh U p _ _).mp hg,mul_ite,mul_zero]

theorem section_error (hg : Graph (numberOp hh U 1) x y) (r : ℕ) :
    ‖sectionAt (occupationBasis hh U) r x - x‖ ≤ 1 / ((r:ℝ)+1) * ‖y‖ := by
  let b := occupationBasis hh U
  have hp := Nat.cast_add_one_pos (α := ℝ) r
  rw [one_div,inv_mul_eq_div,le_div_iff₀' hp]
  rw [← b.repr.norm_map y,← b.repr.norm_map (sectionAt _ _ _ - _)]
  rw [← Real.norm_of_nonneg hp.le,← Complex.norm_real,← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖(((↑r+1 : ℝ):ℂ) • b.repr (sectionAt b r x - x)) i‖ ≤ ‖b.repr y i‖
  rw [lp.coeFn_smul,Pi.smul_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
    sectionAt,repr_bandVector]
  have hy : b.repr y i = (powerWeight 1 i:ℂ) * b.repr x i :=
    (numberOp_graph hh U 1 x y).mp hg i
  rw [hy,norm_mul,Complex.norm_real,Real.norm_of_nonneg (powerWeight_pos ..).le]
  split
  · rw [sub_self,smul_zero,norm_zero]
    exact mul_nonneg (powerWeight_pos ..).le (norm_nonneg _)
  rw [zero_sub,norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hp.le,powerWeight,pow_one]
  rw [add_comm (r:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (Nat.cast_le.mpr (le_of_not_ge ‹_›))) (norm_nonneg _)

theorem uniform_section [CompactSpace X] {f : X → H.E} (hf : QG.Oscillator.SmoothFamily hh U f)
    (p : ℕ) (he : 0 < ε) : ∀ᶠ r in atTop, ∀ z, ∃ y,
      Graph (numberOp hh U p) (sectionAt (occupationBasis hh U) r (f z) - f z) y ∧ ‖y‖ ≤ ε := by
  obtain ⟨v,hv,hg⟩ := hf (1+p)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have ht : Tendsto (fun r : ℕ => 1 / ((r:ℝ)+1) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C
  filter_upwards [ht.eventually_le_const he] with r hr z
  obtain ⟨y,hy,ht⟩ := (numberOp_add hh U 1 p _ _).mp (hg z)
  exact ⟨_,QG.Spectral.graphSub (section_graph hy r) hy,
    (section_error ht r).trans ((mul_le_mul_of_nonneg_left (hC z (mem_univ _)) (by positivity)).trans hr)⟩

end QG.Approximation
