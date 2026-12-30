import QG.Cutoffs.Construction

/-! The right exponential in the operator comparison is a bounded function of the unit
total occupation N. Its range lies in every number graph. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Recognition Spectral

variable {H : Hilbert} {hbar β γ : ℝ} {f : ℕ}

def damping (β x : ℝ) : ℂ := Real.exp (-β * Real.sqrt x)

theorem dampingNorm (hβ : 0 ≤ β) (x : ℝ) : ‖damping β x‖ ≤ 1 := by
  rw [damping,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Real.sqrt_nonneg _)

theorem dampingBB (hβ : 0 ≤ β) : IsBoundedBorel (damping β) :=
  ⟨by unfold damping; fun_prop,1,dampingNorm hβ⟩

theorem dampingCost (hβ : 0 < β) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 0, ‖powerSymbol k x * damping β x‖ ≤ C := by
  let M := ((2*k).factorial : ℝ) / β^(2*k)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M * Real.exp β,by positivity,fun x hx => ?_⟩
  have h : (1+x)^k ≤ M * Real.exp (β * Real.sqrt (1+x)) := by
    have ht := (div_le_iff₀ (show 0 < ((2*k).factorial : ℝ) by positivity)).mp
      (Real.pow_div_factorial_le_exp (β * Real.sqrt (1+x)) (by positivity) (2*k))
    rw [mul_pow,pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity)] at ht
    unfold M
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rwa [mul_comm, mul_comm ((2*k).factorial : ℝ)]
  have hs : Real.sqrt (1+x) ≤ 1 + Real.sqrt x :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg x]⟩
  rw [powerSymbol,Real.rpow_natCast,damping,← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hM.le
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hs hβ.le])

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc f)

def rootInput (β : ℝ) : Op H := (number hh U).bounded (damping β)

theorem rootInputNorm (hβ : 0 ≤ β) : ‖rootInput hh U β‖ ≤ 1 :=
  boundedNorm _ (dampingBB hβ) zero_le_one (dampingNorm hβ)

theorem rootInputCoeff (hβ : 0 ≤ β) (v : H.E) (m : Occupation f) :
    (occupationBasis hh U).repr (rootInput hh U β v) m =
      (Real.exp (-β * Real.sqrt (level m)) : ℂ) * (occupationBasis hh U).repr v m := by
  simp only [HilbertBasis.repr_apply_apply]
  exact (basisDiagonal (occupationBasis hh U) (fun i => (level i : ℝ))).boundedCoeff
    (dampingBB hβ) v m

theorem rootInputAdd (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    rootInput hh U (β+γ) = rootInput hh U β * rootInput hh U γ := by
  have he : damping (β+γ) = damping β * damping γ := by
    funext x
    simp only [Pi.mul_apply,damping,neg_add,add_mul,Real.exp_add,Complex.ofReal_mul]
  ext v
  unfold rootInput
  rw [he]
  exact (boundedMul _ (dampingBB hβ) (dampingBB hγ) v).symm

theorem rootInputOrder (hβ : 0 < β) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ∃ y,
      Graph (numberOp hh U k) (rootInput hh U β v) y ∧ ‖y‖ ≤ C * ‖v‖ := by
  obtain ⟨C,hC,hb⟩ := dampingCost hβ k
  refine ⟨C,hC,fun v => ?_⟩
  let S := number hh U
  have hm := dampingBB hβ.le
  have hx : ∀ᵐ x ∂S.law v, ‖(powerSymbol k * damping β) x‖ ≤ C * ‖(1 : ℝ → ℂ) x‖ := by
    filter_upwards [positiveAE (number_nonnegative hh U) v] with x hx
    simpa only [Pi.mul_apply,Pi.one_apply,norm_one,mul_one] using hb x hx
  obtain ⟨y,hy,hn⟩ := graphOfDomination ((powerMeas k).mul hm.1) bbOne.1 (graphOne S v) hC.le hx
  exact ⟨y,(graphProduct hm.1 (powerMeas k) (graphBounded S hm v)).mpr hy,hn⟩

theorem rootInputSmooth {Z : Type} [TopologicalSpace Z] (hβ : 0 < β) (v : H.E) :
    SmoothFamily hh U (fun _ : Z => rootInput hh U β v) := by
  intro k
  obtain ⟨_,_,h⟩ := rootInputOrder hh U hβ k
  obtain ⟨y,hg,_⟩ := h v
  exact ⟨fun _ => y, continuous_const, fun _ => hg⟩

theorem rightContraction (A B C : Op H) (h : ‖C‖ ≤ 1) :
    dist (A * C) (B * C) ≤ dist A B := by
  rw [dist_eq_norm,← sub_mul,dist_eq_norm]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h)

end QG.Cutoffs
