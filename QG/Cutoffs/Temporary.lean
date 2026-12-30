import QG.Cutoffs.Raw
import QG.Oscillator.Comparison

/-! The prescribed temporary wall vanishes on the Hermite core at a
fixed site, uniformly on the entire strength interval. All occupations
are admitted. Only the core input is fixed as the degree grows. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {hbar : ℝ} {n : ℕ} {H : Hilbert}

/-- In the recursion for k powers of the radial symbol, the level never
exceeds the initial level plus k. This keeps the constant explicit in k. -/
theorem radialGrowing (hh : 0 < hbar) (n k l : ℕ) :
    radialEigen hbar n k l ≤ (hbar * (2 * ((l : ℝ) + k) + n)) ^ k := by
  induction k generalizing l with
  | zero => simp [radialEigen]
  | succ k ih =>
    let b := hbar * (2 * ((l : ℝ) + (k+1 : ℕ)) + n)
    have hb : 0 ≤ b := by unfold b; positivity
    have h (j : ℕ) (hj : j ≤ l+1) : radialEigen hbar n k j ≤ b^k := by
      apply (ih j).trans
      unfold b
      apply pow_le_pow_left₀ (by positivity)
      have hc : (j : ℝ) ≤ l + 1 := by exact_mod_cast hj
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) hh.le
    rw [radialEigen]
    calc
      _ ≤ hbar / 2 * ((2 * l + n : ℝ) * b^k + (l + (n : ℝ)) * b^k + l * b^k) := by
        have h₀ := h l (Nat.le_succ _)
        have h₁ := h (l+1) le_rfl
        have h₂ := h (l-1) (by omega)
        gcongr
      _ = hbar * (2 * l + n : ℝ) * b^k := by ring
      _ ≤ b * b^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold b
        gcongr
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = _ := (pow_succ' b k).symm

theorem radialWallBound (hh : 0 < hbar) (n l : ℕ) (b : Series) :
    ∀ᶠ d : ℕ in atTop, ∀ w : Wall,
      w.val * b.wall d * radialEigen hbar n (d/2+1) l ≤ 2 * Real.exp (-(d : ℝ)) := by
  have hd : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually_ge_atTop (2*l+n), hd.eventually_ge_atTop (6*hbar)]
    with d hl hb w
  let t := (d : ℝ) + 1
  have ht : 0 ≤ t := by unfold t; positivity
  have hk : ((d/2+1 : ℕ) : ℝ) ≤ t := by unfold t; exact_mod_cast Nat.succ_le_succ (Nat.div_le_self d 2)
  have hf : hbar * (2 * ((l : ℝ) + (d/2+1 : ℕ)) + n) ≤ Real.exp t := by
    have he := Real.pow_div_factorial_le_exp t ht 2
    norm_num at he
    calc
      _ ≤ hbar * (3*t) := mul_le_mul_of_nonneg_left (by unfold t at *; linarith) hh.le
      _ ≤ t^2 / 2 := by nlinarith [mul_le_mul_of_nonneg_right (hb.trans
          (show (d : ℝ) ≤ t by unfold t; linarith)) ht]
      _ ≤ _ := he
  have hw := b.confine d
  have he : radialEigen hbar n (d/2+1) l ≤ Real.exp (t*t) := by
    apply (radialGrowing hh n _ _).trans
    refine (pow_le_pow_left₀ (by positivity) hf _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hk ht
  calc
    _ ≤ 2 * Real.exp (-((d : ℝ)+2)^2) * Real.exp (t*t) := by
      exact mul_le_mul (mul_le_mul w.property.2 hw.2 hw.1.le (by norm_num)) he
        (radialEigen_nonneg hh _ _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold t; nlinarith)) (by norm_num)

theorem radialWallZero (hh : 0 < hbar) (n l : ℕ) (a : Site) (b : Series) :
    Tendsto (fun m : ℕ × Wall => m.2.val * b.wall m.1 *
      radialEigen hbar n (m.1/2+1) l) (degreeTail a b) (𝓝 0) := by
  have hd : Tendsto (fun m => (m.1 : ℝ)) (degreeTail a b) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left)
  have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hd)).const_mul 2
  rw [mul_zero] at ht
  apply squeeze_zero' (.of_forall fun m =>
    mul_nonneg (mul_nonneg (zero_le_one.trans m.2.property.1) (b.confine m.1).1.le)
      (radialEigen_nonneg hh _ _ _)) _ ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (radialWallBound hh n l b)
  exact degreeEventually.mpr ⟨N, fun d hd _ _ => hN d hd⟩

theorem weightLimit (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    {ι : Type*} {l : Filter ι} {f : ι → Occupation n → ℝ} {g : Occupation n → ℝ}
    (h : ∀ m, Tendsto (fun i => f i m) l (𝓝 (g m))) (p : CorePoly n) :
    Tendsto (fun i => core hh U (weight hh U (f i) p)) l (𝓝 (core hh U (weight hh U g p))) := by
  simp only [weight, Module.Basis.constr_apply, Finsupp.sum, map_sum, map_smul]
  exact tendsto_finsetSum _ fun m _ =>
    ((h m).ofReal.smul_const _).const_smul _

def wallImage (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (b : Series)
    (p : CorePoly n) (d : ℕ × Wall) : H.E :=
  core hh U (weight hh U (wallWeight hbar b d.1 d.2) p)

theorem wallImageZero (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (b : Series)
    (p : CorePoly n) (a : Site) :
    Tendsto (wallImage hh U b p) (degreeTail a b) (𝓝 0) := by
  have hz : weight hh U (fun _ => 0) = 0 := by
    apply (polyBasis hh U).ext
    intro m
    simp [polyBasis_apply, weight_unitPoly]
  have h := weightLimit hh U (f := fun d : ℕ × Wall => wallWeight hbar b d.1 d.2)
    (g := fun _ => 0) (fun m => radialWallZero hh n (level m) a b) p
  rw [hz, LinearMap.zero_apply, map_zero] at h
  exact h

end QG.Cutoffs
