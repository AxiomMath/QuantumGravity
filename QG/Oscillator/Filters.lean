import QG.Oscillator.RadialFit
import QG.Oscillator.Disk

/-! Simultaneous filtering in the original canonical planes. The identical
one-mode factor is used in every coordinate, independently of the matrix data. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

def shiftLevel (m : Occupation n) : ℝ := 1 + (level m : ℝ)
def growth (a : ℝ) (m : Occupation n) : ℝ := Real.exp (a * Real.sqrt (shiftLevel m))

theorem shiftLevel_one (m : Occupation n) : 1 ≤ shiftLevel m :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem shiftLevel_pos (m : Occupation n) : 0 < shiftLevel m :=
  zero_lt_one.trans_le (shiftLevel_one m)

theorem growth_pos (a : ℝ) (m : Occupation n) : 0 < growth a m := Real.exp_pos _

theorem growth_add (a b : ℝ) (m : Occupation n) :
    growth (a+b) m = growth a m * growth b m := by
  rw [growth, growth, growth, add_mul, Real.exp_add]

theorem growth_one {a : ℝ} (ha : 0 ≤ a) (m : Occupation n) : 1 ≤ growth a m :=
  Real.one_le_exp_iff.mpr (mul_nonneg ha (Real.sqrt_nonneg _))

theorem coord_le_shiftLevel (m : Occupation n) (i : Fin n) : 1 + (m i : ℝ) ≤ shiftLevel m :=
  add_le_add le_rfl (Nat.cast_le.mpr (occupation_le_level m i))

def jointSymbol (n : ℕ) (hbar : ℝ) (p : Polynomial ℝ) : PhasePoly n :=
  ∏ i, modeSymbol hbar i p

def jointValue (p : Polynomial ℝ) (m : Occupation n) : ℝ := ∏ i, modeValue p (m i)

theorem weyl_joint (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : Polynomial ℝ) :
    weyl hbar (jointSymbol n hbar p) = weight hh U (jointValue p) :=
  weyl_modes hh U Finset.univ (fun _ => p)

theorem jointSymbol_dvd {l : ℕ} {p : Polynomial ℝ} (hp : Polynomial.X^l ∣ p) (i : Fin n) :
    modeRadius hbar i ^ l ∣ jointSymbol n hbar p :=
  (modeSymbol_dvd _ _ hp).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem jointSymbol_bound (hh : 0 < hbar) (p : Polynomial ℝ) {R S ε : ℝ}
    (hS : hbar⁻¹ * (R^2 + R^2) ≤ S) (hp : diskSum S p ≤ ε) :
    DiskBound (jointSymbol n hbar p) R (ε^n) := by
  intro z hz
  rw [jointSymbol,map_prod,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (modeSymbol_eval_le hbar i p z ((modeRadius_eval_le hh hz i).trans hS)).trans hp).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem product_error {f g : Fin n → ℝ} {δ C : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : 1 ≤ C) (hg : ∀ i, |g i| ≤ 1)
    (h : ∀ i, |f i - g i| ≤ δ * C) (s : Finset (Fin n)) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * δ * (2*C)^s.card := by
  have h₀ := zero_le_one.trans hC
  have hprod (s : Finset (Fin n)) : |∏ i ∈ s, f i| ≤ (2*C)^s.card := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)).trans_eq
      (Finset.prod_const _)
    have hx := abs_sub_le (f i) (g i) 0
    rw [sub_zero,sub_zero] at hx
    linarith [h i, hg i,mul_le_of_le_one_left h₀ hδ₁]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let a := ∏ i ∈ s, f i
    let b := ∏ i ∈ s, g i
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    change |f i * a - g i * b| ≤ _
    calc
      _ = |(f i-g i) * a + g i * (a-b)| := by congr 1; ring
      _ ≤ |(f i-g i) * a| + |g i * (a-b)| := abs_add_le _ _
      _ ≤ δ * C * (2*C)^s.card + 1 * ((s.card:ℝ)*δ*(2*C)^s.card) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (h i) (hprod s) (abs_nonneg _) (by positivity))
          (mul_le_mul (hg i) ih (abs_nonneg _) zero_le_one)
      _ ≤ _ := by
        have h₁ : 0 ≤ δ * C * (2*C)^s.card := by positivity
        have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ 2*C by linarith)
          (show 0 ≤ (s.card:ℝ)*δ*(2*C)^s.card by positivity)
        linarith

/-- An arbitrary prescribed bounded product diagonal, with the two errors
measured independently of the final polynomial degree. -/
structure FilterFit (hbar : ℝ) (f : Occupation n → ℝ) (a R ε : ℝ) (l r : ℕ)
    (p : Polynomial ℝ) : Prop where
  jet : ∀ i : Fin n, modeRadius hbar i ^ l ∣ jointSymbol n hbar p
  disk : DiskBound (jointSymbol n hbar p) R ε
  exact_on : ∀ m, level m ≤ r → jointValue p m = f m
  error : ∀ m, |jointValue p m - f m| ≤ ε * growth a m

theorem filter_fit (hn : 0 < n) (hh : 0 < hbar) {g : ℕ → ℝ} (hg : ∀ j, |g j| ≤ 1)
    {a ε : ℝ} (ha : 0 < a) (R : ℝ) (he : 0 < ε) (l r : ℕ) :
    ∃ p, FilterFit hbar (fun m : Occupation n => ∏ i, g (m i)) a R ε l r p := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let S := max 1 (hbar⁻¹ * (R^2+R^2))
  let δ := min 1 (min ε (ε / (n * (2:ℝ)^n)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hd₂ : δ ≤ ε := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd₃ : δ * (n * (2:ℝ)^n) ≤ ε := (le_div_iff₀ (by positivity)).mp
    (le_trans (min_le_right _ _) (min_le_right _ _))
  let b := a/n
  have hb : 0 < b := div_pos ha hn'
  obtain ⟨p,hp⟩ := radial_fit_bounded hg hb (show 1 ≤ S from le_max_left _ _) hδ l r
  refine ⟨p,jointSymbol_dvd hp.jet,?_,fun m hm => ?_,fun m => ?_⟩
  · intro z hz
    have hd := jointSymbol_bound (n := n) hh p (le_max_right 1 _) hp.disk z hz
    exact hd.trans ((pow_le_of_le_one hδ.le hd₁ (Nat.ne_of_gt hn)).trans hd₂)
  · exact Finset.prod_congr rfl fun i _ => hp.exact_on _ ((occupation_le_level m i).trans hm)
  · have hbnd (i : Fin n) : |modeValue p (m i) - g (m i)| ≤ δ * growth b m := by
      apply (hp.error _).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt ((le_add_of_nonneg_left zero_le_one).trans (coord_le_shiftLevel m i)))
        hb.le)) hδ.le
    have hest := product_error hδ.le hd₁ (growth_one hb.le m) (fun i => hg (m i)) hbnd Finset.univ
    have hpow : growth b m ^ n = growth a m := by
      rw [growth, growth, ← Real.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hn'.ne']
    rw [Finset.card_univ,Fintype.card_fin,mul_pow, hpow] at hest
    exact hest.trans (by
      convert mul_le_mul_of_nonneg_right hd₃ (growth_pos a m).le using 1
      ring)

theorem filter_identity (hn : 0 < n) (hh : 0 < hbar) {a ε : ℝ} (ha : 0 < a)
    (R : ℝ) (he : 0 < ε) (l r : ℕ) :
    ∃ p, FilterFit hbar (fun _ : Occupation n => 1) a R ε l r p := by
  simpa only [Finset.prod_const_one] using
    filter_fit hn hh (g := fun _ => 1) (by simp) ha R he l r

theorem filter_vacuum (hn : 0 < n) (hh : 0 < hbar) {a ε : ℝ} (ha : 0 < a)
    (R : ℝ) (he : 0 < ε) (l r : ℕ) :
    ∃ p, FilterFit hbar (fun m : Occupation n => if m = 0 then 1 else 0) a R ε l r p := by
  have hv (m : Occupation n) :
      (∏ i, if m i = 0 then (1:ℝ) else 0) = if m = 0 then 1 else 0 := by
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
    rw [ite_eq_right hm]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simpa only [hv] using filter_fit hn hh (g := fun j => if j = 0 then 1 else 0)
    (fun j => by split <;> simp) ha R he l r

end QG.Oscillator
