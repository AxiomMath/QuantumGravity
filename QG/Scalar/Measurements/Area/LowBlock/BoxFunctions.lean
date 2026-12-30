import QG.Scalar.Measurements.Area.LowBlock.BoxApprox
import QG.Scalar.Measurements.Area.LowBlock.PositivePolynomial
import QG.Scalar.Measurements.Area.LowBlock.Transition
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound

/-! Smooth transitions, square roots, and reciprocals on polynomially scaled domains. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.LowBlock

open Set
open private smoothTransition_deriv_bounded from
  QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound

variable {ι A : Type*} {D : ℕ → A → Set (ι → ℝ)} {f g : A → (ι → ℝ) → ℝ}

/-- The input stays a polynomial distance above zero uniformly on the domain. -/
def PowerPositive (D : ℕ → A → Set (ι → ℝ)) (f : A → (ι → ℝ) → ℝ) : Prop :=
  ∃ c K : ℕ, ∀ N ≥ K, ∀ a x, x ∈ D N a → ((N : ℝ)^c)⁻¹ ≤ f a x

namespace PowerPositive

theorem add (hf : PowerPositive D f) (hg : PowerPositive D g) :
    PowerPositive D (fun a x => f a x + g a x) := by
  obtain ⟨c,K,hf⟩ := hf
  obtain ⟨d,L,hg⟩ := hg
  refine ⟨c,K+L,fun N hN a x hx => ?_⟩
  have h : 0 ≤ g a x := (by positivity : 0 ≤ ((N : ℝ)^d)⁻¹).trans (hg N (by omega) a x hx)
  exact (hf N (by omega) a x hx).trans (le_add_of_nonneg_right h)

theorem mul (hf : PowerPositive D f) (hg : PowerPositive D g) :
    PowerPositive D (fun a x => f a x * g a x) := by
  obtain ⟨c,K,hf⟩ := hf
  obtain ⟨d,L,hg⟩ := hg
  refine ⟨c+d,K+L,fun N hN a x hx => ?_⟩
  rw [pow_add, mul_inv]
  exact mul_le_mul (hf N (by omega) a x hx) (hg N (by omega) a x hx)
    (by positivity) ((by positivity : 0 ≤ ((N : ℝ)^c)⁻¹).trans (hf N (by omega) a x hx))

theorem sqrt (hf : PowerPositive D f) : PowerPositive D (fun a x => Real.sqrt (f a x)) := by
  obtain ⟨c,K,hf⟩ := hf
  refine ⟨c,K+1,fun N hN a x hx => Real.le_sqrt_of_sq_le ?_⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₁ : ((N : ℝ)^c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN₁)
  rw [pow_two]
  exact (mul_le_of_le_one_right (by positivity) h₁).trans (hf N (by omega) a x hx)

end PowerPositive

private theorem exp_le_inv_pow {N e : ℕ} (hN : (e+1).factorial ≤ N) :
    Real.exp (-(N : ℝ)) ≤ ((N : ℝ)^e)⁻¹ := by
  have hfac : (0 : ℝ) < ((e+1).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos (e+1)
  have hN' : (((e+1).factorial : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := hfac.trans_le hN'
  rw [Real.exp_neg]
  apply inv_anti₀ (pow_pos hN₀ _)
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) (Nat.cast_nonneg N) (e+1)
  refine le_trans ?_ h
  rw [le_div_iff₀ hfac, pow_succ]
  exact mul_le_mul_of_nonneg_left hN' (by positivity)

private def positiveInterval (e N : ℕ) : Set ℝ := Icc ((N : ℝ)^e)⁻¹ ((N : ℝ)^e)

private theorem perturbed_mem_positiveInterval (hf : PowerBound D f) (hp : PowerPositive D f) :
    ∃ e K : ℕ, ∀ N ≥ K, ∀ a x, x ∈ D N a → ∀ t : ℝ,
      |t-f a x| ≤ Real.exp (-(N : ℝ)) →
        f a x ∈ positiveInterval e N ∧ t ∈ positiveInterval e N := by
  obtain ⟨b,K,hf⟩ := hf
  obtain ⟨c,L,hp⟩ := hp
  let m := max b c
  let e := m+1
  refine ⟨e,K+L+(e+1).factorial+2,fun N hN a x hx t ht => ?_⟩
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hU : |f a x| ≤ (N : ℝ)^m := (hf N (by omega) a x hx).trans
    (pow_le_pow_right₀ hN₁ (le_max_left b c))
  have hL : ((N : ℝ)^m)⁻¹ ≤ f a x := (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hN₁ (le_max_right b c))).trans (hp N (by omega) a x hx)
  have hL' : 2*((N : ℝ)^e)⁻¹ ≤ ((N : ℝ)^m)⁻¹ := by
    dsimp [e]
    rw [pow_succ, mul_inv]
    calc
      _ = ((N : ℝ)^m)⁻¹*(2*(N : ℝ)⁻¹) := by ring
      _ ≤ ((N : ℝ)^m)⁻¹ := mul_le_of_le_one_right (by positivity)
        (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hN₂)
  have hU' : (N : ℝ)^m+1 ≤ (N : ℝ)^e := by
    dsimp [e]
    rw [pow_succ]
    have hpow : 1 ≤ (N : ℝ)^m := one_le_pow₀ hN₁
    nlinarith only [hpow, mul_le_mul_of_nonneg_left hN₂ (by positivity : 0 ≤ (N : ℝ)^m)]
  have hpow : 0 ≤ ((N : ℝ)^e)⁻¹ := by positivity
  have hδ := ht.trans (exp_le_inv_pow (e := e) (by omega))
  have hδ' := ht.trans (Real.exp_le_one_iff.mpr (by linarith : -(N : ℝ) ≤ 0))
  exact ⟨⟨by linarith, by linarith [le_abs_self (f a x)]⟩,
    ⟨by linarith [(abs_le.mp hδ).1], by linarith [(abs_le.mp hδ').2, le_abs_self (f a x)]⟩⟩

private theorem positive_scalar_approx (g : ℝ → ℝ)
    (hpoly : ∀ {L U : ℝ}, 0 < L → L ≤ U → ∀ j : ℕ, ∃ p : Polynomial ℝ,
      p.natDegree ≤ j+1 ∧ ∀ t ∈ Icc L U,
        |p.eval t-g t| ≤ max (Real.sqrt U) L⁻¹ * Real.exp (-(j : ℝ)*(L/U)))
    (e k : ℕ) :
    ∃ C K : ℕ, ∀ N ≥ K, ∃ p : Polynomial ℝ, p.natDegree ≤ N^C ∧
      ∀ t ∈ positiveInterval e N, |p.eval t-g t| ≤ Real.exp (-((N : ℝ)^k)) := by
  let jExp := k+2*e+2
  refine ⟨jExp+1,e+2,fun N hN => ?_⟩
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := by linarith
  let U := (N : ℝ)^e
  have hU₁ : 1 ≤ U := one_le_pow₀ (by linarith)
  have hU₀ : 0 < U := by linarith
  have hs : Real.sqrt U ≤ U := Real.sqrt_le_iff.mpr ⟨hU₀.le, by nlinarith⟩
  obtain ⟨p,hp,h⟩ := hpoly (L := U⁻¹) (U := U) (by positivity)
    ((inv_le_one_of_one_le₀ hU₁).trans hU₁) (N^jExp)
  refine ⟨p,hp.trans ?_,fun t ht => ?_⟩
  · rw [pow_succ N jExp, Nat.mul_comm]
    have hpow : 1 ≤ N^jExp := Nat.one_le_pow _ _ (by omega)
    have hmul : 2 * N^jExp ≤ N * N^jExp := Nat.mul_le_mul_right _ (by omega)
    omega
  · have ha := h t ht
    rw [inv_inv, max_eq_right hs] at ha
    have he : -((N^jExp : ℕ) : ℝ)*(U⁻¹/U) = -((N : ℝ)^(k+2)) := by
      rw [Nat.cast_pow]
      have he' : jExp = (k+2)+(e+e) := by dsimp [jExp]; omega
      rw [he', pow_add (N : ℝ) (k+2), pow_add (N : ℝ) e e]
      change -((N : ℝ)^(k+2)* (U*U))*(U⁻¹/U) = _
      field_simp
    rw [he] at ha
    exact ha.trans (exp_budget (c := e) hN)

namespace BoxApprox

private theorem positive_comp (hf : BoxApprox D f) (hp : PowerPositive D f) (g : ℝ → ℝ)
    (hpoly : ∀ {L U : ℝ}, 0 < L → L ≤ U → ∀ j : ℕ, ∃ p : Polynomial ℝ,
      p.natDegree ≤ j+1 ∧ ∀ t ∈ Icc L U,
        |p.eval t-g t| ≤ max (Real.sqrt U) L⁻¹ * Real.exp (-(j : ℝ)*(L/U)))
    (hval : ∀ U ≥ 1, ∀ t ∈ Icc U⁻¹ U, |g t| ≤ U)
    (hlip : ∀ U ≥ 1, ∀ s ∈ Icc U⁻¹ U, ∀ t ∈ Icc U⁻¹ U, |g t-g s| ≤ U^2*|t-s|) :
    BoxApprox D (fun a x => g (f a x)) := by
  obtain ⟨e,K,hI⟩ := perturbed_mem_positiveInterval hf.1 hp
  have hN₁ {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ)^e :=
    one_le_pow₀ (by exact_mod_cast hN)
  refine hf.comp g (positiveInterval e) ⟨e,K+1,fun N hN a x hx => ?_⟩
    (positive_scalar_approx g hpoly e) ⟨e*2,K+1,fun N hN a x hx t ht => ?_⟩
  · exact hval _ (hN₁ (by omega)) _ (hI N (by omega) a x hx (f a x)
      (by rw [sub_self,abs_zero]; positivity)).1
  · have h := hI N (by omega) a x hx t ht
    exact ⟨h.2, by rw [pow_mul]; exact hlip _ (hN₁ (by omega)) _ h.1 _ h.2⟩

theorem sqrt (hf : BoxApprox D f) (hp : PowerPositive D f) :
    BoxApprox D (fun a x => Real.sqrt (f a x)) := by
  apply hf.positive_comp hp Real.sqrt
  · intro L U hL hLU j
    obtain ⟨p,hp,h⟩ := exists_sqrtPolynomial hL hLU j
    exact ⟨p,hp,fun t ht => (h t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
  · intro U hU t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, ht.2.trans (by nlinarith)⟩
  · intro U hU s hs t ht
    have hU₀ : 0 < U := by linarith
    have hL : (0 : ℝ) < U⁻¹ := by positivity
    have hs₀ := hL.trans_le hs.1
    have ht₀ := hL.trans_le ht.1
    have hsq : (U⁻¹)^2 ≤ U⁻¹ := by
      rw [pow_two]
      exact mul_le_of_le_one_right hL.le (inv_le_one_of_one_le₀ hU)
    have hsqrt : U⁻¹ ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (hsq.trans hs.1)
    have hden : U⁻¹ ≤ Real.sqrt t+Real.sqrt s := hsqrt.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    have hpos := hL.trans_le hden
    have he : (Real.sqrt t-Real.sqrt s)*(Real.sqrt t+Real.sqrt s) = t-s := by
      nlinarith only [Real.sq_sqrt hs₀.le, Real.sq_sqrt ht₀.le]
    have habs := congrArg abs he
    rw [abs_mul, abs_of_pos hpos] at habs
    calc
      _ = |t-s| * (Real.sqrt t+Real.sqrt s)⁻¹ := by
        rw [← habs, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ |t-s| * U := mul_le_mul_of_nonneg_left
        (by simpa only [inv_inv] using inv_anti₀ hL hden) (abs_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

theorem inv (hf : BoxApprox D f) (hp : PowerPositive D f) :
    BoxApprox D (fun a x => (f a x)⁻¹) := by
  apply hf.positive_comp hp Inv.inv
  · intro L U hL hLU j
    obtain ⟨p,hp,h⟩ := exists_inversePolynomial hL hLU j
    exact ⟨p,hp,fun t ht => (h t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩
  · intro U hU t ht
    have hL : (0 : ℝ) < U⁻¹ := by positivity
    rw [abs_of_pos (inv_pos.mpr (hL.trans_le ht.1))]
    simpa only [inv_inv] using inv_anti₀ hL ht.1
  · intro U hU s hs t ht
    have hL : (0 : ℝ) < U⁻¹ := by positivity
    have hs₀ := hL.trans_le hs.1
    have ht₀ := hL.trans_le ht.1
    have hb := mul_le_mul ht.1 hs.1 hL.le ht₀.le
    have hi := inv_anti₀ (mul_pos hL hL) hb
    have hi' : (t*s)⁻¹ ≤ U^2 := by simpa only [mul_inv, inv_inv, pow_two] using hi
    rw [inv_sub_inv ht₀.ne' hs₀.ne', abs_div, abs_of_pos (mul_pos ht₀ hs₀), abs_sub_comm s t,
      div_eq_mul_inv, mul_comm |t-s|]
    exact mul_le_mul_of_nonneg_right hi' (abs_nonneg _)

theorem transition (hf : BoxApprox D f) :
    BoxApprox D (fun a x => Real.smoothTransition (f a x)) := by
  obtain ⟨b,K,hbf⟩ := hf.1
  obtain ⟨C,_,hC⟩ := smoothTransition_deriv_bounded
  obtain ⟨L,hL⟩ := exists_nat_ge C
  let I (N : ℕ) : Set ℝ := {t | |t| ≤ (N : ℝ)^(b+1)}
  refine hf.comp _ I ⟨0,0,fun N _ a x _ => ?_⟩ ?_
    ⟨1,K+L+2,fun N hN a x hx t ht => ?_⟩
  · rw [pow_zero, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · intro k
    let e := max (b+1) (k+1)
    refine ⟨e*43,1024,fun N hN => ?_⟩
    have hN₀ : 0 < N := by omega
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have he₀ : 1 ≤ e := (by omega : 1 ≤ b+1).trans (le_max_left _ _)
    obtain ⟨p,hp,h⟩ := exists_smoothTransitionPolynomial
      (N := N^e) (hN.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hN₀ he₀))
    refine ⟨p,hp.trans_eq (by rw [pow_mul]),fun t ht => ?_⟩
    have hte : |t| ≤ ((N^e : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact ht.trans (pow_le_pow_right₀ hN₁ (le_max_left _ _))
    refine (h t hte).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hN₁ ((by omega : k ≤ k+1).trans (le_max_right _ _))
  · have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have hN₁ : (1 : ℝ) ≤ N := by linarith
    refine ⟨?_, ?_⟩
    · have h := abs_add_le (t-f a x) (f a x)
      rw [sub_add_cancel] at h
      have hs := ht.trans (Real.exp_le_one_iff.mpr (by linarith : -(N : ℝ) ≤ 0))
      have hz := hbf N (by omega) a x hx
      change |t| ≤ (N : ℝ)^(b+1)
      rw [pow_succ]
      have hb : 1 ≤ (N : ℝ)^b := one_le_pow₀ hN₁
      nlinarith only [h, hs, hz, hb, mul_le_mul_of_nonneg_left hN₂ (by positivity : 0 ≤ (N : ℝ)^b)]
    · have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (s := Set.univ) (f := Real.smoothTransition)
        (fun _ _ => Real.smoothTransition.contDiff.differentiable_one.differentiableAt)
        (fun y _ => by simpa only [Real.norm_eq_abs] using hC y)
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ (f a x)) (mem_univ t)
      simp only [Real.norm_eq_abs] at hlip
      rw [pow_one]
      exact hlip.trans (mul_le_mul_of_nonneg_right (hL.trans
        (by exact_mod_cast (show L ≤ N by omega))) (abs_nonneg _))

end BoxApprox

end QG.Scalar.Measurements.Area.LowBlock
