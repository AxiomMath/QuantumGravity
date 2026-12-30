import QG.ScalarModel.BlackHoles.Binding
import QG.ScalarModel.BlackHoles.Cells

/-! Energy and one-leg bounds on the actual no-hard body section. -/
noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

variable {c : Constants} {x : Realized c} {b : Radius} (p : Body.Calibration b)

private theorem marker_upper {a h : ℝ} (ha : 1 ≤ a)
    (hm : Body.marker a false h ≠ 0) : h ≤ 2*a^(-1/4 : ℝ) := by
  have ha₀ : 0 < a := by linarith
  have harg : |20*a^(3/4 : ℝ) * (h-a^(-1/2 : ℝ))| < 1 := by
    by_contra! hh
    apply hm
    have he : Body.marker a false h = baseBump (20*a^(3/4 : ℝ) * (h-a^(-1/2 : ℝ))) := by
      simp [Body.marker]
    rw [he, baseBump, ite_eq_right (not_lt_of_ge hh)]
  have hp : 0 < 20*a^(3/4 : ℝ) := by positivity
  have hb := (mul_lt_mul_iff_right₀ hp).mp
    (show (20*a^(3/4 : ℝ)) * (h-a^(-1/2 : ℝ)) <
      (20*a^(3/4 : ℝ)) * (20*a^(3/4 : ℝ))⁻¹ by
      rw [mul_inv_cancel₀ hp.ne']
      exact (abs_lt.mp harg).2)
  have hε : (20*a^(3/4 : ℝ))⁻¹ ≤ a^(-1/4 : ℝ) := by
    rw [mul_inv, ← Real.rpow_neg ha₀.le]
    have he : a^(-(3/4) : ℝ) ≤ a^(-1/4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
    nlinarith [Real.rpow_nonneg ha₀.le (-(3/4) : ℝ)]
  have hm₀ : a^(-1/2 : ℝ) ≤ a^(-1/4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  linarith

private theorem noHard_frequency_upper {n : ℕ} {a : ℝ} (ha : 1 ≤ a)
    {q : Space3} {k : Shell n} {σ : Spins n}
    (hrow : Body.row p c a false false q k σ) (i : Fin n) :
    frequency c (k i) ≤ a^(-1/4 : ℝ) := by
  rcases hrow.2.2.2.2.1 i with h | h | h
  · exact h.2.trans (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
  · exact h.2
  rcases h.2 with hb | ⟨hc,_⟩
  · have hz : Body.num c k (Body.hardBand a) = 0 := hrow.2.2.2.2.2.2.2.1
    unfold Body.num at hz
    exact False.elim ((Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩).ne' hz)
  · exact Bool.noConfusion hc

private theorem section_normal_energy_lower {n : ℕ} {a : ℝ} (ha₁ : 1 < a)
    {k : Shell n} (hprice : a/2 ≤ Body.price p c a false k) :
    (2*p.κ)^(-(8/3) : ℝ) * a^(5/3 : ℝ) ≤ Body.energy c k := by
  have ha : 0 < a := zero_lt_one.trans ha₁
  let d := Body.bandSum c k (Body.low a) + Body.bandSum c k (Body.filling a)
  have hκ := p.price.1
  have hfg (i : Fin n) : 0 ≤ frequency c (k i) := by exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hd : 0 ≤ d := by
    unfold d Body.bandSum
    exact add_nonneg (Finset.sum_nonneg fun i _ => by split <;> first | exact hfg i | exact le_rfl)
      (Finset.sum_nonneg fun i _ => by split <;> first | exact hfg i | exact le_rfl)
  have hdE : d ≤ Body.energy c k := by
    unfold d Body.bandSum Body.energy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h₁ : frequency c (k i) ∈ Body.low a <;>
      by_cases h₂ : frequency c (k i) ∈ Body.filling a
    · have hh := Real.rpow_lt_rpow_of_exponent_lt ha₁ (by norm_num : (-3/4:ℝ) < -2/5)
      exact (not_lt_of_ge (h₂.1.trans h₁.2) hh).elim
    · simp [h₁,h₂]
    · simp [h₁,h₂]
    · simpa [h₁,h₂] using hfg i
  have hp' : a/(2*p.κ) ≤ (a*d)^(3/8 : ℝ) := by
    have he : Body.price p c a false k = p.κ * (a*d)^(3/8 : ℝ) := by
      simp [d, Body.price, Body.charge, Body.kappa]
    rw [he] at hprice
    apply (div_le_iff₀ (mul_pos two_pos hκ)).mpr
    nlinarith only [hprice]
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ a/(2*p.κ)) hp'
    (by norm_num : 0 ≤ (8/3 : ℝ))
  rw [← Real.rpow_mul (mul_nonneg ha.le hd), show (3/8 : ℝ)*(8/3) = 1 by norm_num,
    Real.rpow_one, Real.div_rpow ha.le (by positivity)] at he
  refine le_trans ?_ hdE
  apply (le_of_mul_le_mul_left ?_ ha)
  calc
    a * ((2*p.κ)^(-(8/3) : ℝ) * a^(5/3 : ℝ)) =
        a^(8/3 : ℝ) / (2*p.κ)^(8/3 : ℝ) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 2*p.κ)]
      have hpow : a * a^(5/3 : ℝ) = a^(8/3 : ℝ) := by
        calc
          _ = a^(1 : ℝ) * a^(5/3 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add ha]; congr 1; ring
      calc
        _ = (a * a^(5/3 : ℝ)) * ((2*p.κ)^(8*3⁻¹ : ℝ))⁻¹ := by ring
        _ = _ := by rw [hpow]; exact (div_eq_mul_inv _ _).symm
    _ ≤ a*d := he

/-- In a nonzero component of the actual unshifted no-hard section the
legs are soft, while the whole free energy is large. -/
theorem noHard_section_outer_support_of_window {n : ℕ} {a : ℝ} (ha : 1 < a)
    {U : Set ℝ} (hU : U ⊆ Ici (a/2)) (g : Space3 → Sector n) (k : Shell (n+3)) (σ : Spins (n+3))
    (hw : Body.sectionWave p x a false false U g k σ ≠ 0) :
    (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
      (2*p.κ)^(-(8/3) : ℝ) * a^(5/3 : ℝ) ≤ Body.energy c k := by
  unfold Body.sectionWave at hw
  have hterm := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨τ,_,hτ⟩ := hterm
  dsimp only at hτ
  let y := fun i : Fin 3 => τ (Fin.natAdd n i)
  let z := fun i : Fin n => τ (Fin.castAdd 3 i)
  let q := c.length • ∑ i, k (y i)
  have hcond : (∀ i, σ (y i) = sc) ∧ Body.row p c a false false q (k ∘ z) (σ ∘ z) ∧
      Body.price p c a false (k ∘ z) ∈ U := by
    by_contra h
    rw [ite_eq_right h] at hτ
    exact hτ rfl
  rw [ite_eq_left hcond] at hτ
  have hm (i : Fin 3) : Body.marker a false (frequency c (k (y i))) ≠ 0 := by
    intro hz
    apply hτ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, Complex.ofReal_zero, zero_mul]
  constructor
  · intro j
    have ht (i : Fin (n+3)) (he : τ i = j) :
        frequency c (k j) ≤ 2 * a^(-1/4 : ℝ) := by
      refine Fin.addCases (fun l e => ?_) (fun l e => ?_) i he
      · have hzl : z l = j := e
        rw [← hzl]
        have hh : frequency c (k (z l)) ≤ a^(-1/4 : ℝ) :=
          noHard_frequency_upper p ha.le hcond.2.1 l
        linarith [Real.rpow_nonneg (zero_le_one.trans ha.le) (-1/4 : ℝ)]
      · have hyl : y l = j := e
        rw [← hyl]
        exact marker_upper ha.le (hm l)
    exact ht (τ.symm j) (τ.apply_symm_apply j)
  · have htotal : Body.energy c k = Body.energy c (k ∘ z) + ∑ i : Fin 3, frequency c (k (y i)) := by
      unfold Body.energy
      rw [← Equiv.sum_comp τ (fun i => frequency c (k i)), Fin.sum_univ_add]
      rfl
    rw [htotal]
    refine le_trans (section_normal_energy_lower p ha (hU hcond.2.2)) ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem noHard_section_outer_support {n : ℕ} {a : ℝ} (ha : 1 < a)
    (g : Space3 → Sector n) (k : Shell (n+3)) (σ : Spins (n+3))
    (hw : Body.sectionWave p x a false false (Ici (a/2)) g k σ ≠ 0) :
    (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
      (2*p.κ)^(-(8/3) : ℝ) * a^(5/3 : ℝ) ≤ Body.energy c k :=
  noHard_section_outer_support_of_window p ha Subset.rfl g k σ hw

end QG.Scalar.Fields
