import QG.Scalar.Fields.Returns.Sharp.SharpAppendedSector
import QG.Scalar.Fields.Occupation.Rounding

/-! A bounded number of appended soft legs cannot restore the principal
rounded-energy guard on the no-hard high occupation packet. -/
noncomputable section

open Set MeasureTheory Filter
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

variable {c : Constants} {x : Realized c}

/-- The square of the rounded energy is at most twice the occupation
count times the rounded second moment, when each leg has energy at most one. -/
theorem sharp_guard_secondMoment {n : ℕ} (k : Shell n)
    (hsmall : ∀ j, frequency c (k j) ≤ 1) :
    (Guard.A c k)^2 ≤ 2*(n : ℝ)*Guard.B c k := by
  let f (j : Fin n) := rounded (frequency c (k j))
  have h₀ (j : Fin n) : 0 ≤ f j := rounded_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have h₁ (j : Fin n) : f j ≤ 1 :=
    (rounded_bounds (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2.1.trans (hsmall j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hm : (∑ j, (f j)^2) ≤ 2*Guard.B c k := by
    unfold Guard.B sumEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    change (f j)^2 ≤ 2*((f j)^2/(1+f j))
    rw [← mul_div_assoc, le_div_iff₀ (by linarith [h₀ j] : 0 < 1+f j)]
    calc
      _ ≤ (f j)^2 * 2 := mul_le_mul_of_nonneg_left (by linarith [h₁ j]) (sq_nonneg _)
      _ = _ := mul_comm _ _
  exact hcs.trans ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)).trans_eq (by ring))

/-- Exact rejection of the principal guard. It is uniform in the selector,
band schedule, momentum, and cutoff floor. -/
theorem sharp_guard_rejected {n : ℕ} (k : Shell n)
    (hsmall : ∀ j, frequency c (k j) ≤ 1) (hA : 0 < Guard.A c k)
    (hn : 2*(n : ℝ) < (Guard.A c k)^(5/4 : ℝ))
    (s : Schedule) (base J : ℝ) : ¬ Guard.sharp c s base J k := by
  intro h
  have hb : Guard.B c k ≤ (Guard.A c k)^(3/4 : ℝ) := by linarith [h.2.1]
  have he : (Guard.A c k)^2 = (Guard.A c k)^(5/4 : ℝ)*(Guard.A c k)^(3/4 : ℝ) := by
    rw [← Real.rpow_add hA, show (5/4 : ℝ) + 3/4 = 2 by norm_num, Real.rpow_two]
  have hc := (sharp_guard_secondMoment k hsmall).trans
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(n : ℝ)))
  rw [he] at hc
  exact (mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hA _)).not_ge hc

/-- From `D ≥ K a^(5/3)` and `N ≤ C a²`, the principal guard fails
uniformly for large `a` as soon as the fixed appended annulus lies below
one and the scalar packet is sufficiently soft. -/
theorem sharp_guard_eventually_rejected {C K : ℝ} (hK : 0 < K) :
    ∀ᶠ a : ℝ in atTop, ∀ (n : ℕ) (k : Shell n),
      (n : ℝ) ≤ C*a^2 → K*a^(5/3 : ℝ) ≤ Body.energy c k →
      (∀ j, frequency c (k j) ≤ 1) →
      ∀ (s : Schedule) (base J : ℝ), ¬ Guard.sharp c s base J k := by
  let ρ := (64/65 : ℝ)^16
  have hρ : 0 < ρ := by norm_num [ρ]
  let α := (ρ*K)^(5/4 : ℝ)
  have hα : 0 < α := Real.rpow_pos_of_pos (mul_pos hρ hK) _
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (show 0 < (1/12:ℝ) by norm_num)).eventually_gt_atTop (2*C/α)]
    with a ha hlarge n k hn hd hsmall s base J
  have hround : ρ * Body.energy c k ≤ Guard.A c k := by
    unfold Body.energy Guard.A sumEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (rounded_bounds
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  have hlow : ρ*K*a^(5/3 : ℝ) ≤ Guard.A c k := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hd hρ.le).trans hround
  have hpos : 0 < ρ*K*a^(5/3 : ℝ) := by positivity
  have hA := hpos.trans_le hlow
  have ha₂ : (0:ℝ) < a^2 := by positivity
  have hN : 2*(n : ℝ) ≤ (2*C)*a^2 := by nlinarith only [hn]
  apply sharp_guard_rejected k hsmall hA _ s base J
  calc
    _ ≤ (2*C)*a^2 := hN
    _ < (α*a^(1/12 : ℝ))*a^2 :=
      mul_lt_mul_of_pos_right (by
        have h := (div_lt_iff₀ hα).mp hlarge
        simpa only [mul_comm] using h) ha₂
    _ = (ρ*K*a^(5/3 : ℝ))^(5/4 : ℝ) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ ρ*K) (by positivity : 0 ≤ a^(5/3 : ℝ)),
        ← Real.rpow_mul ha.le, show (5/3 : ℝ)*(5/4)=25/12 by norm_num, mul_assoc]
      change α * (a^(1/12 : ℝ)*a^2) = α*a^(25/12 : ℝ)
      have he : a^(1/12 : ℝ)*a^2 = a^(25/12 : ℝ) := by
        rw [← Real.rpow_two a, ← Real.rpow_add ha]
        congr 1
        ring
      rw [he]
    _ ≤ _ := Real.rpow_le_rpow hpos.le hlow (by norm_num)

/-- The installed `Pg` really annihilates any supported vector failing the
principal selection, even though its formula uses a further projection. -/
theorem sharp_principal_projection_zero {s : Schedule} {J : ℝ} (D : Guard.Cut x s J)
    {v : x.H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ¬ Guard.sharp c s D.base J k) : D.Pg v = 0 := by
  have hp : Body.project D.Pg := ⟨D.region.1,D.region.2.1⟩
  apply projection_annihilates_of_inner hp
  apply inner_eq_zero_of_wave_disjoint
  intro n
  filter_upwards [hv n,D.region.2.2 v n] with k hk hpk
  intro σ hσ
  exact congrFun (hpk.trans (ite_eq_right (hk σ hσ))) σ

/-- Bounded-count annular appends to the no-hard body are outside the
installed principal cut uniformly in the guard schedule and threshold. -/
theorem sharp_append_principal_projection_zero {b : Radius} (p : Body.Calibration b)
    {C δ e : ℝ} (he : e ≤ 1) :
    ∀ᶠ a : ℝ in atTop, ∀ {n l : ℕ}, 0 < l → (↑(n+3+l) : ℝ) ≤ C*a^2 →
      2*a^(-1/4 : ℝ) < δ^2/2 → 2*a^(-1/4 : ℝ) ≤ e →
      ∀ (h : Space3 → Sector n) (g : Sector l),
      (∀ k σ, g k σ ≠ 0 → ∀ j, σ j ≠ sc ∧ frequency c (k j) ∈ Icc δ e) →
      ∀ {v : x.H.E} (z : ℂ),
      (∀ m, m ≠ n+3+l → x.F.wave m v =ᵐ[volume] 0) →
      (x.F.wave (n+3+l) v =ᵐ[volume]
        z • appendSector (Body.sectionWave p x a false false (Ici (a/2)) h) g) →
      ∀ {s : Schedule} {J : ℝ} (D : Guard.Cut x s J), D.Pg v = 0 := by
  let K := (2*p.κ)^(-(8/3) : ℝ)
  have hκ := p.price.1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), sharp_guard_eventually_rejected (c := c) (C := C) hK]
    with a ha hguard n l hl hcount hsmall hcap h g hg v z hzero hw s J D
  apply sharp_principal_projection_zero D
  intro m
  by_cases hm' : m = n+3+l
  · subst m
    filter_upwards [sharp_append_vector_support p hl ha hsmall hcap h g hg z hzero hw (n+3+l)]
      with k hk σ hn
    have hE := (hk σ hn).2.2
    have hD : K*a^(5/3 : ℝ) ≤ Body.energy c k := by
      change K*a^(5/3 : ℝ) ≤ sumEnergy c k id
      rw [← freeTotal_div_mass]
      exact (le_div_iff₀ hm).mpr (by simpa only [K, mul_comm c.mass, mul_assoc] using hE)
    exact hguard _ k hcount hD (fun j => ((hk σ hn).2.1 j).trans he) s D.base J
  · filter_upwards [hzero m hm'] with k hk σ hn
    exact (hn (congrFun hk σ)).elim

end QG.Scalar.Fields
