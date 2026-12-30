import QG.Scalar.Scattering.LowerClock.LowerClockOrdinarySections
import QG.Scalar.Scattering.LowerClock.LowerClockGateSummable
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Uniform occupation summation of the lower ordinary width-one lift. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c}

private theorem lowerClock_ordinary_exp_bound {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (2 : ℝ)^(r+s) * Real.exp (-((r+s : ℕ) : ℝ)^3) ≤
      Real.exp (-(r : ℝ)) * Real.exp (-(s : ℝ)) := by
  have hpow : (2 : ℝ)^(r+s) ≤ Real.exp ((r+s : ℕ) : ℝ) := by
    rw [show ((r+s : ℕ) : ℝ) = ((r+s : ℕ) : ℝ) * 1 by simp, Real.exp_nat_mul]
    have hbase : (2 : ℝ) ≤ Real.exp 1 := by
      simpa only [one_add_one_eq_two] using (Real.add_one_le_exp (1 : ℝ))
    exact pow_le_pow_left₀ (by norm_num) hbase _
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hd' : (4 : ℝ) ≤ (r : ℝ) + (s : ℝ) := by exact_mod_cast (show 4 ≤ r+s by omega)
  nlinarith [mul_nonneg (show 0 ≤ (r : ℝ)+(s : ℝ)-2 by linarith)
    (sq_nonneg ((r : ℝ)+(s : ℝ))), sq_nonneg ((r : ℝ)+(s : ℝ)-1)]

private theorem lowerClock_occupation_sum_le (N : ℕ)
    (f g k : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hk : ∀ n, 0 ≤ k n)
    (hf' : Summable f) (hg' : Summable g) (hk' : Summable k) :
    (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a b-1),
      f (a-n) * g (b-n) * k n) ≤ (∑' r, f r) * (∑' s, g s) * ∑' n, k n := by
  let L := Finset.range (N+1)
  let Q := Finset.Icc 2 N ×ˢ Finset.Icc 2 N
  let S := Q.sigma (fun j => Finset.range (min j.1 j.2-1))
  let T := (L ×ˢ L) ×ˢ L
  let e (j : Sigma (fun _ : ℕ × ℕ => ℕ)) : (ℕ × ℕ) × ℕ := ((j.1.1-j.2,j.1.2-j.2),j.2)
  let F (j : (ℕ × ℕ) × ℕ) := f j.1.1 * g j.1.2 * k j.2
  have hS (j : Sigma (fun _ : ℕ × ℕ => ℕ)) (hj : j ∈ S) :
      j.1.1 ≤ N ∧ j.1.2 ≤ N ∧ j.2 < min j.1.1 j.1.2 - 1 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sigma.mp hj
    obtain ⟨h₃, h₄⟩ := Finset.mem_product.mp h₁
    exact ⟨(Finset.mem_Icc.mp h₃).2, (Finset.mem_Icc.mp h₄).2, Finset.mem_range.mp h₂⟩
  change (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N,
    ∑ n ∈ Finset.range (min a b-1), F ((a-n,b-n),n)) ≤ _
  rw [← Finset.sum_product', Finset.sum_sigma']
  calc
    _ ≤ ∑ j ∈ T, F j := by
      refine Finset.sum_le_sum_of_injOn e ?_ ?_ (fun _ _ => le_rfl) ?_
      · rintro ⟨⟨a,b⟩,n⟩ h₁ ⟨⟨a',b'⟩,n'⟩ h₂ he
        obtain ⟨_, _, hn⟩ := hS ⟨(a,b),n⟩ h₁
        obtain ⟨_, _, hn'⟩ := hS ⟨(a',b'),n'⟩ h₂
        change n < min a b - 1 at hn
        change n' < min a' b' - 1 at hn'
        change ((a-n,b-n),n) = ((a'-n',b'-n'),n') at he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨ha,hb⟩,rfl⟩ := he
        have : a = a' := by omega
        have : b = b' := by omega
        congr
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨ha, hb, hn⟩ := hS i hi
        simp only [T, L, e, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro j _ _
        exact mul_nonneg (mul_nonneg (hf _) (hg _)) (hk _)
    _ = (∑ r ∈ L, f r) * (∑ s ∈ L, g s) * ∑ n ∈ L, k n := by
      simp only [T, F, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      exact mul_le_mul
        (mul_le_mul (hf'.sum_le_tsum _ (fun _ _ => hf _)) (hg'.sum_le_tsum _ (fun _ _ => hg _))
          (Finset.sum_nonneg (fun _ _ => hg _)) (tsum_nonneg hf))
        (hk'.sum_le_tsum _ (fun _ _ => hk _)) (Finset.sum_nonneg (fun _ _ => hk _))
        (mul_nonneg (tsum_nonneg hf) (tsum_nonneg hg))

/-- The width-one band is bounded independently of the finite occupation
cutoff. The Gaussian spectator cap pays even the unspecialized lift coefficient. -/
theorem lowerClock_gatedOrdinaryBand_bound (p : Packets x) (d : ActiveBands.Data)
    (A : CollisionData) (hrows : LowerOrdinaryRows p A) (ϑ : LogMass.Cutoff)
    {B : ℝ} (hB : 0 < B) :
    ∃ C ≥ (0 : ℝ), ∀ N u v,
      let U := LowerClock.cut x B N u
      let V := LowerClock.cut x B N v
      ‖LowerClock.band p A ϑ d 0 N U V‖ ≤ C * ‖U‖ * ‖V‖ := by
  let F (r : ℕ) := Real.exp (-(r : ℝ))
  let G (n : ℕ) := (2 : ℝ)^n * (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n
  have hG (n : ℕ) : 0 ≤ G n := by
    dsimp only [G]
    positivity [(gateActiveCap_pos (c := c) hB n).le]
  let Q := (∑' r, F r) * (∑' s, F s) * ∑' n, G n
  let C := Q * (c.vertex * occupationRadialBound ϑ / 2)
  refine ⟨C, mul_nonneg (mul_nonneg (mul_nonneg (tsum_nonneg (fun _ => Real.exp_nonneg _))
    (tsum_nonneg (fun _ => Real.exp_nonneg _))) (tsum_nonneg hG))
    (by positivity [vertex_pos c, occupationRadialBound_nonneg ϑ]), ?_⟩
  intro N u v U V
  let K := c.vertex * occupationRadialBound ϑ / 2 * ‖U‖ * ‖V‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity [vertex_pos c, occupationRadialBound_nonneg ϑ]
  unfold LowerClock.band
  calc
    _ ≤ (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a b-1),
          F (a-n) * F (b-n) * G n) * K := by
      simp only [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      obtain ⟨r, hr⟩ : ∃ r, a-n = 2+r := ⟨a-n-2, by have := Finset.mem_range.mp hn; omega⟩
      obtain ⟨s, hs⟩ : ∃ s, b-n = 2+s := ⟨b-n-2, by have := Finset.mem_range.mp hn; omega⟩
      rw [hr, hs]
      refine (lowerClock_ordinarySections_bound p A hrows ϑ r s n N hB u v).2.trans ?_
      have hp := coefficient_le_exp_count (2+r) (2+s) n
      have he := lowerClock_ordinary_exp_bound (show 2 ≤ 2+r by omega) (show 2 ≤ 2+s by omega)
      have hcap : 0 ≤ (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n :=
        mul_nonneg (Nat.cast_nonneg _) (gateActiveCap_pos (c := c) hB n).le
      calc
        _ = (RadialForms.coefficient (2+r) (2+s) n * Real.exp (-↑(2+r+(2+s))^3)) *
          ((Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) * K := by dsimp only [K, U, V]; ring
        _ ≤ (((2 : ℝ)^(2+r+(2+s)) * Real.exp (-↑(2+r+(2+s))^3)) * (2 : ℝ)^n) *
          ((Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) * K := by
          rw [mul_right_comm ((2 : ℝ)^(2+r+(2+s))), ← pow_add]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) hcap) hK
        _ ≤ _ := by
          have hn : 0 ≤ (2 : ℝ)^n := by positivity
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hn) hcap) hK
          convert h using 1
          dsimp only [F, G]
          ring
    _ ≤ Q * K := mul_le_mul_of_nonneg_right
      (lowerClock_occupation_sum_le N F F G (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
        hG Real.summable_exp_neg_nat Real.summable_exp_neg_nat (lowerClock_summable_gate_weight c B hB)) hK
    _ = _ := by dsimp only [C, K]; ring

end QG.Scalar.Scattering
