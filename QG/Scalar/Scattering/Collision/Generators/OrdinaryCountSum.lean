import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A summable arity majorant bounds the entire finite-occupation lift. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private def sectorNorm (u : x.H.E) (k : ℕ) : ℝ :=
  ‖x.F.number.P {((k : ℕ) : ℝ)} u‖

private theorem sectorNorm_sq_hasSum (u : x.H.E) :
    HasSum (fun k : ℕ => sectorNorm u k ^ 2) (‖u‖^2) := by
  have h := Complex.reCLM.hasSum (x.F.inner u u)
  change HasSum (fun k => (sectorInner (x.F.wave k u) (x.F.wave k u)).re)
    (Complex.re ⟪u, u⟫_ℂ) at h
  simp only [sectorInner_projected] at h
  have hnorm : Complex.re ⟪u, u⟫_ℂ = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rw [hnorm] at h
  exact h

private theorem sum_shifted_sector_norms_le (L : Finset ℕ) (r s : ℕ) (u v : x.H.E) :
    (∑ n ∈ L, sectorNorm u (r+n) * sectorNorm v (s+n)) ≤ ‖u‖ * ‖v‖ := by
  have hsq (w : x.H.E) (a : ℕ) : (∑ n ∈ L, sectorNorm w (a+n)^2) ≤ ‖w‖^2 := by
    rw [← (sectorNorm_sq_hasSum w).tsum_eq,
      ← Finset.sum_image (f := fun n : ℕ => sectorNorm w n ^ 2) (g := fun n => a+n)
        (fun _ _ _ _ h => Nat.add_left_cancel h)]
    exact (sectorNorm_sq_hasSum w).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  calc
    _ ≤ (∑ n ∈ L, sectorNorm u (r+n)^2) * (∑ n ∈ L, sectorNorm v (s+n)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ‖u‖^2 * ‖v‖^2 := mul_le_mul (hsq u r) (hsq v s) (by positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

/-- Sum the individual lifted entry norms over the exact occupation
domain, with a constant independent of the occupation cutoff. -/
theorem sum_norm_lifted_le_of_arity_bound (p : Packets x) (M : BlockLaw)
    (N : ℕ) (u v : x.H.E) (C : ℕ × ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hs : Summable C)
    (hentry : ∀ r s n, ‖lifted p M r s n u v‖ ≤
      C (r,s) * ‖x.F.number.P {((r+n : ℕ) : ℝ)} u‖ *
        ‖x.F.number.P {((s+n : ℕ) : ℝ)} v‖) :
    (∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
      ∑ n ∈ Finset.range (min a b+1), ‖lifted p M (a-n) (b-n) n u v‖) ≤
      (∑' i, C i) * ‖u‖ * ‖v‖ := by
  let L := Finset.range (N+1)
  let Q := L ×ˢ L
  let S := Q.sigma (fun j => Finset.range (min j.1 j.2+1))
  let T := Q ×ˢ L
  let f (j : (ℕ × ℕ) × ℕ) : ℝ :=
    C j.1 * (sectorNorm u (j.1.1+j.2) * sectorNorm v (j.1.2+j.2))
  let e (j : Sigma (fun _ : ℕ × ℕ => ℕ)) : (ℕ × ℕ) × ℕ :=
    ((j.1.1-j.2,j.1.2-j.2),j.2)
  have hf (j : (ℕ × ℕ) × ℕ) : 0 ≤ f j :=
    mul_nonneg (hC _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcases (j : Sigma (fun _ : ℕ × ℕ => ℕ)) (hj : j ∈ S) :
      j.1.1 ≤ N ∧ j.1.2 ≤ N ∧ j.2 ≤ j.1.1 ∧ j.2 ≤ j.1.2 := by
    simpa [S, Q, L, Nat.lt_succ_iff, le_min_iff, and_assoc] using hj
  change (∑ a ∈ L, ∑ b ∈ L, ∑ n ∈ Finset.range (min a b+1),
    ‖lifted p M (a-n) (b-n) n u v‖) ≤ _
  rw [← Finset.sum_product', Finset.sum_sigma']
  calc
    _ ≤ ∑ j ∈ T, f j := by
      refine Finset.sum_le_sum_of_injOn e ?_ ?_ ?_ (fun j _ _ => hf j)
      · rintro ⟨⟨a,b⟩,n⟩ hj ⟨⟨a',b'⟩,n'⟩ hj' he
        have ⟨_, _, hna, hnb⟩ : a ≤ N ∧ b ≤ N ∧ n ≤ a ∧ n ≤ b :=
          hcases ⟨(a,b),n⟩ hj
        have ⟨_, _, hna', hnb'⟩ : a' ≤ N ∧ b' ≤ N ∧ n' ≤ a' ∧ n' ≤ b' :=
          hcases ⟨(a',b'),n'⟩ hj'
        change ((a-n,b-n),n) = ((a'-n',b'-n'),n') at he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨ha,hb⟩,rfl⟩ := he
        have ha' : a = a' := by
          rw [← Nat.sub_add_cancel (show n ≤ a from hna), ha,
            Nat.sub_add_cancel (show n ≤ a' from hna')]
        have hb' : b = b' := by
          rw [← Nat.sub_add_cancel (show n ≤ b from hnb), hb,
            Nat.sub_add_cancel (show n ≤ b' from hnb')]
        subst a'
        subst b'
        rfl
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hia, hib, hin, _⟩ := hcases i hi
        simp only [T, Q, L, e, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro j _
        simpa only [e, f, sectorNorm, mul_assoc] using hentry (j.1.1-j.2) (j.1.2-j.2) j.2
    _ ≤ (∑ j ∈ Q, C j) * (‖u‖ * ‖v‖) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [f]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_shifted_sector_norms_le L j.1 j.2 u v) (hC j)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun j _ => hC j)) (by positivity)

theorem norm_liftElement_le_of_arity_bound (p : Packets x) (M : BlockLaw)
    (N : ℕ) (u v : x.H.E) (C : ℕ × ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hs : Summable C)
    (hentry : ∀ r s n, ‖lifted p M r s n u v‖ ≤
      C (r,s) * ‖x.F.number.P {((r+n : ℕ) : ℝ)} u‖ *
        ‖x.F.number.P {((s+n : ℕ) : ℝ)} v‖) :
    ‖liftElement p M N u v‖ ≤ (∑' i, C i) * ‖u‖ * ‖v‖ := by
  refine (le_trans ?_ (sum_norm_lifted_le_of_arity_bound p M N u v C hC hs hentry))
  unfold liftElement
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _)

end QG.Scalar.Scattering
