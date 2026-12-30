import QG.Scalar.Scattering.LateTime.Groups.LatePositiveSharp

/-! A common summable angular majorant at the full active degree. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

variable {c : Constants} {x : Realized c}

private theorem late_reindex_price {C M B : ℝ} {j k b q : ℕ} (w : ℕ)
    (hC : 0 ≤ C) (hM : C ≤ M) (hB : 0 < B) (hq : b ≤ q) (hj : j ≤ 2*k+2) :
    C * B^w * (1+|Real.log B|)^b / ((k:ℝ)+1)^2 ≤
      9 * M * (B^w * (1+|Real.log B|)^q) / ((j:ℝ)+1)^2 := by
  have h := hC.trans hM
  have hkj : (j:ℝ)+1 ≤ 3*((k:ℝ)+1) := by
    have hk : j+1 ≤ 3*(k+1) := by omega
    exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ M * B^w * (1+|Real.log B|)^q * (3*((k:ℝ)+1))^2 := by
      gcongr
      exact le_add_of_nonneg_right (abs_nonneg _)
    _ = _ := by ring

/-- Every fixed active triple admits the sharp weight on all bands
at once, including the unweighted ordinary entry at band zero. -/
theorem late_sharp_lift (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (m l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ q : ℕ, ∀ᶠ B in 𝓝[>] (0 : ℝ), ∀ j : ℕ,
      ∃ H : LateLift p (block d A c j (2+m) (2+l)) B n,
        H.price ≤ C * (B^(2+m+l) * (1+|Real.log B|)^q) / ((j:ℝ)+1)^2 := by
  obtain ⟨C,hC,b,hpos⟩ := late_positive_sharp p d A hA hS
  obtain ⟨D,hD,e,hord⟩ := late_ordinary_sharp p A d m l n
  have hM : 0 ≤ max C D := hC.trans (le_max_left _ _)
  refine ⟨9 * max C D,by positivity,max b e,?_⟩
  filter_upwards [hpos,hord,Ioo_mem_nhdsGT one_pos] with B h₁ h₀ hB
  rintro (_ | j)
  · obtain ⟨H,hH⟩ := h₀
    refine ⟨H,hH.trans ?_⟩
    simpa only [Nat.cast_zero,zero_add,one_pow,div_one,mul_assoc] using
      late_reindex_price (2+m+l) hD (le_max_right C D) hB.1
        (le_max_right b e) (j := 0) (k := 0) (by decide)
  · obtain ⟨k,hk⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j/2,by omega⟩
    obtain ⟨⟨H,hH⟩,⟨H',hH'⟩⟩ := h₁ m l n k
    rcases hk with rfl | rfl
    · exact ⟨H,hH.trans (late_reindex_price _ hC (le_max_left C D) hB.1
        (le_max_left b e) (by omega))⟩
    · exact ⟨H',hH'.trans (late_reindex_price _ hC (le_max_left C D) hB.1
        (le_max_left b e) (by omega))⟩

/-- The angular lift can be chosen with *total* price bounded by
the same power of energy and logarithm. -/
theorem late_sharp_sum (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (m l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ q : ℕ, ∀ᶠ B in 𝓝[>] (0 : ℝ),
      ∃ H : ∀ j, LateLift p (block d A c j (2+m) (2+l)) B n,
        Summable (fun j => (H j).price) ∧
        (∑' j, (H j).price) ≤ C * (B^(2+m+l) * (1+|Real.log B|)^q) := by
  obtain ⟨C,hC,q,h⟩ := late_sharp_lift p d A hA hS m l n
  let f (j : ℕ) := 1 / ((j:ℝ)+1)^2
  have hf : Summable f := by
    simpa only [f,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
  have hsum : 0 ≤ ∑' j, f j := tsum_nonneg fun j => div_nonneg zero_le_one (sq_nonneg _)
  refine ⟨C * ∑' j, f j,mul_nonneg hC hsum,q,?_⟩
  filter_upwards [h] with B hb
  choose H hH using hb
  let R := B^(2+m+l) * (1+|Real.log B|)^q
  have hprice (j : ℕ) : (H j).price ≤ C * R * f j := by
    rw [show C * R * f j = C * R / ((j:ℝ)+1)^2 from by unfold f; ring]
    exact hH j
  have hs := hf.mul_left (C*R)
  have hs' := hs.of_nonneg_of_le (fun j => (H j).nonneg) hprice
  refine ⟨H,hs',(hs'.tsum_le_tsum hprice hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  unfold R
  ring

end QG.Scalar.Scattering
