import QG.Scalar.Measurements.Stations.Recovery.OuterCodePauli

/-! A finite count of low-weight binary words for the two outer-code tests. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def binaryBall (s : ℕ) : Finset (BinaryWord s) :=
  Finset.univ.filter fun z => binaryWeight z ≤ s/40

private theorem binaryWeight_factor {s : ℕ} (z : BinaryWord s) (t : ℝ) :
    t^binaryWeight z = ∏ j : Fin s, if z j = 0 then 1 else t := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter fun j => z j ≠ 0
  have hSubset : S ⊆ Finset.univ := Finset.subset_univ _
  have hOutside : ∀ j ∈ (Finset.univ : Finset (Fin s)), j ∉ S → (if z j = 0 then 1 else t) = 1 := by
    intro j _ hj
    have h : z j = 0 := by simpa [S] using hj
    simp [h]
  calc
    t^binaryWeight z = ∏ _j ∈ S, t := Finset.prod_const t |>.symm
    _ = ∏ j ∈ S, if z j = 0 then 1 else t := by
      apply Finset.prod_congr rfl
      intro j hj
      exact (ite_eq_right (Finset.mem_filter.mp hj).2).symm
    _ = _ := Finset.prod_subset hSubset hOutside

private theorem binaryWeight_sum (s : ℕ) (t : ℝ) :
    (∑ z : BinaryWord s, t^binaryWeight z) = (1+t)^s := by
  classical
  calc
    _ = ∑ z : BinaryWord s, ∏ j : Fin s, if z j = 0 then 1 else t :=
      Finset.sum_congr rfl fun z _ => binaryWeight_factor z t
    _ = ∏ _j : Fin s, ∑ b : ZMod 2, if b = 0 then 1 else t :=
      (Fintype.prod_sum (fun (_j : Fin s) (b : ZMod 2) => if b = 0 then 1 else t)).symm
    _ = _ := by
      have h : (∑ b : ZMod 2, if b = 0 then 1 else t) = 1+t := by
        change (∑ b : Fin 2, if b = 0 then 1 else t) = _
        simp [Fin.sum_univ_two]
      simp [h]

/-- The binary ball estimate keeps a strict margin against both the image
test and the sign test in the binary matrix construction. -/
theorem binaryBall_count (s : ℕ) : ((binaryBall s).card : ℝ) ≤ 3*128^(s/40) := by
  let t : ℝ := 1/40
  have ht : 0 < t := by norm_num [t]
  have ht₁ : t ≤ 1 := by norm_num [t]
  have hCount : ((binaryBall s).card : ℝ) * t^(s/40) ≤ (1+t)^s := by
    calc
      _ = ∑ _z ∈ binaryBall s, t^(s/40) := by simp
      _ ≤ ∑ z ∈ binaryBall s, t^binaryWeight z := by
        apply Finset.sum_le_sum
        intro z hz
        exact pow_le_pow_of_le_one ht.le ht₁ (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z : BinaryWord s, t^binaryWeight z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = _ := binaryWeight_sum s t
  let q := s/40
  let r := s%40
  have hs : 40*q+r = s := Nat.div_add_mod s 40
  have hr : r ≤ 39 := Nat.le_of_lt_succ (Nat.mod_lt s (by decide))
  have hBase : (1+t)^40/t ≤ 128 := by norm_num [t]
  have hRemainder : (1+t)^r ≤ 3 := by
    refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) hr).trans ?_
    norm_num [t]
  calc
    _ ≤ (1+t)^s/t^q := (le_div_iff₀ (pow_pos ht q)).mpr hCount
    _ = ((1+t)^40/t)^q * (1+t)^r := by
      have hPower : (1+t)^s = ((1+t)^40)^q * (1+t)^r := by rw [← pow_mul, ← pow_add, hs]
      rw [hPower, mul_div_right_comm, ← div_pow]
    _ ≤ 128^q*3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hBase q) hRemainder (by positivity) (by positivity)
    _ = _ := mul_comm _ _

end QG.Scalar.Measurements.Stations
