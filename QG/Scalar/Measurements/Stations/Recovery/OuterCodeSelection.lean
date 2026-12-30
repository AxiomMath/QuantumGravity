import QG.Scalar.Measurements.Stations.Recovery.OuterCodeMatrix
import QG.Scalar.Measurements.Stations.Recovery.OuterCodeBall

/-! Selection of a binary matrix satisfying both finite code tests. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem binaryWord_card (s : ℕ) : Fintype.card (BinaryWord s) = 2^s := by
  simp [BinaryWord, ZMod.card]

private theorem outerInput_card (k d : ℕ) : Fintype.card (OuterInput k d) = 2^(k+d) := by
  simp [OuterInput, OuterIndex, ZMod.card]

private theorem biUnion_fraction_le {A B : Type} [Fintype A] [DecidableEq A]
    (S : Finset B) (T : B → Finset A) {w : ℝ}
    (hw : ∀ b ∈ S, ((T b).card : ℝ)/Fintype.card A ≤ w) :
    ((S.biUnion T).card : ℝ)/Fintype.card A ≤ S.card*w := by
  calc
    _ ≤ (∑ b ∈ S, ((T b).card : ℝ))/Fintype.card A := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := T))
    _ = ∑ b ∈ S, ((T b).card : ℝ)/Fintype.card A := Finset.sum_div _ _ _
    _ ≤ ∑ _b ∈ S, w := Finset.sum_le_sum hw
    _ = _ := by simp

private theorem binary_bad_fraction_lt_one (s : ℕ) (hs : 40 ≤ s) :
    (2:ℝ)^(s/2+s/4)*((binaryBall s).card/(2:ℝ)^s) +
      (binaryBall s).card*((1:ℝ)/(2:ℝ)^(s/4)) < 1 := by
  let q := s/40
  let B : ℝ := (binaryBall s).card
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hExponent : s/2+s/4+10*q ≤ s := by dsimp [q]; omega
  have hAux : 10*q ≤ s/4 := by dsimp [q]; omega
  have h1024 : (1024 : ℝ) = 2^10 := by norm_num
  have hImg : (2:ℝ)^(s/2+s/4)*1024^q ≤ (2:ℝ)^s := by
    rw [h1024, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hExponent
  have hSign : (1024:ℝ)^q ≤ (2:ℝ)^(s/4) := by
    rw [h1024, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hAux
  have hI : (2:ℝ)^(s/2+s/4)*(B/(2:ℝ)^s) ≤ B/(1024:ℝ)^q := by
    calc
      _ = B*((2:ℝ)^(s/2+s/4)/(2:ℝ)^s) := by ring
      _ ≤ B*(1/(1024:ℝ)^q) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rwa [one_mul]
      _ = _ := by ring
  have hZ : B*(1/(2:ℝ)^(s/4)) ≤ B/(1024:ℝ)^q := by
    rw [div_eq_mul_one_div B]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hSign) hB
  have hBall : B ≤ 3*(128:ℝ)^q := binaryBall_count s
  have hRatio : B/(1024:ℝ)^q ≤ 3*(1/8:ℝ)^q := by
    refine (div_le_div_of_nonneg_right hBall (by positivity)).trans ?_
    rw [mul_div_assoc, ← div_pow]
    norm_num
  calc
    _ ≤ B/(1024:ℝ)^q + B/(1024:ℝ)^q := add_le_add hI hZ
    _ ≤ 3*(1/8:ℝ)^q + 3*(1/8:ℝ)^q := add_le_add hRatio hRatio
    _ < 1 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) hq
      norm_num at h
      linarith

/-- A single matrix passes both the low-weight image test and the
low-weight sign test. The bound already suffices at forty bands. -/
theorem outerMatrix_exists (s : ℕ) (hs : 40 ≤ s) :
    ∃ A : OuterMatrix s (s/2) (s/4), OuterMatrixGood A := by
  classical
  let k := s/2
  let d := s/4
  let M := OuterMatrix s k d
  let V := (Finset.univ : Finset (OuterInput k d)).filter (· ≠ 0)
  let Z := (binaryBall s).filter (· ≠ 0)
  let I (v : OuterInput k d) := (Finset.univ : Finset M).filter fun A => outerImageEval v A ∈ binaryBall s
  let R (z : BinaryWord s) := (Finset.univ : Finset M).filter fun A =>
    outerSyndromeEval z A ∈ ({0} : Finset (BinaryWord d))
  have hI (v : OuterInput k d) (hv : v ∈ V) :
      ((I v).card : ℝ)/Fintype.card M = (binaryBall s).card/(2:ℝ)^s := by
    have h := additive_filter_fraction (outerImageEval v)
      (outerImageEval_surjective (s := s) (Finset.mem_filter.mp hv).2) (binaryBall s)
    simpa only [binaryWord_card, Nat.cast_pow, Nat.cast_ofNat] using h
  have hR (z : BinaryWord s) (hz : z ∈ Z) : ((R z).card : ℝ)/Fintype.card M = 1/(2:ℝ)^d := by
    have h := additive_filter_fraction (outerSyndromeEval (k := k) (d := d) z)
      (outerSyndromeEval_surjective (Finset.mem_filter.mp hz).2) ({0} : Finset (BinaryWord d))
    simpa only [binaryWord_card, Finset.card_singleton, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hV : (V.card : ℝ) ≤ (2:ℝ)^(k+d) := by
    have h := Finset.card_le_card (Finset.filter_subset (· ≠ 0) (Finset.univ : Finset (OuterInput k d)))
    rw [Finset.card_univ, outerInput_card] at h
    exact_mod_cast h
  have hZ : (Z.card : ℝ) ≤ (binaryBall s).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (· ≠ 0) (binaryBall s))
  let bad := V.biUnion I ∪ Z.biUnion R
  have hBad : (bad.card : ℝ)/Fintype.card M < 1 := by
    calc
      _ ≤ ((V.biUnion I).card : ℝ)/Fintype.card M + ((Z.biUnion R).card : ℝ)/Fintype.card M := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast Finset.card_union_le (V.biUnion I) (Z.biUnion R)
      _ ≤ V.card*((binaryBall s).card/(2:ℝ)^s) + Z.card*(1/(2:ℝ)^d) :=
        add_le_add (biUnion_fraction_le V I fun v hv => (hI v hv).le)
          (biUnion_fraction_le Z R fun z hz => (hR z hz).le)
      _ ≤ (2:ℝ)^(k+d)*((binaryBall s).card/(2:ℝ)^s) + (binaryBall s).card*(1/(2:ℝ)^d) := by
        gcongr
      _ < _ := binary_bad_fraction_lt_one s hs
  have hCard : bad.card < Fintype.card M := by
    have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos (α := M)
    have h := (div_lt_iff₀ hM).mp hBad
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad)
    (t := Finset.univ) (by simpa only [Finset.card_univ] using hCard)
  refine ⟨A, ⟨?_, ?_⟩⟩
  · intro v hv
    by_contra! h
    apply hA
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, ?_, ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  · intro z hz hWeight h
    apply hA
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWeight⟩, hz⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr h⟩

end QG.Scalar.Measurements.Stations
