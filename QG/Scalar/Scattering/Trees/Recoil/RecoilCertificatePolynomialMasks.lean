import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificateBase

/-! Executable subset schedules with a finite, kernel-checked bridge to Finset sums. -/
namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open RecoilCertificate (Slot Subset fromMask maskOf masks exists_mask all_masks)

private theorem mask_roundtrip :
    masks.all (fun n => decide (maskOf (fromMask n) = n)) = true := by decide +kernel

theorem maskOf_fromMask {n : ℕ} (hn : n ∈ masks) : maskOf (fromMask n) = n :=
  of_decide_eq_true (List.all_eq_true.mp mask_roundtrip n hn)

theorem maskOf_mem (A : Subset) : maskOf A ∈ masks := by
  obtain ⟨n, hn, rfl⟩ := exists_mask A
  rw [maskOf_fromMask hn]
  exact hn

theorem fromMask_maskOf (A : Subset) : fromMask (maskOf A) = A := by
  obtain ⟨n, hn, rfl⟩ := exists_mask A
  rw [maskOf_fromMask hn]

/-- Enumerate both sides of every decomposition of the input mask. -/
def splits (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).filterMap fun k => if k &&& n = k then some (k, n ^^^ k) else none

/-- Decompositions whose first side is proper. -/
def properSplits (n : ℕ) : List (ℕ × ℕ) :=
  (splits n).filter fun e => e.1 != n

/-- Decompositions with both sides nonempty. -/
def innerSplits (n : ℕ) : List (ℕ × ℕ) :=
  (properSplits n).filter fun e => e.1 != 0

def encodeSplit (A B : Subset) : ℕ × ℕ := (maskOf B, maskOf (A \ B))

private theorem check_splits :
    masks.all (fun n => decide
      ((splits n : Multiset (ℕ × ℕ)) =
        (fromMask n).powerset.val.map (encodeSplit (fromMask n)))) = true := by
  decide +kernel

private theorem check_properSplits :
    masks.all (fun n => decide
      ((properSplits n : Multiset (ℕ × ℕ)) =
        (fromMask n).ssubsets.val.map (encodeSplit (fromMask n)))) = true := by
  decide +kernel

private theorem check_innerSplits :
    masks.all (fun n => decide
      ((innerSplits n : Multiset (ℕ × ℕ)) =
        ((fromMask n).ssubsets.erase ∅).val.map (encodeSplit (fromMask n)))) = true := by
  decide +kernel

theorem splits_eq (A : Subset) :
    (splits (maskOf A) : Multiset (ℕ × ℕ)) =
      A.powerset.val.map (encodeSplit A) := by
  simpa only [fromMask_maskOf] using of_decide_eq_true
    (List.all_eq_true.mp check_splits (maskOf A) (maskOf_mem A))

theorem properSplits_eq (A : Subset) :
    (properSplits (maskOf A) : Multiset (ℕ × ℕ)) =
      A.ssubsets.val.map (encodeSplit A) := by
  simpa only [fromMask_maskOf] using of_decide_eq_true
    (List.all_eq_true.mp check_properSplits (maskOf A) (maskOf_mem A))

theorem innerSplits_eq (A : Subset) :
    (innerSplits (maskOf A) : Multiset (ℕ × ℕ)) =
      (A.ssubsets.erase ∅).val.map (encodeSplit A) := by
  simpa only [fromMask_maskOf] using of_decide_eq_true
    (List.all_eq_true.mp check_innerSplits (maskOf A) (maskOf_mem A))

variable {K : Type} [AddCommMonoid K]

theorem splits_sum (A : Subset) (f : ℕ × ℕ → K) :
    ((splits (maskOf A)).map f).sum =
      ∑ B ∈ A.powerset, f (encodeSplit A B) := by
  change ((splits (maskOf A) : Multiset (ℕ × ℕ)).map f).sum = _
  rw [splits_eq, Multiset.map_map]
  rfl

theorem properSplits_sum (A : Subset) (f : ℕ × ℕ → K) :
    ((properSplits (maskOf A)).map f).sum =
      ∑ B ∈ A.ssubsets, f (encodeSplit A B) := by
  change ((properSplits (maskOf A) : Multiset (ℕ × ℕ)).map f).sum = _
  rw [properSplits_eq, Multiset.map_map]
  rfl

theorem innerSplits_sum (A : Subset) (f : ℕ × ℕ → K) :
    ((innerSplits (maskOf A)).map f).sum =
      ∑ B ∈ A.ssubsets.erase ∅, f (encodeSplit A B) := by
  change ((innerSplits (maskOf A) : Multiset (ℕ × ℕ)).map f).sum = _
  rw [innerSplits_eq, Multiset.map_map]
  rfl

end QG.Scalar.Scattering.RecoilCertificatePolynomial
