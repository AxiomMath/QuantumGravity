import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornJet
import QG.Scalar.Scattering.Trees.Recoil.RecoilArithmetic

namespace QG.Scalar.Scattering.MixedRestBornPolynomial
open ScalarModel MixedRestBornJet RecoilArithmetic

abbrev C := DensePoly
abbrev Subset := Finset Slots
abbrev Tensor := JetTensor Slots C
abbrev Field := Subset → JetMode C
abbrev Conn := Index → Index → Index → Subset → C
abbrev Rows := Array (Array C)

def x : C := DensePoly.variableX
def half : C := DensePoly.const (1 / 2)
def den : C := denominator x
def d (A : Subset) (i : Index) : C := ∑ a ∈ A, momentum x a i
def u0 (p q : Bool) : Field := jetSeed (rawMode x p q)

def mask (A : Subset) : ℕ :=
  (if 0 ∈ A then 1 else 0) + (if 1 ∈ A then 2 else 0) +
    (if 2 ∈ A then 4 else 0) + (if 3 ∈ A then 8 else 0)

def fromMask (m : ℕ) : Subset :=
  ((slots.zipIdx.filter fun a => m.testBit a.2).map Prod.fst).toFinset

def masks : List ℕ := List.range 16

private theorem subsets_mem (A : Subset) : A ∈ slots.sublists.map List.toFinset := by
  rw [List.mem_map]
  let l := slots.filter fun i => i ∈ A
  refine ⟨l, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (slots_toFinset ▸ Finset.mem_univ i), hi⟩⟩

theorem exists_mask (A : Subset) : ∃ m ∈ masks, fromMask m = A := by
  apply List.mem_map.mp
  have h : (slots.sublists.map List.toFinset).all
      (fun B => decide (B ∈ masks.map fromMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h A (subsets_mem A))

def coeff := DensePoly.ofCoeffs
def entry (rows : Rows) (A : Subset) (i : ℕ) : C := ((rows[mask A]?).getD #[])[i]?.getD 0
def scalar (rows : Rows) (A : Subset) : C := entry rows A 0
def tensor (rows : Rows) : Tensor := fun A i j => entry rows A (4*i.val+j.val)
def conn (rows : Rows) (a i j : Index) (A : Subset) : C :=
  entry rows A (16*a.val+4*i.val+j.val)
def field (rows : Rows) (A : Subset) : JetMode C := (tensor rows A, entry rows A 16)

def checkScalar (f g : Subset → C) (m : ℕ) : Bool := decide (f (fromMask m) = g (fromMask m))
def checkTensor (f g : Tensor) (m : ℕ) : Bool := slots.all fun i => slots.all fun j =>
  decide (f (fromMask m) i j = g (fromMask m) i j)
def checkConn (f g : Conn) (m : ℕ) (a : Index) : Bool := slots.all fun i => slots.all fun j =>
  decide (f a i j (fromMask m) = g a i j (fromMask m))
def checkField (f g : Field) (m : ℕ) : Bool :=
  checkTensor (fun A => (f A).1) (fun A => (g A).1) m &&
  checkScalar (fun A => (f A).2) (fun A => (g A).2) m

private theorem mem_slots (i : Index) : i ∈ MixedRestBornJet.slots :=
  List.mem_toFinset.mp (slots_toFinset ▸ Finset.mem_univ i)

theorem scalar_eq {f g : Subset → C} (h : ∀ m ∈ masks, checkScalar f g m = true) : f = g := by
  funext A
  obtain ⟨m, hm, rfl⟩ := exists_mask A
  exact of_decide_eq_true (h m hm)

theorem tensor_eq {f g : Tensor} (h : ∀ m ∈ masks, checkTensor f g m = true) : f = g := by
  funext A i j
  obtain ⟨m, hm, rfl⟩ := exists_mask A
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (h m hm) i (mem_slots i)) j (mem_slots j))

theorem conn_eq {f g : Conn} (h : ∀ m ∈ masks, ∀ a, checkConn f g m a = true) : f = g := by
  funext a i j A
  obtain ⟨m, hm, rfl⟩ := exists_mask A
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (h m hm a) i (mem_slots i)) j (mem_slots j))

theorem field_eq {f g : Field} (h : ∀ m ∈ masks, checkField f g m = true) : f = g := by
  have ht := tensor_eq (fun m hm => (Bool.and_eq_true_iff.mp (h m hm)).1)
  have hs := scalar_eq (fun m hm => (Bool.and_eq_true_iff.mp (h m hm)).2)
  exact funext fun A => Prod.ext (congrFun ht A) (congrFun hs A)

theorem all_masks {p : ℕ → Bool} (h : masks.all p = true) : ∀ m ∈ masks, p m = true :=
  List.all_eq_true.mp h

def inverseStep (g h : Tensor) (A : Subset) : Matrix Index Index C :=
  if A.Nonempty then -(∑ B ∈ A.ssubsets, h B * g (A \ B)) * metricEta else metricEta

theorem inverse_eq {g h : Tensor} (hh : h = inverseStep g h) : h = inverseMetricJet g := by
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · rw [inverseMetricJet_empty, congrFun hh ∅]
      simp [inverseStep]
    rw [inverseMetricJet_nonempty g A hA, congrFun hh A]
    simp only [inverseStep, ite_eq_left hA]
    congr 2
    exact Finset.sum_congr rfl fun B hB => by rw [ih B (Finset.mem_ssubsets.mp hB)]

def volumeStep (det vol : Subset → C) (A : Subset) : C :=
  if A.Nonempty then (-det A - ∑ B ∈ A.ssubsets.erase ∅, vol B * vol (A \ B)) * half else 1

theorem volume_eq {det vol : Subset → C} (hv : vol = volumeStep det vol) :
    vol = volumeFactorJetWithHalf half det := by
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · rw [volumeFactorJetWithHalf_empty, congrFun hv ∅]
      simp [volumeStep]
    rw [volumeFactorJetWithHalf_nonempty half det A hA, congrFun hv A]
    simp only [volumeStep, ite_eq_left hA]
    apply congrArg (fun a => (-det A - a) * half)
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hn, hp⟩ := Finset.mem_erase.mp hB
    have hBA := Finset.mem_ssubsets.mp hp
    rw [ih B hBA, ih (A \ B)
      (Finset.sdiff_ssubset hBA.subset (Finset.nonempty_iff_ne_empty.mpr hn))]

def reducedStep (u E : Field) (A : Subset) : JetMode C :=
  den • u A + if A.card = 2 then jetDeDonder half (den * weight x A) (E A) else 0

theorem value_eq_reduced (p q : Bool) {u : Field}
    (h : u = reducedStep (u0 p q) (jetEulerAt 1 2 half (-1) d (u0 p q))) :
    value x half p q = den ^ 4 * jetLagrangianAt 1 2 half (-1) d u Finset.univ := by
  rw [value, jetClearedTreeOn_eq _ slots_toFinset]
  let U := u0 p q
  have h0 : jetClearedPartialTree den 1 2 half (-1) d (weight x)
      (fun a => den • rawMode x p q a) 0 = scaleJetByCard den U :=
    funext (jetSeed_grade den (rawMode x p q))
  have h1 : jetClearedPartialTree den 1 2 half (-1) d (weight x)
      (fun a => den • rawMode x p q a) 1 = scaleJetByCard den u := by
    funext A
    change den ^ A.card • (jetClearedPartialTree den 1 2 half (-1) d (weight x)
        (fun a => den • rawMode x p q a) 0 A) +
      (if A.card = 0 + 2 then jetDeDonder half (den ^ (A.card - 1) * weight x A)
        (jetEulerAt 1 2 half (-1) d
          (jetClearedPartialTree den 1 2 half (-1) d (weight x)
            (fun a => den • rawMode x p q a) 0) A) else 0) = _
    rw [h0, jetEulerAt_grade, h]
    simp only [reducedStep, scaleJetByCard, smul_add]
    have hseed : den ^ A.card • U A = den • U A := by
      unfold U u0 jetSeed
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : A = {a}
      · simp [ha]
      · simp [ha]
    rw [congrArg (fun m : JetMode C => den ^ A.card • m) hseed]
    congr 1
    split
    · rename_i hA
      simp only [hA, Nat.reduceSubDiff, jetDeDonder_smul]
      rw [show 0 + 1 = (1 : ℕ) by decide, pow_one]
    · simp
  change jetLagrangianAt 1 2 half (-1) d
    (jetClearedPartialTree den 1 2 half (-1) d (weight x)
      (fun a => den • rawMode x p q a) 1) Finset.univ = _
  rw [h1, jetLagrangianAt_grade]
  rfl

end QG.Scalar.Scattering.MixedRestBornPolynomial
