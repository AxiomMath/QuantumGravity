import QG.Scalar.Scattering.Trees.Recoil.RecoilValue

/-! Finite row checking for the rational recoil certificate. -/
namespace QG.Scalar.Scattering.RecoilCertificate
open ScalarModel RecoilClearing

abbrev Slot := PairIndex 2 3
abbrev Subset := Finset Slot
abbrev Tensor := JetTensor Slot ℚ
abbrev Field := Subset → JetMode ℚ
abbrev Connection := Index → Index → Index → Subset → ℚ

def centre : ℚ := 99 / 100
def half : ℚ := 1 / 2
def quarter : ℚ := 1 / 4
def den : ℚ := denominator centre
def weight : Subset → ℚ := internalInverseNumer centre half quarter
def mom : Subset → Index → ℚ := fun A i => ∑ a ∈ A, momentum centre half a i
def seed : Field := jetSeed (RecoilInputs.rho centre)

def correct (n : ℕ) (u E : Field) : Field := fun A =>
  den ^ A.card • u A + if A.card = n + 2 then
    jetDeDonder half (den ^ (A.card - 1) * weight A) (E A) else 0

def fromMask (n : ℕ) : Subset :=
  ((recoilSlots.zipIdx.filter fun x => n.testBit x.2).map Prod.fst).toFinset

def maskOf (A : Subset) : ℕ :=
  (if .inl 0 ∈ A then 1 else 0) + (if .inl 1 ∈ A then 2 else 0) +
  (if .inr 0 ∈ A then 4 else 0) + (if .inr 1 ∈ A then 8 else 0) +
  (if .inr 2 ∈ A then 16 else 0)

def masks := List.range 32
def domain := masks.map fromMask

private theorem allSubsets_mem_sublists (A : Subset) :
    A ∈ recoilSlots.sublists.map List.toFinset := by
  rw [List.mem_map]
  let l := recoilSlots.filter fun i => i ∈ A
  refine ⟨l, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (recoilSlots_toFinset ▸ Finset.mem_univ i), hi⟩⟩

theorem mem_domain (A : Subset) : A ∈ domain := by
  have h : (recoilSlots.sublists.map List.toFinset).all (fun B => decide (B ∈ domain)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h A (allSubsets_mem_sublists A))

theorem exists_mask (A : Subset) : ∃ n ∈ masks, fromMask n = A :=
  List.mem_map.mp (mem_domain A)

abbrev Data := Array (Array ℚ)

def entry (rows : Data) (A : Subset) (n : ℕ) : ℚ := (rows[maskOf A]?.getD #[])[n]?.getD 0

def scalar (rows : Data) : Subset → ℚ := fun A => entry rows A 0

def vector (rows : Data) : Subset → Index → ℚ := fun A i => entry rows A i.val

def matrix (rows : Data) : Tensor := fun A i j => entry rows A (4 * i.val + j.val)

def connection (rows : Data) : Connection := fun a i j A =>
  entry rows A (16 * a.val + 4 * i.val + j.val)

def field (rows : Data) : Field := fun A => (matrix rows A, entry rows A 16)

def indices : List Index := [0, 1, 2, 3]

theorem mem_indices (i : Index) : i ∈ indices := by fin_cases i <;> decide

def checkScalar (lhs rhs : Subset → ℚ) (n : ℕ) : Bool :=
  decide (lhs (fromMask n) = rhs (fromMask n))

def checkVector (lhs rhs : Subset → Index → ℚ) (n : ℕ) : Bool :=
  indices.all fun i => decide (lhs (fromMask n) i = rhs (fromMask n) i)

def checkMatrix (lhs rhs : Tensor) (n : ℕ) : Bool :=
  indices.all fun i => indices.all fun j => decide (lhs (fromMask n) i j = rhs (fromMask n) i j)

def checkConnection (lhs rhs : Connection) (n : ℕ) : Bool :=
  indices.all fun a => indices.all fun i => indices.all fun j =>
    decide (lhs a i j (fromMask n) = rhs a i j (fromMask n))

def checkField (lhs rhs : Field) (n : ℕ) : Bool :=
  checkMatrix (fun A => (lhs A).1) (fun A => (rhs A).1) n &&
    checkScalar (fun A => (lhs A).2) (fun A => (rhs A).2) n

theorem scalar_eq {lhs rhs : Subset → ℚ}
    (h : ∀ n ∈ masks, checkScalar lhs rhs n = true) : lhs = rhs := by
  funext A
  obtain ⟨n, hn, rfl⟩ := exists_mask A
  exact of_decide_eq_true (h n hn)

theorem vector_eq {lhs rhs : Subset → Index → ℚ}
    (h : ∀ n ∈ masks, checkVector lhs rhs n = true) : lhs = rhs := by
  funext A i
  obtain ⟨n, hn, rfl⟩ := exists_mask A
  exact of_decide_eq_true (List.all_eq_true.mp (h n hn) i (mem_indices i))

theorem matrix_eq {lhs rhs : Tensor}
    (h : ∀ n ∈ masks, checkMatrix lhs rhs n = true) : lhs = rhs := by
  funext A i j
  obtain ⟨n, hn, rfl⟩ := exists_mask A
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (h n hn) i (mem_indices i)) j (mem_indices j))

theorem connection_eq {lhs rhs : Connection}
    (h : ∀ n ∈ masks, checkConnection lhs rhs n = true) : lhs = rhs := by
  funext a i j A
  obtain ⟨n, hn, rfl⟩ := exists_mask A
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (h n hn) a (mem_indices a)) i (mem_indices i)) j (mem_indices j))

theorem field_eq {lhs rhs : Field}
    (h : ∀ n ∈ masks, checkField lhs rhs n = true) : lhs = rhs := by
  have hm := matrix_eq (fun n hn => (Bool.and_eq_true_iff.mp (h n hn)).1)
  have hs := scalar_eq (fun n hn => (Bool.and_eq_true_iff.mp (h n hn)).2)
  exact funext fun A => Prod.ext (congrFun hm A) (congrFun hs A)

theorem all_masks {p : ℕ → Bool} (h : masks.all p = true) :
    ∀ n ∈ masks, p n = true :=
  List.all_eq_true.mp h

theorem mask_blocks {p : ℕ → Bool}
    (h0 : (List.range' 0 4).all p = true)
    (h1 : (List.range' 4 4).all p = true)
    (h2 : (List.range' 8 4).all p = true)
    (h3 : (List.range' 12 4).all p = true)
    (h4 : (List.range' 16 4).all p = true)
    (h5 : (List.range' 20 4).all p = true)
    (h6 : (List.range' 24 4).all p = true)
    (h7 : (List.range' 28 4).all p = true) :
    ∀ n ∈ masks, p n = true := by
  apply all_masks
  change ((List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 ++
    List.range' 16 4 ++ List.range' 20 4 ++ List.range' 24 4 ++ List.range' 28 4).all p = true)
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

def inverseStep (g h : Tensor) : Tensor := fun A =>
  if A.Nonempty then -(∑ B ∈ A.ssubsets, h B * g (A \ B)) * metricEta else metricEta

theorem from_inverseStep (g h : Tensor) (hh : h = inverseStep g h) :
    h = inverseMetricJet g := by
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · rw [inverseMetricJet_empty, show h ∅ = inverseStep g h ∅ from congrFun hh ∅]
      simp [inverseStep]
    rw [inverseMetricJet_nonempty g A hA, show h A = inverseStep g h A from congrFun hh A]
    simp only [inverseStep, ite_eq_left hA]
    apply congrArg (fun M : Matrix Index Index ℚ => -M * metricEta)
    exact Finset.sum_congr rfl fun B hB => by rw [ih B (Finset.mem_ssubsets.mp hB)]

def volumeStep (d v : Subset → ℚ) : Subset → ℚ := fun A =>
  if A.Nonempty then (-d A - ∑ B ∈ A.ssubsets.erase ∅, v B * v (A \ B)) * half else 1

theorem from_volumeStep (d v : Subset → ℚ) (hv : v = volumeStep d v) :
    v = volumeFactorJetWithHalf half d := by
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · rw [volumeFactorJetWithHalf_empty, show v ∅ = volumeStep d v ∅ from congrFun hv ∅]
      simp [volumeStep]
    rw [volumeFactorJetWithHalf_nonempty half d A hA,
      show v A = volumeStep d v A from congrFun hv A]
    simp only [volumeStep, ite_eq_left hA]
    apply congrArg (fun x : ℚ => (-d A - x) * half)
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hzero, hproper⟩ := Finset.mem_erase.mp hB
    have hBA := Finset.mem_ssubsets.mp hproper
    rw [ih B hBA, ih (A \ B) (Finset.sdiff_ssubset hBA.subset
      (Finset.nonempty_iff_ne_empty.mpr hzero))]

end QG.Scalar.Scattering.RecoilCertificate
