import QG.Scalar.Measurements.Stations.Recovery.FiveCode

/-! One five-share erasure test, expressed as orthogonality of the surviving
three-share vectors for both logical and missing bits. -/

noncomputable section

open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares FiveCodeEntries
open private isometry_entry from QG.Scalar.Measurements.Stations.Recovery.FiveCode
open private erasureMatrix_apply erasureReplace from QG.Scalar.Measurements.Stations.Recovery.FiveCodeEntries

set_option autoImplicit false

abbrev KeptBits (Q : Mask) := {d : Fin 5 // d ∈ Q} → Bit

abbrev LostBits (Q : Mask) := {d : Fin 5 // d ∉ Q} → Bit

def joinDiskBits (Q : Mask) (u : KeptBits Q) (m : LostBits Q) : Shares.String 5 :=
  fun d => if hd : d ∈ Q then u ⟨d, hd⟩ else m ⟨d, hd⟩

theorem joinDiskBits_kept (Q : Mask) (u : KeptBits Q) (m : LostBits Q) (d : {d // d ∈ Q}) :
    joinDiskBits Q u m d.val = u d := by simp [joinDiskBits, d.property]

theorem joinDiskBits_lost (Q : Mask) (u : KeptBits Q) (m : LostBits Q) (d : {d // d ∉ Q}) :
    joinDiskBits Q u m d.val = m d := by simp [joinDiskBits, d.property]

def diskBitsEquiv (Q : Mask) : Shares.String 5 ≃ KeptBits Q × LostBits Q where
  toFun b := (fun d => b d.val, fun d => b d.val)
  invFun b := joinDiskBits Q b.1 b.2
  left_inv b := by
    funext d
    by_cases hd : d ∈ Q <;> simp [joinDiskBits, hd]
  right_inv b := Prod.ext (funext fun d => joinDiskBits_kept Q b.1 b.2 d)
    (funext fun d => joinDiskBits_lost Q b.1 b.2 d)

private theorem erasedBits_eq (Q : Mask) (u v : KeptBits Q) (m n : LostBits Q) :
    (∀ d ∈ Finset.univ \ Q, joinDiskBits Q u m d = joinDiskBits Q v n d) ↔ m = n := by
  constructor
  · intro h
    funext d
    have hd := h d.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,d.property⟩)
    rwa [joinDiskBits_lost, joinDiskBits_lost] at hd
  · intro h d hd
    simp [joinDiskBits, (Finset.mem_sdiff.mp hd).2, h]

private theorem erasureReplace_joined (Q : Mask) (u v : KeptBits Q) (m n : LostBits Q) :
    erasureReplace (Finset.univ \ Q) (joinDiskBits Q u m) (joinDiskBits Q v n) =
      joinDiskBits Q u n := by
  funext d
  by_cases hd : d ∈ Q <;> simp [erasureReplace, joinDiskBits, hd]

private theorem erasedPair_card (Q : Mask) (hQ : Q.card = 3) : (Finset.univ \ Q).card = 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hQ]

theorem lostDisks_card (Q : Mask) (hQ : Q.card = 3) : Fintype.card {d : Fin 5 // d ∉ Q} = 2 := by
  rw [Fintype.card_subtype]
  have hEq : Finset.univ.filter (fun d : Fin 5 => d ∉ Q) = Finset.univ \ Q := by
    ext d
    simp
  rw [hEq, erasedPair_card Q hQ]

/-- The unnormalized conditional vector on the three surviving shares. -/
def innerSurvivorRaw (C : Encoder) (Q : Mask) (i : Bit) (m : LostBits Q) : (Register (KeptBits Q)).E :=
  WithLp.toLp 2 (fun u => C (ket i) (joinDiskBits Q u m))

private theorem innerSurvivorRaw_erasure (C : Encoder) (Q : Mask)
    (i j : Bit) (m n : LostBits Q) :
    ⟪C (ket i), erasureMatrix (Finset.univ \ Q) (joinDiskBits Q (fun _ => 0) m)
      (joinDiskBits Q (fun _ => 0) n) (C (ket j))⟫_ℂ =
        ⟪innerSurvivorRaw C Q i m, innerSurvivorRaw C Q j n⟫_ℂ := by
  let A := erasureMatrix (Finset.univ \ Q) (joinDiskBits Q (fun _ => 0) m)
    (joinDiskBits Q (fun _ => 0) n)
  change ⟪C (ket i), A (C (ket j))⟫_ℂ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  let f (b : Shares.String 5) := (A (C (ket j))) b * star ((C (ket i)) b)
  change ∑ b, f b = _
  rw [← (diskBitsEquiv Q).symm.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single m]
  · change f (joinDiskBits Q u m) = _
    unfold f A
    rw [erasureMatrix_apply, ite_eq_left ((erasedBits_eq Q _ _ m m).mpr rfl), erasureReplace_joined]
    rfl
  · intro b _ hb
    change f (joinDiskBits Q u b) = 0
    unfold f A
    rw [erasureMatrix_apply, ite_eq_right (fun h => hb ((erasedBits_eq Q _ _ b m).mp h)), zero_mul]
  · simp

set_option maxHeartbeats 800000 in
theorem innerSurvivorRaw_inner (C : Encoder) (hC : FiveCode C) (Q : Mask) (hQ : Q.card = 3)
    (i j : Bit) (m n : LostBits Q) :
    ⟪innerSurvivorRaw C Q i m, innerSurvivorRaw C Q j n⟫_ℂ =
      if i = j ∧ m = n then 1/4 else 0 := by
  rw [← innerSurvivorRaw_erasure C Q i j m n]
  rw [← isometry_entry C _ i j]
  let a := joinDiskBits Q (fun _ => 0) m
  let b := joinDiskBits Q (fun _ => 0) n
  have hc : isometry C (erasureMatrix (Finset.univ \ Q) a b) =
      if ∀ d ∈ Finset.univ \ Q, a d = b d then (1/4:ℝ) • 1 else 0 :=
    hC.2 (Finset.univ \ Q) (erasedPair_card Q hQ) a b
  have hMatch := erasedBits_eq Q (fun _ => 0) (fun _ => 0) m n
  rw [hc]
  by_cases hm : m = n
  · rw [ite_eq_left (hMatch.mpr hm), smul_apply, one_apply_eq_self]
    change (1/4:ℝ) • ((ket j : Qubit.E) i) = _
    rw [register_ket_apply]
    by_cases hi : i = j
    · rw [ite_eq_left hi, ite_eq_left ⟨hi,hm⟩]
      norm_num [Complex.real_smul]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), smul_zero]
  · rw [ite_eq_right (fun h => hm (hMatch.mp h)), zero_apply, ite_eq_right (fun h => hm h.2)]
    rfl

/-- The two erased bits have four equiprobable labels. Each conditioned
three-share column therefore gains a factor two. -/
def innerSurvivor (C : Encoder) (Q : Mask) (i : Bit) (m : LostBits Q) : (Register (KeptBits Q)).E :=
  (2 : ℂ) • innerSurvivorRaw C Q i m

theorem innerSurvivor_inner (C : Encoder) (hC : FiveCode C) (Q : Mask) (hQ : Q.card = 3)
    (i j : Bit) (m n : LostBits Q) :
    ⟪innerSurvivor C Q i m, innerSurvivor C Q j n⟫_ℂ = if i = j ∧ m = n then 1 else 0 := by
  rw [innerSurvivor, innerSurvivor, inner_smul_left, inner_smul_right, innerSurvivorRaw_inner C hC Q hQ]
  by_cases h : i = j ∧ m = n <;> norm_num [h, map_ofNat]

end QG.Scalar.Measurements.Stations
