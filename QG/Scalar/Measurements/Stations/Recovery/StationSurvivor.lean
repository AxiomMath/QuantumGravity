import QG.Canonical.StationRows
import QG.Scalar.Measurements.Stations.Recovery.StationInner

/-! Tensor the surviving columns over every place and band in the actual
station indexing. -/

noncomputable section

open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows

set_option autoImplicit false

variable {N : ℕ}

abbrev SurvivorPorts (k : Scale N) (Q : Mask) := {p : k.Ports // p.2.2 ∈ Q}

abbrev SurvivorBits (k : Scale N) (Q : Mask) := SurvivorPorts k Q → Bit

def survivorPlaceBits {k : Scale N} {Q : Mask} (u : SurvivorBits k Q) (p : k.Places)
    (j : Fin k.s) : KeptBits Q :=
  fun d => u ⟨(p,j,d.val),d.property⟩

def survivorPlaceEquiv (k : Scale N) (Q : Mask) : SurvivorBits k Q ≃ (k.Places × Fin k.s → KeptBits Q) where
  toFun u t := survivorPlaceBits u t.1 t.2
  invFun u d := u (d.val.1,d.val.2.1) ⟨d.val.2.2,d.property⟩
  left_inv u := by funext d; rfl
  right_inv u := by funext t d; rfl

def joinStationBits (k : Scale N) (Q : Mask) (u : SurvivorBits k Q) (m : Missing k Q) : k.Codewords :=
  fun d => joinDiskBits Q (survivorPlaceBits u d.1 d.2.1) (m d.1 d.2.1) d.2.2

def stationBitsEquiv (k : Scale N) (Q : Mask) : k.Codewords ≃ SurvivorBits k Q × Missing k Q where
  toFun b := (fun d => b d.val,fun p j d => b (p,j,d.val))
  invFun b := joinStationBits k Q b.1 b.2
  left_inv b := by
    funext d
    by_cases hd : d.2.2 ∈ Q <;> simp [joinStationBits, joinDiskBits, survivorPlaceBits, hd]
  right_inv b := by
    apply Prod.ext
    · funext d
      exact joinDiskBits_kept Q _ _ ⟨d.val.2.2,d.property⟩
    · funext p j d
      exact joinDiskBits_lost Q _ _ d

def survivorRaw {k : Scale N} (C : Encoder) (Q : Mask)
    (i : k.Places → Shares.String k.s) (m : Missing k Q) : (Register (SurvivorBits k Q)).E :=
  WithLp.toLp 2 (fun u => ∏ p, ∏ j, C (ket (i p j)) (joinDiskBits Q (survivorPlaceBits u p j) (m p j)))

def survivorColumn {k : Scale N} (C : Encoder) (Q : Mask)
    (i : k.Places → Shares.String k.s) (m : Missing k Q) : (Register (SurvivorBits k Q)).E :=
  (2 : ℂ) ^ (Fintype.card k.Places * k.s) • survivorRaw C Q i m

theorem survivorColumn_apply {k : Scale N} (C : Encoder) (Q : Mask)
    (i : k.Places → Shares.String k.s) (m : Missing k Q) (u : SurvivorBits k Q) :
    survivorColumn C Q i m u = ∏ p, ∏ j, innerSurvivor C Q (i p j) (m p j) (survivorPlaceBits u p j) := by
  let a (p : k.Places) (j : Fin k.s) := C (ket (i p j)) (joinDiskBits Q (survivorPlaceBits u p j) (m p j))
  change (2 : ℂ) ^ (Fintype.card k.Places * k.s) * (∏ p, ∏ j, a p j) = ∏ p, ∏ j, 2 * a p j
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]
  rw [Nat.mul_comm (Fintype.card k.Places) k.s]

set_option maxHeartbeats 1000000 in
theorem survivorColumn_inner {k : Scale N} (C : Encoder) (hC : FiveCode C)
    (Q : Mask) (hQ : Q.card = 3) (i i' : k.Places → Shares.String k.s) (m m' : Missing k Q) :
    ⟪survivorColumn C Q i m, survivorColumn C Q i' m'⟫_ℂ = if i = i' ∧ m = m' then 1 else 0 := by
  let g (t : k.Places × Fin k.s) (u : KeptBits Q) :=
    innerSurvivor C Q (i' t.1 t.2) (m' t.1 t.2) u * star (innerSurvivor C Q (i t.1 t.2) (m t.1 t.2) u)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  calc
    _ = ∑ u : SurvivorBits k Q, ∏ t, g t (survivorPlaceEquiv k Q u t) := by
      apply Finset.sum_congr rfl
      intro u _
      change survivorColumn C Q i' m' u * star (survivorColumn C Q i m u) = _
      rw [survivorColumn_apply, survivorColumn_apply]
      conv_rhs => rw [Fintype.prod_prod_type]
      rw [star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [star_prod, ← Finset.prod_mul_distrib]
      rfl
    _ = ∑ u : k.Places × Fin k.s → KeptBits Q, ∏ t, g t (u t) :=
      (survivorPlaceEquiv k Q).sum_comp (fun u => ∏ t, g t (u t))
    _ = ∏ t, ∑ u, g t u := (Fintype.prod_sum g).symm
    _ = ∏ t : k.Places × Fin k.s, if i t.1 t.2 = i' t.1 t.2 ∧ m t.1 t.2 = m' t.1 t.2 then 1 else 0 := by
      apply Finset.prod_congr rfl
      intro t _
      have ht := innerSurvivor_inner C hC Q hQ
        (i t.1 t.2) (i' t.1 t.2) (m t.1 t.2) (m' t.1 t.2)
      rw [← ht, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rfl
    _ = _ := by
      by_cases h : i = i' ∧ m = m'
      · simp [h.1, h.2]
      · obtain ⟨t,ht⟩ : ∃ t : k.Places × Fin k.s, ¬(i t.1 t.2 = i' t.1 t.2 ∧ m t.1 t.2 = m' t.1 t.2) := by
          by_contra! hall
          exact h ⟨funext fun p => funext fun j => (hall (p,j)).1,
            funext fun p => funext fun j => (hall (p,j)).2⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).trans (ite_eq_right h).symm

theorem survivorColumn_orthonormal {k : Scale N} (C : Encoder) (hC : FiveCode C)
    (Q : Mask) (hQ : Q.card = 3) :
    Orthonormal ℂ (fun u : (k.Places → Shares.String k.s) × Missing k Q => survivorColumn C Q u.1 u.2) := by
  rw [orthonormal_iff_ite]
  intro u v
  rw [survivorColumn_inner C hC Q hQ]
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Prod.ext h'.1 h'.2))]

end QG.Scalar.Measurements.Stations
