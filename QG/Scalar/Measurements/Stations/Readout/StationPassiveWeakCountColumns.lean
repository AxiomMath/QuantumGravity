import QG.Scalar.Measurements.Stations.Readout.StationPassiveUndo

/-! Finite number-column expansions of the inverse of any passive undo. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel hiding raise
open QG.ScalarModel.Shares QG.Canonical.StationRows QG.Recognition QG.Witness
open private raise lower raise_lower lower_raise raise_total lower_total occupationTotal
  occupations mem_occupations from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {N : ℕ} {k : Scale N} {H : Hilbert} {A : Layout k}

private def passiveWeakCreate (T : Columns H (RegisterIndex A)) (i : A.Ports)
    (n : A.Ports → ℕ) (y : A.Keys → Bool) (a : T.rem.E) : H.E :=
  (Real.sqrt ((n i : ℝ)+1) : ℂ) • T.V (raise n i,y) a

private def passiveWeakAnnihilate (T : Columns H (RegisterIndex A)) (i : A.Ports)
    (n : A.Ports → ℕ) (y : A.Keys → Bool) (a : T.rem.E) : H.E :=
  (Real.sqrt (n i : ℝ) : ℂ) • T.V (lower n i,y) a

private theorem passiveWeakCreate_inner (T : Columns H (RegisterIndex A)) (i : A.Ports)
    (n m : A.Ports → ℕ) (y z : A.Keys → Bool) (a b : T.rem.E) :
    ⟪passiveWeakCreate T i n y a,T.V (m,z) b⟫_ℂ =
      ⟪T.V (n,y) a,passiveWeakAnnihilate T i m z b⟫_ℂ := by
  rw [passiveWeakCreate, passiveWeakAnnihilate, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases hy : y = z
  · subst z
    by_cases hm : m = raise n i
    · subst m
      rw [lower_raise, (T.V (raise n i,y)).inner_map_map, (T.V (n,y)).inner_map_map]
      simp [raise, changeNumber, Nat.cast_succ]
    · have h₁ : (raise n i,y) ≠ (m,y) := fun e => hm (congrArg Prod.fst e).symm
      rw [T.orthogonal _ _ h₁, mul_zero]
      by_cases hmi : m i = 0
      · simp [hmi]
      · have h₂ : (n,y) ≠ (lower m i,y) := by
          intro e
          exact hm ((raise_lower m i (Nat.pos_of_ne_zero hmi)).symm.trans
            (congrArg (fun p => raise p i) (congrArg Prod.fst e)).symm)
        rw [T.orthogonal _ _ h₂, mul_zero]
  · rw [T.orthogonal _ _ (fun e => hy (congrArg Prod.snd e)),
      T.orthogonal _ _ (fun e => hy (congrArg Prod.snd e)), mul_zero, mul_zero]

private theorem passiveWeakCreate_transport {Q : Mask} (T : Columns H (RegisterIndex A))
    (U : Unitary H H) (hu : PassiveUndo A T Q U) (i : A.Ports)
    (n m : A.Ports → ℕ) (y z : A.Keys → Bool) (a b : T.rem.E) :
    ⟪T.V (m,z) b,U (passiveWeakCreate T i n y a)⟫_ℂ =
      ∑ j, (A.unmixCoeff Q j i : ℂ) *
        ⟪passiveWeakAnnihilate T j m z b,U (T.V (n,y) a)⟫_ℂ := by
  simpa only [passiveWeakCreate, passiveWeakAnnihilate, raise, lower, ← Complex.coe_smul,
    inner_smul_left, Complex.conj_ofReal, mul_assoc] using hu.2 i n m y z a b

private theorem passiveWeakColumn_zero {Q : Mask} (T : Columns H (RegisterIndex A))
    (U : Unitary H H) (hu : PassiveUndo A T Q U) (n m : A.Ports → ℕ)
    (y z : A.Keys → Bool) (a b : T.rem.E)
    (h : occupationTotal m ≠ occupationTotal n ∨ z ≠ y) :
    ⟪T.V (m,z) b,U (T.V (n,y) a)⟫_ℂ = 0 := by
  suffices aux : ∀ d n, occupationTotal n = d → ∀ m y z a b,
      (occupationTotal m ≠ occupationTotal n ∨ z ≠ y) →
      ⟪T.V (m,z) b,U (T.V (n,y) a)⟫_ℂ = 0 from
    aux (occupationTotal n) n rfl m y z a b h
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro n hn m y z a b h
    by_cases h0 : n = 0
    · subst n
      rw [hu.1 y a]
      apply T.orthogonal
      rintro e
      exact h.elim (fun h => h (congrArg (fun p : RegisterIndex A => occupationTotal p.1) e))
        (fun h => h (congrArg Prod.snd e))
    obtain ⟨i,hi⟩ : ∃ i, 0 < n i := by
      by_contra! h
      exact h0 (funext fun j => Nat.eq_zero_of_le_zero (h j))
    let p := lower n i
    have hp : occupationTotal p + 1 = occupationTotal n := lower_total n i hi
    have hlt : occupationTotal p < d := by omega
    have hstep := hu.2 i p m y z a b
    rw [show changeNumber p i (p i+1) = n from raise_lower n i hi, ← Complex.coe_smul,
      map_smul, inner_smul_right] at hstep
    have hSum : (∑ j, (A.unmixCoeff Q j i : ℂ) * (Real.sqrt (m j) : ℂ) *
        ⟪T.V (changeNumber m j (m j-1),z) b,U (T.V (p,y) a)⟫_ℂ) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : m j = 0
      · simp [hj]
      · have ht := lower_total m j (Nat.pos_of_ne_zero hj)
        have hLower : occupationTotal (lower m j) ≠ occupationTotal p ∨ z ≠ y :=
          h.imp (fun hne he => hne (by omega)) id
        rw [show changeNumber m j (m j-1) = lower m j from rfl,
          ih (occupationTotal p) hlt p rfl _ y z a b hLower, mul_zero]
    have hnz : (Real.sqrt ((p i : ℝ)+1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < (p i : ℝ)+1)).ne'
    exact (mul_eq_zero.mp (hstep.trans hSum)).resolve_left hnz

/-- The inverse passive transformation sends each number and flag column
into a finite sum of columns with that flag, with arbitrary multiplicity. -/
theorem stationPassiveInverseColumn {Q : Mask} (T : Columns H (RegisterIndex A))
    (U : Unitary H H) (hu : PassiveUndo A T Q U)
    (n : A.Ports → ℕ) (y : A.Keys → Bool) (a : T.rem.E) :
    ∃ (S : Finset (A.Ports → ℕ)) (e : (A.Ports → ℕ) → T.rem.E),
      U.symm (T.V (n,y) a) = ∑ m ∈ S, T.V (m,y) (e m) := by
  let S : Finset (A.Ports → ℕ) := occupations (occupationTotal n)
  let e (m : A.Ports → ℕ) :=
    (T.V (m,y)).toContinuousLinearMap.adjoint (U.symm (T.V (n,y) a))
  refine ⟨S,e,eqByTotal (stationColumns_total T) ?_⟩
  rintro ⟨⟨m,z⟩,b⟩
  change ⟪T.V (m,z) b,U.symm (T.V (n,y) a)⟫_ℂ =
    ⟪T.V (m,z) b,∑ p ∈ S, T.V (p,y) (e p)⟫_ℂ
  rw [inner_sum]
  by_cases hz : z = y
  · subst z
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single_of_mem m hm (fun p _ hp =>
        T.orthogonal _ _ (fun h => hp (congrArg Prod.fst h).symm) _ _)]
      rw [(T.V (m,y)).inner_map_map]
      exact (ContinuousLinearMap.adjoint_inner_right (T.V (m,y)).toContinuousLinearMap _ _).symm
    · have hzero := passiveWeakColumn_zero T U hu m n y y b a
        (Or.inl (fun he => hm ((mem_occupations _ _).2 he.ge)))
      rw [← U.inner_map_eq_flip,
        ← inner_conj_symm (U (T.V (m,y) b)) (T.V (n,y) a), hzero, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      exact T.orthogonal _ _ (fun h => hm (by
        have hmp : m = p := congrArg Prod.fst h
        rwa [hmp])) _ _
  · have hzero := passiveWeakColumn_zero T U hu m n z y b a (Or.inr (Ne.symm hz))
    rw [← U.inner_map_eq_flip,
      ← inner_conj_symm (U (T.V (m,z) b)) (T.V (n,y) a), hzero, map_zero]
    symm
    exact Finset.sum_eq_zero fun p _ =>
      T.orthogonal _ _ (fun h => hz (congrArg Prod.snd h)) _ _

end QG.Scalar.Measurements.Stations
