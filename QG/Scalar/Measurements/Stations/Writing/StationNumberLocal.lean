import QG.Scalar.Measurements.Stations.Readout.StationNumberBlockPull
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor

/-! Number operators on an embedded sublist of a passive band. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Records (right_outer split_commute swapLegs)
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationPull_commute stationPull_symm from
  QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

/-- Separate the occupations on the embedded ports from all other labels. -/
def stationPortIndex {N : ℕ} {k : Scale N} {ρ : Type} (A : Layout k) (e : ρ ↪ A.Ports) :
    RegisterIndex A ≃ (ρ → ℕ) × (({j : A.Ports // j ∉ Set.range e} → ℕ) × (A.Keys → Bool)) :=
  (Equiv.prodCongr (stationNumberRestrict e) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- The selected number moves implement a matrix unit without changing the
complementary occupations, key flags, or column multiplicity. -/
theorem stationPortBlock {N : ℕ} {k : Scale N} {ρ : Type} [Fintype ρ]
    {A : Layout k} {H : Hilbert} (T : Columns H (RegisterIndex A)) (e : ρ ↪ A.Ports)
    (F : StationColumnFactor T (stationPortIndex A e)) (p q : ρ → ℕ) :
    stationNumberBlock (fun j => stationNumberMove T (e j)) p q =
      F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p)) := by
  apply onTotal (stationColumns_total T)
  rintro ⟨⟨r,y⟩,v⟩
  let R := stationNumberRestrict e
  let E := stationPortIndex A e
  have hApply := stationNumberBlock_apply (fun j => stationNumberMove T (e j))
    e (fun a => T.V (a,y) v)
    (fun j n m a => stationNumberMove_apply T (e j) n m a y v) p q r
  have hDest : E (R.symm (q,(R r).2),y) = (q,(E (r,y)).2) := by
    change ((R (R.symm (q,(R r).2))).1, (R (R.symm (q,(R r).2))).2, y) = (q,(R r).2,y)
    rw [R.apply_symm_apply]
  change stationNumberBlock (fun j => stationNumberMove T (e j)) p q (T.V (r,y) v) =
    F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p)) (T.V (r,y) v)
  rw [hApply]
  conv_rhs =>
    rw [← F.column (r,y) v, F.split.first, outer, InnerProductSpace.rankOne_apply, stationBasis_inner]
  by_cases hp : (R r).1 = p
  · have hp' : p = (E (r,y)).1 := hp.symm
    rw [ite_eq_left hp, ite_eq_left hp', one_smul, ← F.column (R.symm (q,(R r).2),y) v]
    change F.split.pair (stationCountBasis _ (E (R.symm (q,(R r).2),y)).1)
      (F.restSplit.pair (stationCountBasis _ (E (R.symm (q,(R r).2),y)).2) v) = _
    rw [hDest]
  · have hp' : p ≠ (E (r,y)).1 := Ne.symm hp
    rw [ite_eq_right hp, ite_eq_right hp', zero_smul]
    exact ((pairWith F.split _).map_zero).symm

/-- A slice along one reference basis vector recovers the operator on the
right leg from commutation with the matrix units out of that vector. -/
private theorem stationLeft_commute_of_basis {H K L : Hilbert} {α : Type}
    (J : Split H K L) (b : HilbertBasis α ℂ H.E) (p : α) (W : Op L)
    (h : ∀ q, Commute W (J.left.pull (outer (b q) (b p)))) (X : Op H) :
    Commute W (J.left.pull X) := by
  let A := sandwich (pairWith (swapLegs J) (b p)) W
  have hW : J.right.pull A = W := by
    apply onTotal (stationColumns_total (stationSplitColumns J b))
    rintro ⟨q,v⟩
    change J.right.pull A (J.pair (b q) v) = W (J.pair (b q) v)
    have hv := DFunLike.congr_fun (h q).eq (J.pair (b p) v)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, J.first, outer,
      InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1 p] at hv
    simp only [one_pow, RCLike.ofReal_one, one_smul] at hv
    rw [J.second, hv, ← show outer (b q) (b p) = InnerProductSpace.rankOne ℂ (b q) (b p) from rfl]
    change J.pair (b q) (A v) =
      (swapLegs J).right.pull (outer (b q) (b p)) (W (J.pair (b p) v))
    rw [right_outer]
    rfl
  rw [← hW]
  exact (split_commute J X A).symm

theorem stationNumberLocal {N : ℕ} {k : Scale N} {ρ : Type} [Fintype ρ] {A : Layout k}
    {Q : Mask} {H : Hilbert} (T : Columns H (RegisterIndex A)) (e : ρ ↪ A.Ports)
    (F : StationColumnFactor T (stationPortIndex A e))
    (U : Unitary H H) (hu : PassiveUndo A T Q U) (i : Fin k.s) (he : ∀ j, (e j).2.1 = i)
    (X : Op (StationCountRegister (ρ → ℕ))) (C : Op H)
    (hc : ∀ j : A.Ports, j.2.1 = i → ∀ n m, Commute C (stationNumberMove T j n m)) :
    Commute C (pullOp U (F.split.left.pull X)) := by
  have hBack (D : Op H) : pullOp U.symm (pullOp U D) = D := by
    simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm U.symm D
  let p : ρ → ℕ := fun _ => 0
  have hUnits (q : ρ → ℕ) : Commute (pullOp U.symm C)
      (F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p))) := by
    have h := stationNumberBlock_passive T U hu i e he p q C hc
    rw [stationPortBlock T e F] at h
    simpa only [hBack] using stationPull_commute U.symm h
  have h := stationLeft_commute_of_basis F.split (stationCountBasis _) p (pullOp U.symm C) hUnits X
  simpa only [stationPull_symm] using stationPull_commute U h

end QG.Scalar.Measurements.Stations
