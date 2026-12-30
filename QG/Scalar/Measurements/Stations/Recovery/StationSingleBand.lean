import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

/-! Restrict the normalized three-share columns to each individual band. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {N : ℕ} (k : Scale N) (Q : Mask)

abbrev stationSingleScale : Scale N where
  s := 1
  rows := k.rows
  cols := k.cols
  usable := ⟨Nat.one_pos,(Nat.cast_le.mpr k.usable.1).trans k.usable.2.1,k.usable.2.2⟩
  level := k.level
  large := k.large

abbrev StationBandBits := k.Places → Shares.String 1
abbrev StationBandPorts := SurvivorPorts (stationSingleScale k) Q
abbrev StationBandNumbers := StationBandPorts k Q → ℕ

def stationBandBits : (k.Places → Shares.String k.s) ≃ (Fin k.s → StationBandBits k) where
  toFun i j p _ := i p j
  invFun i p j := i j p 0
  left_inv _ := rfl
  right_inv i := by funext j p a; rw [Subsingleton.elim a 0]

def stationBandPorts : (Fin k.s × StationBandPorts k Q) ≃ SurvivorPorts k Q where
  toFun j := ⟨(j.2.val.1,j.1,j.2.val.2.2),j.2.property⟩
  invFun i := (i.val.2.1,⟨(i.val.1,0,i.val.2.2),i.property⟩)
  left_inv j := by
    refine Prod.ext rfl (Subtype.ext ?_)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact Subsingleton.elim _ _
  right_inv _ := rfl

def stationBandPort (j : Fin k.s) : StationBandPorts k Q ↪ SurvivorPorts k Q where
  toFun t := stationBandPorts k Q (j,t)
  inj' _ _ h := congrArg Prod.snd ((stationBandPorts k Q).injective h)

def stationBandList {α : Type} : (SurvivorPorts k Q → α) ≃ (Fin k.s → StationBandPorts k Q → α) where
  toFun f j t := f (stationBandPort k Q j t)
  invFun g t := g ((stationBandPorts k Q).symm t).1 ((stationBandPorts k Q).symm t).2
  left_inv f := by
    funext t
    change f (stationBandPorts k Q ((stationBandPorts k Q).symm t)) = f t
    rw [Equiv.apply_symm_apply]
  right_inv g := by
    funext j t
    change g ((stationBandPorts k Q).symm (stationBandPorts k Q (j,t))).1
      ((stationBandPorts k Q).symm (stationBandPorts k Q (j,t))).2 = _
    rw [Equiv.symm_apply_apply]

def stationBandMissing (m : Missing k Q) (j : Fin k.s) : Missing (stationSingleScale k) Q :=
  fun p _ => m p j

theorem stationBandEntry (C : Encoder) (i : k.Places → Shares.String k.s) (m : Missing k Q)
    (n : SurvivorPorts k Q → ℕ) :
    ⟪stationCountBasis _ n, survivorNumberCol C Q i m⟫_ℂ =
      ∏ j : Fin k.s, ⟪stationCountBasis _ (stationBandList k Q n j),
        survivorNumberCol (k := stationSingleScale k) C Q
          (stationBandBits k i j) (stationBandMissing k Q m j)⟫_ℂ := by
  rw [survivorNumberCol_entry]
  have hOne (j : Fin k.s) := survivorNumberCol_entry (k := stationSingleScale k) C Q
    (stationBandBits k i j) (stationBandMissing k Q m j) (stationBandList k Q n j)
  simp_rw [hOne]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (stationBandList k Q) _ _ fun u => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp_rw [survivorColumn_apply]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro p _
    rw [Fintype.prod_unique]
    rfl
  · rw [← (stationBandPorts k Q).prod_comp (fun j => (letterCoeff k.level (u j) (n j) : ℂ)),
      Fintype.prod_prod_type]
    rfl

end QG.Scalar.Measurements.Stations
