import QG.Scalar.Measurements.Stations.Readout.StationNumberBlockPull

/-! Bounded matrix entries from the action of the exact number transfers. -/

noncomputable section

open QG.ScalarModel QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationNumberBlock_entry {ι ρ : Type} [Fintype ρ]
    (e : ρ ↪ ι) {H : Hilbert} (v w : (ι → ℕ) → H.E) (z : ℂ)
    (hInner : ∀ p q, ⟪v p,w q⟫_ℂ = if p = q then z else 0)
    (L : Op (StationCountRegister (ρ → ℕ)) → Op H)
    (hMul : ∀ A B, L (A*B) = L A * L B) (hScale : ∀ (c : ℂ) A, L (c • A) = c • L A)
    (hSelf : ∀ p, ∀ a b, let P := outer (stationCountBasis (ρ → ℕ) p) (stationCountBasis _ p)
      ⟪L P a,b⟫_ℂ = ⟪a,L P b⟫_ℂ)
    (hV : ∀ p r, (stationNumberRestrict e r).1 = p →
      L (outer (stationCountBasis _ p) (stationCountBasis _ p)) (v r) = v r)
    (hW : ∀ p q r, (stationNumberRestrict e r).1 = p →
      L (outer (stationCountBasis _ q) (stationCountBasis _ p)) (w r) =
        w ((stationNumberRestrict e).symm (q,(stationNumberRestrict e r).2)))
    (D : Op (StationCountRegister (ρ → ℕ))) (p q : ι → ℕ) :
    ⟪v p, L D (w q)⟫_ℂ =
      if (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2 then
        ⟪stationCountBasis _ (stationNumberRestrict e p).1,
          D (stationCountBasis _ (stationNumberRestrict e q).1)⟫_ℂ * z else 0 := by
  let R := stationNumberRestrict e
  let a := (R p).1
  let b := (R q).1
  let basis := stationCountBasis (ρ → ℕ)
  let P := outer (basis a) (basis a)
  let Q := outer (basis b) (basis b)
  let E := outer (basis a) (basis b)
  let c := ⟪basis a,D (basis b)⟫_ℂ
  have hp : L P (v p) = v p := hV a p rfl
  have hq : L Q (w q) = w q := by
    have hMove : L Q (w q) = w (R.symm (b,(R q).2)) := hW b b q rfl
    have hBack : R.symm (b,(R q).2) = q := R.symm_apply_apply q
    exact hMove.trans (congrArg w hBack)
  have hSandwich : P * (D * Q) = c • E := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [P, Q, E, c, mul_apply_eq_comp, outer, InnerProductSpace.rankOne_apply,
      map_smul, smul_apply, smul_smul, mul_comm]
  have hMatch : p = R.symm (a,(R q).2) ↔ (R p).2 = (R q).2 := by
    constructor
    · intro hpq
      have heq := congrArg R hpq
      rw [R.apply_symm_apply] at heq
      have hSecond := congrArg Prod.snd heq
      exact hSecond
    · intro hpq
      apply R.injective
      rw [R.apply_symm_apply]
      exact Prod.ext rfl hpq
  calc
    _ = ⟪L P (v p), L D (L Q (w q))⟫_ℂ := by rw [hp, hq]
    _ = ⟪v p, L (P * (D * Q)) (w q)⟫_ℂ := by
      simpa only [hMul, mul_apply_eq_comp] using hSelf a (v p) (L D (L Q (w q)))
    _ = c * ⟪v p, w (R.symm (a,(R q).2))⟫_ℂ := by
      rw [hSandwich, hScale, smul_apply, inner_smul_right]
      exact congrArg (fun x : H.E => c * ⟪v p,x⟫_ℂ) (hW b a q rfl)
    _ = _ := by
      rw [hInner]
      change c * (if p = R.symm (a,(R q).2) then z else 0) =
        if (R p).2 = (R q).2 then c * z else 0
      rw [hMatch]
      split_ifs
      · rfl
      · exact mul_zero c

end QG.Scalar.Measurements.Stations
