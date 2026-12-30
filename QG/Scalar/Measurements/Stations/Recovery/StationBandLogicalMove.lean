import QG.Scalar.Measurements.Stations.Recovery.StationSingleBand
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor
import QG.Scalar.Measurements.Stations.Recovery.StationProductLocal
import QG.Scalar.Measurements.Stations.Recovery.StationLogicalUnits

/-! A logical matrix unit acts inside its station band in physical number coordinates. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.RecordTape QG.Recognition QG.Witness QG.Canonical.StationRows
open QG.Scalar.Records (mu_ket)

set_option autoImplicit false

theorem stationBandLogicalMove {N : ℕ} {k : Scale N} {Q : Mask}
    (B : HilbertBasis (StationBandBits k × ℕ) ℂ (StationCountRegister (StationBandNumbers k Q)).E)
    (J : Split (Logical k) (StationCountRegister (Fin k.s → ℕ)) (SurvivorNumber k Q))
    (hJ : ∀ i m y, ⟪stationCountBasis _ y, J.pair (ket i) (stationCountBasis _ m)⟫_ℂ =
      ∏ j, ⟪stationCountBasis _ (stationBandList k Q y j), B (stationBandBits k i j, m j)⟫_ℂ)
    (j : Fin k.s) (a b : StationBandBits k) :
    let e := stationBandPort k Q j
    ∃ X : Op (StationCountRegister (StationBandNumbers k Q)), ∀ y z : SurvivorPorts k Q → ℕ,
      ⟪stationCountBasis _ y, J.left.pull (stationLogicalUnit (stationBandBits k) j a b)
        (stationCountBasis _ z)⟫_ℂ =
      if (∀ r, r ∉ Set.range e → y r = z r) then
        ⟪stationCountBasis _ (y ∘ e), X (stationCountBasis _ (z ∘ e))⟫_ℂ else 0 := by
  dsimp only
  let e := stationBandPort k Q j
  let E := stationBandPorts k Q
  let f := stationBandList (α := ℕ) k Q
  let s := stationNumberRestrict e
  let D := stationRegisterBasis (StationBandBits k)
  let M := stationCountBasis ℕ
  let P := stationBasisSplit D M B (Equiv.refl _)
  let X := P.left.pull (mu a b)
  have hPair (i : StationBandBits k) (m : ℕ) : P.pair (ket i) (M m) = B (i,m) := by
    rw [← stationRegisterBasis_ket i]
    exact stationBasisSplit_pair D M B (Equiv.refl _) i m
  have hX (i : StationBandBits k) (m : ℕ) : X (B (i,m)) = if i = b then B (a,m) else 0 := by
    change P.left.pull (mu a b) (B (i,m)) = _
    rw [← hPair i m, P.first, mu_ket]
    by_cases hi : i = b
    · rw [ite_eq_left hi.symm, ite_eq_left hi, hPair]
    · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]
      exact (pairWith P (M m)).map_zero
  have hRange (r : SurvivorPorts k Q) : r ∈ Set.range e ↔ (E.symm r).1 = j := by
    constructor
    · rintro ⟨t,rfl⟩
      change (E.symm (E (j,t))).1 = j
      rw [E.symm_apply_apply]
    · intro h
      refine ⟨(E.symm r).2, ?_⟩
      change E (j,(E.symm r).2) = r
      rw [← h, Prod.eta, E.apply_symm_apply]
  have hSelected (y : SurvivorPorts k Q → ℕ) : (s y).1 = f y j := rfl
  have hComplement (y z : SurvivorPorts k Q → ℕ) :
      (s y).2 = (s z).2 ↔ ∀ r, r ≠ j → f y r = f z r := by
    change (fun r : {r : SurvivorPorts k Q // r ∉ Set.range e} => y r.val) =
      (fun r : {r : SurvivorPorts k Q // r ∉ Set.range e} => z r.val) ↔ _
    constructor
    · intro h r hr
      funext t
      have hNot : E (r,t) ∉ Set.range e := fun hm =>
        hr (by simpa only [E.symm_apply_apply] using (hRange (E (r,t))).mp hm)
      exact congrFun h ⟨E (r,t),hNot⟩
    · intro h
      funext r
      have hr : (E.symm r.val).1 ≠ j := fun he => r.property ((hRange r.val).mpr he)
      have he := congrFun (h (E.symm r.val).1 hr) (E.symm r.val).2
      change y (E ((E.symm r.val).1,(E.symm r.val).2)) =
        z (E ((E.symm r.val).1,(E.symm r.val).2)) at he
      rw [Prod.eta, E.apply_symm_apply] at he
      exact he
  refine ⟨X, fun y z => ?_⟩
  have hEntry := stationProductLocal (stationBandBits k) f B J hJ j s hSelected hComplement
    a b (stationLogicalUnit (stationBandBits k) j a b)
    (stationLogicalUnit_apply (stationBandBits k) j a b) X
    (fun i m => by by_cases hi : i = b <;> simpa only [hi, ite_true, ite_false] using hX i m) y z
  have hRest : (s y).2 = (s z).2 ↔ ∀ r, r ∉ Set.range e → y r = z r :=
    ⟨fun h r hr => congrFun h ⟨r,hr⟩, fun h => funext fun r => h r.val r.property⟩
  by_cases hr : (s y).2 = (s z).2
  · rw [ite_eq_left (hRest.mp hr)]
    rw [ite_eq_left hr] at hEntry
    exact hEntry
  · rw [ite_eq_right (fun h => hr (hRest.mpr h))]
    rw [ite_eq_right hr] at hEntry
    exact hEntry

end QG.Scalar.Measurements.Stations
