import QG.Scalar.Measurements.Stations.Recovery.StationSingleBand
import QG.Scalar.Measurements.Stations.Recovery.StationLogicalUnits
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Single-band marginals of a logical channel with the other inputs fixed at zero. -/

noncomputable section

open scoped Classical BigOperators InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Scalar.Records
open QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A logical channel induces band channels by inserting zero spectators before it
and reading a single band afterward. -/
theorem stationBandChannels {N : ℕ} {k : Scale N}
    (Ψ : Channel (Logical k) (Logical k)) {ε : ℝ}
    (h : ∀ X : Op (Logical k), ‖X‖ ≤ 1 → ∀ x u : (Logical k).E, ‖x‖ = 1 → ‖u‖ = 1 →
      ‖⟪x,Ψ.pull X u⟫_ℂ - ⟪x,X u⟫_ℂ‖ ≤ ε) :
    let e := stationBandBits k
    let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
    ∃ A : Fin k.s → Channel (Register (StationBandBits k)) (Register (StationBandBits k)),
      (∀ j, ∀ x u : (Register (StationBandBits k)).E, ‖x‖ = 1 → ‖u‖ = 1 →
        ‖⟪x,(A j).pull (outer x u) u⟫_ℂ - 1‖ ≤ ε) ∧
      ∀ j x u a b, ⟪ket x,(A j).pull (mu a b) (ket u)⟫_ℂ =
        ⟪ket (embed j x),Ψ.pull (stationLogicalUnit e j a b) (ket (embed j u))⟫_ℂ := by
  intro e embed
  let Bits := StationBandBits k
  let Other (j : Fin k.s) := {l : Fin k.s // l ≠ j} → Bits
  let split (j : Fin k.s) := e.trans (Equiv.funSplitAt j Bits)
  let J (j : Fin k.s) : Split (Register Bits) (Register (Other j)) (Logical k) :=
    registerSplit (split j)
  let zeroWord (j : Fin k.s) : Other j := fun _ => 0
  let z (j : Fin k.s) : (Register (Other j)).E := ket (zeroWord j)
  have hz (j : Fin k.s) : ‖z j‖ = 1 :=
    (EuclideanSpace.basisFun (Other j) ℂ).norm_eq_one (zeroWord j)
  let V (j : Fin k.s) : Iso (Register Bits) (Logical k) :=
    { toLinearMap := (pairWith (J j) (z j)).toLinearMap
      norm_map' := fun x => by
        change ‖(J j).pair x (z j)‖ = ‖x‖
        rw [pairNorm, hz, mul_one] }
  let A (j : Fin k.s) := postChannel (inclusionChannel (V j)) (postChannel Ψ (J j).left)
  have hPair (j : Fin k.s) (a : Fin k.s → Bits) :
      (J j).pair (ket (a j)) (ket (fun l : {l : Fin k.s // l ≠ j} => a l)) =
        ket (e.symm a) := by
    have he := registerSplit_ket (split j) (e.symm a)
    change (J j).pair (ket (e (e.symm a) j))
      (ket (fun l : {l : Fin k.s // l ≠ j} => e (e.symm a) l)) = ket (e.symm a) at he
    simpa only [e.apply_symm_apply] using he
  have hUpdate (j : Fin k.s) (a : Fin k.s → Bits) (b : Bits) :
      (J j).pair (ket b) (ket (fun l : {l : Fin k.s // l ≠ j} => a l)) =
        ket (e.symm (Function.update a j b)) := by
    have hOther : (fun l : {l : Fin k.s // l ≠ j} => Function.update a j b l) =
        (fun l : {l : Fin k.s // l ≠ j} => a l) :=
      funext fun l => Function.update_of_ne l.property b a
    simpa only [Function.update_self, hOther] using hPair j (Function.update a j b)
  have hV (j : Fin k.s) (a : Bits) : V j (ket a) = ket (embed j a) := by
    change (J j).pair (ket a) (z j) = _
    exact hUpdate j (fun _ => 0) a
  have hUnit (j : Fin k.s) (a b : Bits) : (J j).left.pull (mu a b) = stationLogicalUnit e j a b := by
    apply onTotal (ket_total (k.Places → Shares.String k.s))
    intro i
    have hi : (J j).pair (ket (e i j)) (ket (fun l : {l : Fin k.s // l ≠ j} => e i l)) =
        ket i := by simpa only [e.symm_apply_apply] using hPair j (e i)
    calc
      _ = (J j).pair (mu a b (ket (e i j))) (ket (fun l : {l : Fin k.s // l ≠ j} => e i l)) := by
        rw [← hi, (J j).first]
      _ = _ := by
        rw [mu_ket, stationLogicalUnit_apply]
        by_cases hb : e i j = b
        · rw [ite_eq_left hb, ite_eq_left hb.symm]
          exact hUpdate j (e i) a
        · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
          exact (pairWith (J j) _).map_zero
  have hRead (j : Fin k.s) (X : Op (Register Bits)) (x u : (Register Bits).E) :
      ⟪x,(A j).pull X u⟫_ℂ = ⟪V j x,Ψ.pull ((J j).left.pull X) (V j u)⟫_ℂ := by
    simp only [A, postChannel_pull, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
    rw [sandwichEntry]
    rfl
  refine ⟨A, ?_, ?_⟩
  · intro j x u hx hu
    let X := (J j).left.pull (outer x u)
    have hX : ‖X‖ ≤ 1 := by
      apply (pullNorm (J j).left.toOperation (outer x u)).trans
      rw [outer, InnerProductSpace.norm_rankOne, hx, hu, mul_one]
    have hRef : ⟪V j x, X (V j u)⟫_ℂ = 1 := by
      have hSelf : outer x u u = x := by
        simp [outer, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu]
      change ⟪(J j).pair x (z j), (J j).left.pull (outer x u) ((J j).pair u (z j))⟫_ℂ = 1
      rw [(J j).first, hSelf, (J j).inner, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hx, hz, RCLike.ofReal_one, one_pow, mul_one]
    rw [hRead, ← hRef]
    exact h X hX (V j x) (V j u) (((V j).norm_map x).trans hx) (((V j).norm_map u).trans hu)
  · intro j x u a b
    rw [hRead, hV, hV, hUnit]

end QG.Scalar.Measurements.Stations
