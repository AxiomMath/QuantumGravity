import QG.Scalar.Measurements.Stations.Recovery.StationCode
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorLogical

/-! The station inner isometry and its exact read through the surviving disks. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Scalar.Records QG.Canonical.StationRows
open private stationCurry from QG.Scalar.Measurements.Stations.Recovery.StationCode
open private survivorLetter from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber
open private stationLogicalInner_expand stationLogicalRaw_expand stationLogical_missing_eq
  from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorLogical

set_option autoImplicit false

/-- Apply the supplied five-share isometry at each place and band. -/
def stationInnerIso {N : ℕ} (k : Scale N) (C : Encoder) :
    Iso (Logical k) (Register k.Codewords) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (stationCurry k).symm).toLinearIsometry.comp
    (tensorRegisterIso (η := k.Places) (tensorRegisterIso (η := Fin k.s) C))

theorem stationInnerIso_entry {N : ℕ} (k : Scale N) (C : Encoder)
    (i : k.Places → Shares.String k.s) (b : k.Codewords) :
    ⟪ket b, stationInnerIso k C (ket i)⟫_ℂ =
      ∏ p, ∏ j, ⟪ket (fun d => b (p,j,d)), C (ket (i p j))⟫_ℂ := by
  rw [register_ket_inner]
  change tensorRegisterIso (η := k.Places) (tensorRegisterIso (η := Fin k.s) C)
    (ket i) (stationCurry k b) = _
  rw [tensorRegisterIso_ket_entry]
  apply Finset.prod_congr rfl
  intro p _
  rw [tensorRegisterIso_ket_entry]
  exact Finset.prod_congr rfl fun j _ => (register_ket_inner _ _).symm

/-- The code's given entries identify it with the outer encoder followed by the inner isometry. -/
theorem stationInnerIso_outer {N : ℕ} {k : Scale N} {C : Encoder} (E : Code k C) :
    (stationInnerIso k C).comp (tensorRegisterIso E.outer) = E.encode := by
  have hMaps : ((stationInnerIso k C).comp (tensorRegisterIso E.outer)).toContinuousLinearMap =
      E.encode.toContinuousLinearMap := by
    apply onTotal (ket_total k.Data)
    intro i
    apply eqByTotal (ket_total k.Codewords)
    intro b
    change ⟪ket b, stationInnerIso k C (tensorRegisterIso E.outer (ket i))⟫_ℂ =
      ⟪ket b, E.encode (ket i)⟫_ℂ
    rw [E.given]
    conv_lhs => rw [← register_sum_kets (tensorRegisterIso E.outer (ket i))]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    let f (p : k.Places) (u : Shares.String k.s) : ℂ :=
      ⟪ket u, E.outer (ket (i p))⟫_ℂ * ∏ j, ⟪ket (fun d => b (p,j,d)), C (ket (u j))⟫_ℂ
    change _ = ∏ p, ∑ u, f p u
    rw [Fintype.prod_sum f]
    apply Finset.sum_congr rfl
    intro a _
    change tensorRegisterIso E.outer (ket i) a * ⟪ket b, stationInnerIso k C (ket a)⟫_ℂ =
      ∏ p, ⟪ket (a p), E.outer (ket (i p))⟫_ℂ *
        ∏ j, ⟪ket (fun d => b (p,j,d)), C (ket (a p j))⟫_ℂ
    rw [stationInnerIso_entry k C a b, tensorRegisterIso_ket_entry E.outer i a,
      Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [register_ket_inner]
  exact LinearIsometry.ext fun x => DFunLike.congr_fun hMaps x

private theorem stationInnerRaw_entry {N : ℕ} {k : Scale N} (C : Encoder) (Q : Mask)
    (i : k.Places → Shares.String k.s) (u : SurvivorBits k Q) (m : Missing k Q) :
    ⟪ket ((stationBitsEquiv k Q).symm (u,m)), stationInnerIso k C (ket i)⟫_ℂ =
      survivorRaw C Q i m u := by
  rw [stationInnerIso_entry]
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  exact register_ket_inner _ _

/-- The retained read on the station inner isometry preserves the supplied logical matrix entry. -/
theorem stationInnerLogical {N : ℕ} {k : Scale N} {C : Encoder}
    (Q : Mask) (hQ : Q.card = 3)
    (X : Op (Logical k)) (D : Op (SurvivorNumber k Q))
    (hD : ∀ i j m, ⟪survivorNumberCol C Q i m, D (survivorNumberCol C Q j m)⟫_ℂ =
      ⟪ket i,X (ket j)⟫_ℂ)
    {H : Hilbert} (v w : k.Codewords → H.E) (Y : Op H) (z : ℂ)
    (h : ∀ b d, ⟪v b,Y (w d)⟫_ℂ =
      if ∀ j : k.Ports, j ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b j = d j then
        ⟪survivorLetter k.level (fun p : SurvivorPorts k Q => b p.val),
          D (survivorLetter k.level (fun p : SurvivorPorts k Q => d p.val))⟫_ℂ * z else 0)
    (i j : k.Places → Shares.String k.s) :
    ⟪∑ b : k.Codewords, ⟪ket b,stationInnerIso k C (ket i)⟫_ℂ • v b,
      Y (∑ d : k.Codewords, ⟪ket d,stationInnerIso k C (ket j)⟫_ℂ • w d)⟫_ℂ =
      ⟪ket i,X (ket j)⟫_ℂ * z := by
  let B := stationBitsEquiv k Q
  let c (a : k.Places → Shares.String k.s) (r : SurvivorBits k Q × Missing k Q) :=
    ⟪ket (B.symm r), stationInnerIso k C (ket a)⟫_ℂ
  let L (u : SurvivorBits k Q) := survivorLetter k.level u
  let T (r s : SurvivorBits k Q × Missing k Q) : ℂ :=
    if r.2 = s.2 then c j s * (conj (c i r) * ⟪L r.1, D (L s.1)⟫_ℂ) else 0
  have hEntry (b d : k.Codewords) :
      ⟪v b, Y (w d)⟫_ℂ =
        if (B b).2 = (B d).2 then ⟪L (B b).1, D (L (B d).1)⟫_ℂ * z else 0 :=
    (h b d).trans (if_congr (stationLogical_missing_eq Q b d) rfl rfl)
  have hRaw (a : k.Places → Shares.String k.s) (m : Missing k Q) :
      survivorNumberRaw C Q a m = ∑ u : SurvivorBits k Q, c a (u,m) • L u := by
    rw [stationLogicalRaw_expand]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show c a (u,m) = survivorRaw C Q a m u from stationInnerRaw_entry C Q a u m]
  have hReindex :
      ⟪∑ b : k.Codewords, ⟪ket b, stationInnerIso k C (ket i)⟫_ℂ • v b,
        Y (∑ d : k.Codewords, ⟪ket d, stationInnerIso k C (ket j)⟫_ℂ • w d)⟫_ℂ =
        (∑ r, ∑ s, T r s) * z := by
    rw [stationLogicalInner_expand]
    simp only [Finset.sum_mul]
    refine Fintype.sum_equiv B _ _ fun b => ?_
    refine Fintype.sum_equiv B _ _ fun d => ?_
    rw [hEntry]
    simp only [T, c, Equiv.symm_apply_apply]
    split <;> simp [mul_assoc]
  rw [hReindex]
  congr 1
  calc
    _ = ∑ m, ⟪survivorNumberRaw C Q i m, D (survivorNumberRaw C Q j m)⟫_ℂ := by
      simp only [Fintype.sum_prod_type, T]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hRaw i m, hRaw j m, stationLogicalInner_expand]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left rfl]
      · intro n _ hn
        exact ite_eq_right (Ne.symm hn)
      · simp
    _ = _ := by
      apply missing_sum_unnormalized Q hQ
      intro m
      rw [← survivorNumberCol_scale, ← survivorNumberCol_scale, hD]

end QG.Scalar.Measurements.Stations
