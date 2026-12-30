import QG.Scalar.Measurements.Stations.Recovery.StationLetterRestrict
import QG.Scalar.Measurements.Stations.Recovery.StationSyndromePauli

/-! The exact logical read through the surviving three disks. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Canonical.StationRows
open private survivorLetter from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

set_option autoImplicit false

open private survivorLetterIso survivorLetterMap_ket stationLevel_pos
  from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

variable {N : ℕ} {k : Scale N} {C : Encoder}

private theorem stationLogicalInner_expand {H : Hilbert} {α β : Type} [Fintype α] [Fintype β]
    (v : α → H.E) (w : β → H.E) (c : α → ℂ) (d : β → ℂ) (D : Op H) :
    ⟪∑ a, c a • v a, D (∑ b, d b • w b)⟫_ℂ =
      ∑ a, ∑ b, d b * (conj (c a) * ⟪v a, D (w b)⟫_ℂ) := by
  rw [sum_inner]
  simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right]

private def stationLogicalCoeff (E : Code k C) (i : k.Data) (a : k.Places → Shares.String k.s) : ℂ :=
  ∏ p, ⟪ket (a p), E.outer (ket (i p))⟫_ℂ

private theorem stationLogicalEncoded_entry (E : Code k C) (Q : Mask)
    (i : k.Data) (u : SurvivorBits k Q) (m : Missing k Q) :
    ⟪ket ((stationBitsEquiv k Q).symm (u,m)), E.encode (ket i)⟫_ℂ =
      ∑ a, stationLogicalCoeff E i a * survivorRaw C Q a m u := by
  rw [E.given, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.prod_mul_distrib, stationLogicalCoeff]
  congr 1
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun l _ => ?_
  exact register_ket_inner _ _

private theorem stationLogicalRaw_expand (Q : Mask)
    (a : k.Places → Shares.String k.s) (m : Missing k Q) :
    survivorNumberRaw C Q a m =
      ∑ u : SurvivorBits k Q, survivorRaw C Q a m u • survivorLetter k.level u := by
  unfold survivorNumberRaw
  conv_lhs => rw [← register_sum_kets (survivorRaw C Q a m)]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro u _
  rw [show survivorLetterIso (stationLevel_pos k) (ket u) = survivorLetter k.level u
    from survivorLetterMap_ket k.level u]

private def stationLogicalColumn (E : Code k C) (Q : Mask) (i : k.Data) (m : Missing k Q) :
    (SurvivorNumber k Q).E :=
  ∑ u : SurvivorBits k Q,
    ⟪ket ((stationBitsEquiv k Q).symm (u,m)), E.encode (ket i)⟫_ℂ • survivorLetter k.level u

private theorem stationLogicalColumn_expand (E : Code k C) (Q : Mask) (i : k.Data) (m : Missing k Q) :
    stationLogicalColumn E Q i m = ∑ a, stationLogicalCoeff E i a • survivorNumberRaw C Q a m := by
  simp only [stationLogicalColumn, stationLogicalRaw_expand, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [stationLogicalEncoded_entry E Q i u m, Finset.sum_smul]
  simp only [mul_smul]

private theorem stationLogical_missing_eq (Q : Mask) (b d : k.Codewords) :
    (∀ j : k.Ports, j ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b j = d j) ↔
      ((stationBitsEquiv k Q) b).2 = ((stationBitsEquiv k Q) d).2 := by
  constructor
  · intro h
    funext p l r
    apply h (p,l,r.val)
    rintro ⟨j,hj⟩
    have he : j.val = (p,l,r.val) := hj
    have hk := j.property
    rw [he] at hk
    exact r.property hk
  · intro h j hj
    have hLost : j.2.2 ∉ Q := fun hKept => hj ⟨⟨j,hKept⟩,rfl⟩
    exact congrFun (congrFun (congrFun h j.1) j.2.1) ⟨j.2.2,hLost⟩

theorem stationSurvivorLogical {N : ℕ} {k : Scale N} {C : Encoder}
    (E : Code k C) (Q : Mask) (hQ : Q.card = 3)
    (X : Op (Logical k)) (D : Op (SurvivorNumber k Q))
    (hD : ∀ i j m, ⟪survivorNumberCol C Q i m, D (survivorNumberCol C Q j m)⟫_ℂ =
      ⟪ket i,X (ket j)⟫_ℂ)
    {H : Hilbert} (v w : k.Codewords → H.E) (Y : Op H) (z : ℂ)
    (h : ∀ b d, ⟪v b,Y (w d)⟫_ℂ =
      if ∀ j : k.Ports, j ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b j = d j then
        ⟪survivorLetter k.level (fun p : SurvivorPorts k Q => b p.val),
          D (survivorLetter k.level (fun p : SurvivorPorts k Q => d p.val))⟫_ℂ * z else 0)
    (i j : k.Data) :
    ⟪∑ b : k.Codewords, ⟪ket b,E.encode (ket i)⟫_ℂ • v b,
      Y (∑ d : k.Codewords, ⟪ket d,E.encode (ket j)⟫_ℂ • w d)⟫_ℂ =
      ⟪corrupted E 0 i,X (corrupted E 0 j)⟫_ℂ * z := by
  let B := stationBitsEquiv k Q
  let c (a : k.Data) (r : SurvivorBits k Q × Missing k Q) := ⟪ket (B.symm r), E.encode (ket a)⟫_ℂ
  let L (u : SurvivorBits k Q) := survivorLetter k.level u
  let T (r s : SurvivorBits k Q × Missing k Q) : ℂ :=
    if r.2 = s.2 then c j s * (conj (c i r) * ⟪L r.1, D (L s.1)⟫_ℂ) else 0
  have hEntry (b d : k.Codewords) :
      ⟪v b,Y (w d)⟫_ℂ =
        if (B b).2 = (B d).2 then ⟪L (B b).1,D (L (B d).1)⟫_ℂ * z else 0 :=
    (h b d).trans (if_congr (stationLogical_missing_eq Q b d) rfl rfl)
  have hReindex :
      ⟪∑ b : k.Codewords, ⟪ket b,E.encode (ket i)⟫_ℂ • v b,
        Y (∑ d : k.Codewords, ⟪ket d,E.encode (ket j)⟫_ℂ • w d)⟫_ℂ =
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
    _ = ∑ m, ⟪stationLogicalColumn E Q i m, D (stationLogicalColumn E Q j m)⟫_ℂ := by
      simp only [Fintype.sum_prod_type, T]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [stationLogicalColumn, stationLogicalColumn, stationLogicalInner_expand]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left rfl]
      · intro n _ hn
        exact ite_eq_right (Ne.symm hn)
      · simp
    _ = ⟪corrupted E 0 i,X (corrupted E 0 j)⟫_ℂ := by
      have hRead (a b : k.Places → Shares.String k.s) :
          (∑ m, ⟪survivorNumberRaw C Q a m,D (survivorNumberRaw C Q b m)⟫_ℂ) =
            ⟪ket a,X (ket b)⟫_ℂ := by
        apply missing_sum_unnormalized Q hQ
        intro m
        rw [← survivorNumberCol_scale, ← survivorNumberCol_scale, hD]
      have hZero (a : k.Data) :
          corrupted E 0 a = ∑ b, stationLogicalCoeff E a b • ket b := by
        unfold corrupted stationLogicalCoeff
        have hId : operator (0 : Fin k.s → Fin 4) = 1 := pauli_operator_zero
        simp only [Pi.zero_apply, hId, one_apply_eq_self]
      simp only [stationLogicalColumn_expand, hZero]
      have hExpand (m : Missing k Q) :=
        stationLogicalInner_expand (fun a => survivorNumberRaw C Q a m)
          (fun b => survivorNumberRaw C Q b m) (stationLogicalCoeff E i) (stationLogicalCoeff E j) D
      simp_rw [hExpand]
      rw [stationLogicalInner_expand (fun a => ket a) (fun b => ket b)
        (stationLogicalCoeff E i) (stationLogicalCoeff E j) X]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, hRead]

end QG.Scalar.Measurements.Stations
