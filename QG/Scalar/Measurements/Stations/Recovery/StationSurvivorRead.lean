import QG.Scalar.Measurements.Stations.Recovery.StationSurvivor

/-! The exact weighted entries used in both three-share readings, and the
sum over the missing labels for the unnormalized chronological column. -/

noncomputable section

open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows

set_option autoImplicit false

variable {N : ℕ} {k : Scale N}

private theorem joinStationBits_missing (Q : Mask) (u : SurvivorBits k Q) (m n : Missing k Q) :
    (∀ p j (d : {d : Fin 5 // d ∉ Q}), joinStationBits k Q u m (p,j,d.val) = n p j d) ↔ m = n := by
  constructor
  · intro h
    funext p j d
    have hd := h p j d
    change joinDiskBits Q _ (m p j) d.val = n p j d at hd
    rwa [joinDiskBits_lost] at hd
  · rintro rfl p j d
    exact joinDiskBits_lost Q _ _ d

private theorem joinStationBits_kept (Q : Mask) (u : SurvivorBits k Q) (m : Missing k Q)
    (d : SurvivorPorts k Q) : joinStationBits k Q u m d.val = u d :=
  joinDiskBits_kept Q _ _ ⟨d.val.2.2,d.property⟩

/-- Weight each retained bit by any factor on its own port. The expansion
over all five shares has exactly the canonical missing-word predicate. -/
theorem survivorRaw_weighted (C : Encoder) (Q : Mask) (i : k.Places → Shares.String k.s)
    (m : Missing k Q) (g : k.Ports → Bit → ℂ) :
    (∑ u : SurvivorBits k Q, survivorRaw C Q i m u * ∏ d : SurvivorPorts k Q, g d.val (u d)) =
      ∑ bits : k.Codewords,
        if ∀ p j (d : {d : Fin 5 // d ∉ Q}), bits (p,j,d.val) = m p j d then
          (∏ p : k.Places, ∏ j : Fin k.s,
            ⟪ket (fun d => bits (p,j,d)), C (ket (i p j))⟫_ℂ) *
          ∏ d ∈ Finset.univ.filter (fun d : k.Ports => d.2.2 ∈ Q), g d (bits d)
        else 0 := by
  let f (bits : k.Codewords) :=
    if ∀ p j (d : {d : Fin 5 // d ∉ Q}), bits (p,j,d.val) = m p j d then
      (∏ p : k.Places, ∏ j : Fin k.s,
        ⟪ket (fun d => bits (p,j,d)), C (ket (i p j))⟫_ℂ) *
      ∏ d ∈ Finset.univ.filter (fun d : k.Ports => d.2.2 ∈ Q), g d (bits d)
    else 0
  change _ = ∑ bits, f bits
  rw [← (stationBitsEquiv k Q).symm.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single m]
  · change _ = f (joinStationBits k Q u m)
    unfold f
    rw [ite_eq_left ((joinStationBits_missing Q u m m).mpr rfl)]
    congr 1
    · change (∏ p, ∏ j, C (ket (i p j))
        (joinDiskBits Q (survivorPlaceBits u p j) (m p j))) = _
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
      exact (register_ket_inner (joinDiskBits Q (survivorPlaceBits u p j) (m p j))
        (C (ket (i p j)))).symm
    · calc
        _ = ∏ d : SurvivorPorts k Q, g d.val (joinStationBits k Q u m d.val) :=
          Finset.prod_congr rfl fun d _ => congrArg (g d.val) (joinStationBits_kept Q u m d).symm
        _ = _ := (Finset.prod_subtype (Finset.univ.filter (fun d : k.Ports => d.2.2 ∈ Q))
          (by simp) (fun d => g d (joinStationBits k Q u m d))).symm
  · intro n _ hn
    change f (joinStationBits k Q u n) = 0
    exact ite_eq_right (fun h => hn ((joinStationBits_missing Q u n m).mp h))
  · simp

theorem survivorColumn_weighted (C : Encoder) (Q : Mask) (i : k.Places → Shares.String k.s)
    (m : Missing k Q) (g : k.Ports → Bit → ℂ) :
    (∑ u : SurvivorBits k Q, survivorColumn C Q i m u * ∏ d : SurvivorPorts k Q, g d.val (u d)) =
      (2 : ℂ) ^ (Fintype.card k.Places * k.s) * ∑ bits : k.Codewords,
        if ∀ p j (d : {d : Fin 5 // d ∉ Q}), bits (p,j,d.val) = m p j d then
          (∏ p : k.Places, ∏ j : Fin k.s,
            ⟪ket (fun d => bits (p,j,d)), C (ket (i p j))⟫_ℂ) *
          ∏ d ∈ Finset.univ.filter (fun d : k.Ports => d.2.2 ∈ Q), g d (bits d)
        else 0 := by
  rw [← survivorRaw_weighted C Q i m g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change ((2 : ℂ) ^ (Fintype.card k.Places * k.s) * survivorRaw C Q i m u) * _ = _
  rw [mul_assoc]

theorem missing_card (Q : Mask) (hQ : Q.card = 3) :
    Fintype.card (Missing k Q) = (2 : ℕ) ^ (2 * (Fintype.card k.Places * k.s)) := by
  simp only [Missing, Fintype.card_fun, Fintype.card_fin, lostDisks_card Q hQ, ← pow_mul]
  congr 1
  ring

/-- Any two compatible physical embeddings of the unnormalized columns
have the exact summed missing-index entry once the normalized entry is
known. All spectator factors may be included in the ambient Hilbert space. -/
theorem missing_sum_unnormalized {H : Hilbert} (Q : Mask) (hQ : Q.card = 3)
    (u v : Missing k Q → H.E) (T : Op H) (z : ℂ)
    (h : ∀ m,
      ⟪(2 : ℂ) ^ (Fintype.card k.Places * k.s) • u m,
        T ((2 : ℂ) ^ (Fintype.card k.Places * k.s) • v m)⟫_ℂ = z) :
    (∑ m, ⟪u m, T (v m)⟫_ℂ) = z := by
  let n := Fintype.card k.Places * k.s
  let c : ℂ := 2^n
  have hc : c*c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hcount : (Fintype.card (Missing k Q) : ℂ) = c*c := by
    rw [missing_card Q hQ, Nat.cast_pow, Nat.cast_ofNat]
    change (2:ℂ) ^ (2*n) = 2^n * 2^n
    rw [← pow_add, two_mul]
  have he (m : Missing k Q) : c*c * ⟪u m, T (v m)⟫_ℂ = z := by
    have hm := h m
    change ⟪c • u m, T (c • v m)⟫_ℂ = z at hm
    simpa only [map_smul, inner_smul_left, inner_smul_right, c, map_pow, map_ofNat, mul_assoc] using hm
  apply mul_left_cancel₀ hc
  simp_rw [Finset.mul_sum, he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount]

end QG.Scalar.Measurements.Stations
