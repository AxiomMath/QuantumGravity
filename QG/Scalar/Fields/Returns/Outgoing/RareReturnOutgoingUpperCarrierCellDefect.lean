import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCarrierWidth
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCompressionWidth
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

/-! Combine the physical cell width and the carrier's occupation width
on the original number slices. -/

noncomputable section

open Set QG.Spectral

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical LogMass RadialDelay UpperClock Scattering
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private upperEnergySymbol_borel from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
open private upperCarrier_inverse_cell from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCarrierWidth
open private cellRadial_cell_left from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private upperEdge_nonneg upperWidth_rapid numberAt_norm_le_one numberAt_idempotent
  inverseNumber_on_numberAt upper_count_weight_of_sectors upperCompression_number
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCompressionWidth

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}

/-- The actual carrier commutator gains arbitrary powers of the physical
cell ceiling and the original incident number, simultaneously. -/
theorem rareReturn_outgoing_upper_carrier_cell_defect (d : Design c M)
    (T : Carrier x ϑ (fun n => some (d.d n)))
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (k j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i (v : x.H.E),
      let E := rareReturnUpperCellEnergy x M i
      let B := cellRadial (M := M) T i
      ‖(E * B - B * E) v‖ ≤ C * ((1 + M.edge (i+1))^k)⁻¹ *
        ‖closingInverseNumber S c.hbar j v‖ := by
  obtain ⟨C, hC, hWidth⟩ := upperWidth_rapid M (2*k+1)
  obtain ⟨K, hK, hCarrier⟩ := rareReturn_outgoing_upper_cell_carrier_width d T S hF (2*j)
  let A := Real.sqrt (K * c.mass^2 * C * ‖T.op‖)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨A, hA, fun i v => ?_⟩
  let E := rareReturnUpperCellEnergy x M i
  let B := cellRadial (M := M) T i
  let J := E * B - B * E
  let Q := cellProjection x M i
  let u := 1 + M.edge (i+1)
  let δ := M.edge (i+1) - M.edge i
  have hu : 0 < u := by dsimp [u]; linarith [upperEdge_nonneg M (i+1)]
  have hQ (w : x.H.E) : Q (Q w) = Q w :=
    DFunLike.congr_fun (cellProjection_idempotent x M i) w
  have hJ (w : x.H.E) : J (Q w) = J w := by
    have hEQ : E (Q w) = E w := by
      let U := cellEvent c M i
      have hU := cellEvent_measurable c M i
      have he : U.indicator freq * ind U = U.indicator freq := by
        funext a
        by_cases ha : a ∈ U <;> simp [ind, ha]
      change x.F.energy.bounded (U.indicator freq) (x.F.energy.P U w) = _
      rw [← boundedInd _ hU, boundedMul _ (upperEnergySymbol_borel c M i) (indBB hU), he]
      rfl
    have hBQ : B (Q w) = B w := by
      change Q (T.op (Q (Q w))) = Q (T.op (Q w))
      rw [hQ]
    simp only [J, sub_apply, mul_apply_eq_comp, hEQ, hBQ]
  have hHigh (w : x.H.E) :
      ‖J w‖ ≤ K * (c.mass * M.edge (i+1)) * ‖closingInverseNumber S c.hbar (2*j) w‖ := by
    have hE := rareReturn_upperCellEnergy_graph i (Q w) (hQ w)
    obtain ⟨e, he, hen⟩ := hCarrier i hE
    have hEb := rareReturn_upperCellEnergy_graph i (B (Q w)) (cellRadial_cell_left T i _)
    have hDefect : J w = e := by
      rw [← hJ w]
      change E (B (Q w)) - B (E (Q w)) = e
      rw [graphUnique hEb he, add_sub_cancel_left]
    rw [hDefect]
    have hG := upperCarrier_inverse_cell (M := M) S hF (2*j) i w
    rw [hG] at hen
    exact hen.trans (mul_le_mul_of_nonneg_left
      (reached_projection_contract x.F.energy (cellEvent_measurable c M i) _)
      (mul_nonneg hK (mul_nonneg (planck_pos c).le (upperEdge_nonneg M (i+1)))))
  have hMass : 0 ≤ c.mass := (planck_pos c).le
  have hδ : 0 ≤ δ := sub_nonneg.mpr (M.ordered.monotone (Nat.le_succ i))
  have hMid : ‖J‖ ≤ c.mass * δ * ‖T.op‖ :=
    (rareReturn_upperCellEnergy_commutator i B (cellRadial_commutes_with_cell T i)).trans
      (mul_le_mul_of_nonneg_left (upper_cellRadial_norm_le M T i) (mul_nonneg hMass hδ))
  have hComm (n : ℕ) : Commute J (CellFrame.numberAt x n) := by
    let P := CellFrame.numberAt x n
    have hE : Commute E P :=
      (bounded_commutes_of_events x.F.energy P (fun _ h =>
        (energy_number_commute x h (measurableSet_singleton (n : ℝ))).symm)
        (upperEnergySymbol_borel c M i)).symm
    have hB : Commute B P := ((energy_number_commute x (cellEvent_measurable c M i)
      (measurableSet_singleton (n : ℝ))).mul_left
        (carrier_number_commute T (measurableSet_singleton (n : ℝ)))).mul_left
          (energy_number_commute x (cellEvent_measurable c M i) (measurableSet_singleton (n : ℝ)))
    exact (hE.mul_left hB).sub_left (hB.mul_left hE)
  rw [closingInverseNumber, ← hF]
  refine upper_count_weight_of_sectors J j (mul_nonneg hA (inv_nonneg.mpr (by positivity)))
    hComm (fun n => ?_) v
  let N := CellFrame.numberAt x n
  let a := 1 + (n : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have h1 : ‖J * N‖ ≤ c.mass * δ * ‖T.op‖ :=
    (norm_mul_le J N).trans ((mul_le_of_le_one_right (norm_nonneg _) (numberAt_norm_le_one x n)).trans hMid)
  have hPrice : 0 ≤ K * (c.mass * M.edge (i+1)) :=
    mul_nonneg hK (mul_nonneg hMass (upperEdge_nonneg M (i+1)))
  have h2 : ‖J * N‖ ≤ K * (c.mass * M.edge (i+1)) * (a ^ (2*j))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hPrice
      (inv_nonneg.mpr (pow_nonneg ha.le _))) fun w => ?_
    change ‖J (N w)‖ ≤ _
    have h := hHigh (N w)
    have hN : ‖closingInverseNumber S c.hbar (2*j) (N w)‖ =
        (a ^ (2*j))⁻¹ * ‖N w‖ := by
      have hcomm := bounded_commutes_of_events x.F.number N (fun _ he =>
        projectionsCommute x.F.number (measurableSet_singleton (n : ℝ)) he)
        (closingInverseNumberSymbol_borel (2*j))
      have hwEq : closingInverseNumber S c.hbar (2*j) (N w) =
          N (x.F.number.bounded (closingInverseNumberSymbol (2*j)) w) := by
        rw [closingInverseNumber, ← hF]
        exact DFunLike.congr_fun hcomm.symm.eq w
      rw [hwEq]
      exact inverseNumber_on_numberAt x (2*j) n w
    rw [hN, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((N.le_opNorm w).trans
      ((mul_le_mul_of_nonneg_right (numberAt_norm_le_one x n) (norm_nonneg w)).trans_eq
        (one_mul _))) (mul_nonneg hPrice (inv_nonneg.mpr (pow_nonneg ha.le _))))
  change ‖J * N‖ ≤ (A * (u^k)⁻¹) * (a^j)⁻¹
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) hA).mp
  rw [Real.sq_sqrt (by positivity)]
  have hs := mul_le_mul h1 h2 (norm_nonneg (J * N))
    (mul_nonneg (mul_nonneg hMass hδ) (norm_nonneg _))
  rw [← pow_two] at hs
  calc
    (‖J * N‖ * (u^k * a^j))^2
      ≤ (c.mass * δ * ‖T.op‖ * (K * (c.mass * M.edge (i+1)) * (a^(2*j))⁻¹)) *
          (u^k * a^j)^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = K * c.mass^2 * (u^(2*k) * δ * M.edge (i+1)) * ‖T.op‖ := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm j 2]
      field_simp
    _ ≤ K * c.mass^2 * C * ‖T.op‖ := by
      gcongr
      calc
        u^(2*k) * δ * M.edge (i+1) ≤ u^(2*k) * δ * u :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
        _ = u^(2*k+1) * δ := by rw [pow_succ]; ring
        _ ≤ C := hWidth i

private theorem upper_cell_weight_interpolation (J : Op x.H) (q : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : ∀ n, Commute J (CellFrame.numberAt x n))
    (hWidth : ‖J‖ ≤ a)
    (hWeight : ∀ v, ‖J v‖ ≤ b * ‖x.F.number.bounded (closingInverseNumberSymbol (2*q)) v‖)
    (v : x.H.E) :
    ‖J v‖ ≤ Real.sqrt (a*b) * ‖x.F.number.bounded (closingInverseNumberSymbol q) v‖ := by
  refine upper_count_weight_of_sectors J q (Real.sqrt_nonneg _) hJ (fun n => ?_) v
  let N := CellFrame.numberAt x n
  let z := 1 + (n : ℝ)
  have hz : 0 < z := by dsimp [z]; positivity
  have hN : ‖N‖ ≤ 1 := numberAt_norm_le_one x n
  have h₁ : ‖J * N‖ ≤ a :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hN).trans hWidth)
  have h₂ : ‖J * N‖ ≤ b * (z^(2*q))⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    let W := x.F.number.bounded (closingInverseNumberSymbol (2*q))
    have hComm : Commute W N :=
      (bounded_commutes_of_events x.F.number N
        (fun _ hs => projectionsCommute x.F.number (measurableSet_singleton (n : ℝ)) hs)
        (closingInverseNumberSymbol_borel (2*q))).symm
    have hWN : ‖W (N w)‖ = (z^(2*q))⁻¹ * ‖N w‖ := by
      rw [show W (N w) = N (W w) from DFunLike.congr_fun hComm.eq w]
      exact inverseNumber_on_numberAt x (2*q) n w
    change ‖J (N w)‖ ≤ _
    have h := hWeight (N w)
    change ‖J (N w)‖ ≤ b * ‖W (N w)‖ at h
    rw [hWN, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((N.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hN (norm_nonneg _)).trans_eq
        (one_mul _))) (by positivity))
  change ‖J * N‖ ≤ Real.sqrt (a*b) * (z^q)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hz q)]
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hz.le _)) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg ha hb), mul_pow, ← pow_mul, Nat.mul_comm q 2]
  have h := mul_le_mul h₁ h₂ (norm_nonneg (J * N)) ha
  rw [← pow_two] at h
  calc
    _ ≤ (a * (b * (z^(2*q))⁻¹)) * z^(2*q) :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hz.le _)
    _ = a*b := by rw [mul_assoc a, mul_assoc b, inv_mul_cancel₀ (pow_ne_zero _ hz.ne'), mul_one]

/-- Both elementary upper-cell commutators retain a square root of
the actual cell width simultaneously with any inverse occupation power. -/
theorem rareReturn_outgoing_upper_weighted_cell_width (d : Design c M)
    (V : CellReserve.Data x M ϑ) {X : Op x.H} (F : CellFrame.Data x M X)
    (T : Carrier x ϑ (fun n => some (d.d n))) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (q : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i v,
      let E := rareReturnUpperCellEnergy x M i
      let D := compress d V F i
      let B := cellRadial (M := M) T i
      let w := M.edge (i+1) - M.edge i
      max ‖(E * D - D * E) v‖ ‖(E * B - B * E) v‖ ≤
        C * Real.sqrt w * ‖closingInverseNumber S c.hbar q v‖ := by
  obtain ⟨C, hC, hD⟩ := rareReturn_outgoing_upper_compression_width d V F 0 (2*q)
  obtain ⟨K, hK, hB⟩ := rareReturn_outgoing_upper_carrier_cell_defect d T S hF 0 (2*q)
  refine ⟨max (Real.sqrt (c.mass*C)) (Real.sqrt (c.mass*‖T.op‖*K)), by positivity, ?_⟩
  intro i v E D B w
  have hw : 0 ≤ w := sub_nonneg.mpr (M.ordered.monotone (Nat.le_succ i))
  have hMass : 0 ≤ c.mass := (planck_pos c).le
  have hT : 0 ≤ ‖T.op‖ := norm_nonneg _
  have hMassw := mul_nonneg hMass hw
  have hMassT := mul_nonneg hMass hT
  have hE (n : ℕ) : Commute E (CellFrame.numberAt x n) :=
    (bounded_commutes_of_events x.F.energy _ (fun _ h =>
      (energy_number_commute x h (measurableSet_singleton (n : ℝ))).symm)
      (upperEnergySymbol_borel c M i)).symm
  have hDn (n : ℕ) : Commute D (CellFrame.numberAt x n) :=
    upperCompression_number d V F i n
  have hBn (n : ℕ) : Commute B (CellFrame.numberAt x n) :=
    ((energy_number_commute x (cellEvent_measurable c M i)
      (measurableSet_singleton (n : ℝ))).mul_left
        (carrier_number_commute T (measurableSet_singleton (n : ℝ)))).mul_left
          (energy_number_commute x (cellEvent_measurable c M i) (measurableSet_singleton (n : ℝ)))
  have hDnorm : ‖E*D-D*E‖ ≤ c.mass*w :=
    (rareReturn_upperCellEnergy_commutator i D (compress_cell_commute F i)).trans
      (mul_le_of_le_one_right hMassw (upper_compress_norm_le_one d V F i))
  have hBnorm : ‖E*B-B*E‖ ≤ c.mass*‖T.op‖*w := by
    rw [mul_right_comm]
    exact (rareReturn_upperCellEnergy_commutator i B (cellRadial_commutes_with_cell T i)).trans
      (mul_le_mul_of_nonneg_left (upper_cellRadial_norm_le M T i) hMassw)
  have hD' (v : x.H.E) :
      ‖(E*D-D*E) v‖ ≤ C * ‖x.F.number.bounded (closingInverseNumberSymbol (2*q)) v‖ := by
    simpa only [pow_zero, inv_one, mul_one] using hD i v
  have hB' (v : x.H.E) :
      ‖(E*B-B*E) v‖ ≤ K * ‖x.F.number.bounded (closingInverseNumberSymbol (2*q)) v‖ := by
    simpa only [pow_zero, inv_one, mul_one, closingInverseNumber, ← hF] using hB i v
  have hD'' := upper_cell_weight_interpolation (E*D-D*E) q hMassw hC
    (fun n => ((hE n).mul_left (hDn n)).sub_left ((hDn n).mul_left (hE n))) hDnorm hD' v
  have hB'' := upper_cell_weight_interpolation (E*B-B*E) q (mul_nonneg hMassT hw) hK
    (fun n => ((hE n).mul_left (hBn n)).sub_left ((hBn n).mul_left (hE n))) hBnorm hB' v
  rw [closingInverseNumber, ← hF]
  apply max_le
  · rw [mul_right_comm c.mass w C, Real.sqrt_mul (mul_nonneg hMass hC)] at hD''
    exact hD''.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (norm_nonneg _))
  · rw [mul_right_comm (c.mass*‖T.op‖) w K, Real.sqrt_mul (mul_nonneg hMassT hK)] at hB''
    exact hB''.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (norm_nonneg _))

end QG.Scalar.Fields
