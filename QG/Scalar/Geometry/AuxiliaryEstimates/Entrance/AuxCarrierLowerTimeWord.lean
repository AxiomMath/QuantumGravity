import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCommutedTimeEstimate

/-! Padding derivative words compares even-order Sobolev prices with
the ninth-order time-rate maximum. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderEnvelopeDifferentiated_eq_selected from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz

theorem cylinderRescaledCutJet_eq_selected (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ) :
    let S := Finset.univ.filter (fun i => (I i).isSome)
    let K (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
    cylinderRescaledCutJet ε I n = cylinderRescaledCutJet ε (some ∘ K) n := by
  classical
  intro S K
  ext v
  filter_upwards [cylinderRescaledCutJet_ae ε I n v,cylinderRescaledCutJet_ae ε (some ∘ K) n v]
    with p hI hK
  rw [hI,hK]
  have hSel := cylinderEnvelopeDifferentiated_eq_selected ε I (fun l ξ => v (l,ξ))
  change cylinderEnvelopeDifferentiated ε I (fun l ξ => v (l,ξ)) =
    carrierRescaledEnvelopeJet ε K Finset.univ (fun l ξ => v (l,ξ)) at hSel
  have hJet : carrierRescaledEnvelopeJet ε K Finset.univ (fun l ξ => v (l,ξ)) =
      cylinderEnvelopeDifferentiated ε (some ∘ K) (fun l ξ => v (l,ξ)) := rfl
  have h := hSel.trans hJet
  exact congrArg (fun f : ModeDensity => (cylinderCutSet n).indicator (fun q : PhaseFrequency => f q.1 q.2) p) h

theorem cylinderRescaledCutJet_snoc_none (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ)
    (v : CylinderL2) :
    cylinderRescaledCutJet ε (Fin.snoc I none) n v = cylinderRescaledCutJet ε I n v := by
  apply Lp.ext
  filter_upwards [cylinderRescaledCutJet_ae ε (Fin.snoc I none) n v,cylinderRescaledCutJet_ae ε I n v]
    with p hI hJ
  rw [hI,hJ]
  congr 2
  funext q
  simp only [cylinderEnvelopeDifferentiated,Fin.prod_univ_castSucc,Fin.snoc_castSucc,
    Fin.snoc_last,cylinderEnvelopeEnergySymbol,Option.elim_none,mul_one]

theorem eLpNorm_cylinderRescaledMode_four_le_timeWordMax (ε : ℝ) (n : ℕ)
    (v : Index → CylinderL2) (a : Index) :
    eLpNorm (cylinderRescaledMode ε 4 (fun l ξ => cylinderCut n (v a) (l,ξ))) 2 phaseFrequencyMeasure ≤
      (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞) *
        ENNReal.ofReal (cylinderRescaledCutJetMax ε n 9 v) := by
  let C : ℝ≥0∞ := Fintype.card (Fin 8 → Option Index)
  let M := ENNReal.ofReal (cylinderRescaledCutJetMax ε n 9 v)
  let W := eLpNorm (cylinderRescaledMode ε 4 (fun l ξ => cylinderCut n (v a) (l,ξ))) 2 phaseFrequencyMeasure
  change W ≤ C * M
  have hC : 1 ≤ C := by
    change (1 : ℝ≥0∞) ≤ (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := Fin 8 → Option Index)))
  have hWord (I : Fin 8 → Option Index) : ‖cylinderRescaledCutJet ε I n (v a)‖ₑ ≤ M := by
    rw [← cylinderRescaledCutJet_snoc_none ε I n (v a), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_cylinderRescaledCutJet_le_max ε n 9 v _ a)
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow]
  dsimp only [W]
  rw [← sum_enorm_sq_cylinderRescaledCutJet]
  calc
    _ ≤ ∑ _ : Fin 8 → Option Index, M^2 := Finset.sum_le_sum (fun I _ => pow_le_pow_left' (hWord I) 2)
    _ = C * M^2 := by simp [C,nsmul_eq_mul]
    _ ≤ C^2 * M^2 := mul_le_mul' (show C ≤ C^2 by
      simpa only [pow_two,mul_one] using (mul_le_mul_right hC C)) le_rfl

end QG.Scalar.Geometry.AuxiliaryPrice
