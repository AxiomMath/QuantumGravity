import QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis
import QG.Scalar.Fields.Probes.Moments.ResponseSignedPlacement

/-! The half-energy and clipped-moment price of one reached raised column. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral
open private response_momentGraph_add from QG.Scalar.Fields.Probes.Moments.ResponseMomentError

variable {H : Hilbert}

/-- A column on a raised ordinary-energy cap and the selected first and
    second moment enclosure costs its original incident order. The price
    inequality is valid at the first two increases and with A equal to r
    wherever the corresponding third-row enclosure is supplied. -/
theorem response_raised_moment_row (S : Sectors H) {hbar scale A K B₁ B₂ B₃ B₄ : ℝ}
    (hh : 0 < hbar) (hd : 1 ≤ scale) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) (h₄ : 0 ≤ B₄)
    (hPrice : scale ^ (3 / 5 : ℝ) ≤ K * A) {v : H.E}
    (hv : ResponsePlacementSupport S scale B₁ B₂ B₃ v)
    (hCap : ∀ᵐ e ∂(S.fock hbar).energy.law v, e ≤ B₄ * scale) :
    let C := 1 + ((1 + B₄) ^ (1 / 2 : ℝ) +
        (B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) + (2 : ℝ) ^ (8 / 15 : ℝ) * B₃)) *
          K ^ (23 / 15 : ℝ)
    ∃ z y, Graph ((S.fock hbar).energy.power (1 / 2)) v z ∧ ResponseMomentGraph S 2 v y ∧
      ‖z‖ ≤ (C * A ^ (23 / 15 : ℝ)) * ‖v‖ ∧ ‖y‖ ≤ (C * A ^ (23 / 15 : ℝ)) * ‖v‖ := by
  let E := (S.fock hbar).energy
  let α : ℝ := 23 / 15
  let C₁ := (1 + B₄) ^ (1 / 2 : ℝ)
  let C₂ := B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) + (2 : ℝ) ^ (8 / 15 : ℝ) * B₃
  let C := 1 + (C₁ + C₂) * K ^ α
  let R := C₂ * K ^ α * A ^ α
  have hd₀ := zero_le_one.trans hd
  have hA₀ := zero_le_one.trans hA
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hPow : scale ^ (1 / 2 : ℝ) ≤ K ^ α * A ^ α := by
    calc
      _ ≤ scale ^ ((3 / 5 : ℝ) * α) :=
        Real.rpow_le_rpow_of_exponent_le hd (by norm_num [α])
      _ = (scale ^ (3 / 5 : ℝ)) ^ α := Real.rpow_mul hd₀ _ _
      _ ≤ (K * A) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hd₀ _) hPrice (by norm_num [α])
      _ = _ := Real.mul_rpow hK hA₀
  have hLimit : ∀ᵐ e ∂E.law v, ‖powerSymbol (1 / 2) e‖ ≤ (C * A ^ α) * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [hCap, positiveAE (S.energyScale hh).nonnegative v] with e he he₀
    have hBase : 1 + e ≤ (1 + B₄) * scale := by rw [add_mul, one_mul]; linarith only [he, hd]
    simp only [Pi.one_apply, norm_one, mul_one, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
    calc
      _ ≤ ((1 + B₄) * scale) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hBase (by norm_num)
      _ = C₁ * scale ^ (1 / 2 : ℝ) := Real.mul_rpow (by positivity) hd₀
      _ ≤ C₁ * (K ^ α * A ^ α) := mul_le_mul_of_nonneg_left hPow hC₁
      _ ≤ C * A ^ α := by
        have hLe : C₁ * K ^ α ≤ C := by
          dsimp [C]
          rw [add_mul]
          linarith only [mul_nonneg hC₂ (Real.rpow_nonneg hK α)]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hLe (Real.rpow_nonneg hA₀ α)
  obtain ⟨z, hz, hzn⟩ := graphOfDomination (powerMeas (1 / 2)) bbOne.1 (graphOne E v)
    (show 0 ≤ C * A ^ α by dsimp [C]; positivity) hLimit
  obtain ⟨y, hy, hyn⟩ := response_momentGraph_of_placement S 2 hd hA₀ hK h₁ h₂ h₃ hPrice v hv
  refine ⟨z, y, hz, hy, hzn, hyn.trans ?_⟩
  change Real.sqrt ((1 + R)^2) * ‖v‖ ≤ (C * A ^ α) * ‖v‖
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1 + R)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hOne : 1 ≤ A ^ α := Real.one_le_rpow hA (by norm_num [α])
  change 1 + (C₂ * K ^ α * A ^ α) ≤ (1 + (C₁ + C₂) * K ^ α) * A ^ α
  have hNonneg := mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg hK α)) (Real.rpow_nonneg hA₀ α)
  calc
    _ ≤ A ^ α + (C₂ * K ^ α * A ^ α) := add_le_add hOne le_rfl
    _ ≤ A ^ α + (C₁ * K ^ α * A ^ α) + (C₂ * K ^ α * A ^ α) := by
      exact add_le_add (le_add_of_nonneg_right hNonneg) le_rfl
    _ = _ := by ring

/-- The two graph values on the exact column cost the retained price plus
    its discarded error measured in the ordinary first cut-energy graph. -/
theorem response_raised_moment_add_error (S : Sectors H) {hbar : ℝ}
    (hh : 0 < hbar) {u v z y e : H.E}
    (hz : Graph ((S.fock hbar).energy.power (1 / 2)) u z) (hy : ResponseMomentGraph S 2 u y)
    (he : Graph ((S.fock hbar).energy.power 1) (v - u) e) :
    let B := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / hbar)) ^ (2 : ℕ))
    ∃ z' y', Graph ((S.fock hbar).energy.power (1 / 2)) v z' ∧ ResponseMomentGraph S 2 v y' ∧
      ‖z'‖ + ‖y'‖ ≤ ‖z‖ + ‖y‖ + B * ‖e‖ := by
  let E := (S.fock hbar).energy
  obtain ⟨p, hp, hpn⟩ := powerMono (S.energyScale hh).nonnegative (by norm_num : (1 / 2 : ℝ) ≤ 1) he
  obtain ⟨q, hq, hqn⟩ := response_momentGraph_of_energy S hh 2
    (by simpa only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0)] using he)
  have hSum : u + (v - u) = v := by abel
  have hp' : Graph (E.power (1 / 2)) v (z + p) := by
    rw [← hSum]
    exact graphMem.mpr ((E.power (1 / 2)).graph.add_mem (graphMem.mp hz) (graphMem.mp hp))
  have hq' := response_momentGraph_add hy hq
  rw [hSum] at hq'
  refine ⟨z + p, y + q, hp', hq', ?_⟩
  exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    ((add_le_add (add_le_add le_rfl hpn) (add_le_add le_rfl hqn)).trans_eq (by ring))

/-- A rapid Hilbert error with a controlled second energy graph pays
    the geometric mean of those bounds in the first energy graph. -/
theorem response_raised_moment_add_high_error (S : Sectors H) {hbar : ℝ}
    (hh : 0 < hbar) {u v z y e : H.E}
    (hz : Graph ((S.fock hbar).energy.power (1 / 2)) u z) (hy : ResponseMomentGraph S 2 u y)
    (he : Graph ((S.fock hbar).energy.power 2) (v - u) e) :
    let B := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / hbar)) ^ (2 : ℕ))
    ∃ z' y', Graph ((S.fock hbar).energy.power (1 / 2)) v z' ∧ ResponseMomentGraph S 2 v y' ∧
      ‖z'‖ + ‖y'‖ ≤ ‖z‖ + ‖y‖ + B * Real.sqrt (‖v - u‖ * ‖e‖) := by
  let E := (S.fock hbar).energy
  have h0 : Graph (E.power 0) (v - u) (v - u) := by rw [powerZero]
  obtain ⟨d, hd, hdn⟩ := powerMidpoint (S.energyScale hh).nonnegative (by norm_num : (0 : ℝ) ≤ 2) h0 he
  have hd' : Graph (E.power 1) (v - u) d := by norm_num at hd ⊢; exact hd
  obtain ⟨z', y', hz', hy', hn⟩ := response_raised_moment_add_error S hh hz hy hd'
  refine ⟨z', y', hz', hy', hn.trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hdn).trans' (by rw [Real.sqrt_sq (norm_nonneg _)])) (by positivity))

end QG.Scalar.Fields
