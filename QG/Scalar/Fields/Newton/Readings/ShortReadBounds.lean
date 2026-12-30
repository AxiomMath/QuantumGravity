import QG.Scalar.Fields.Newton.Readings.NewtonReadBounds
import QG.Scalar.Fields.Newton.Activation.ShortJet

/-! The reading jet on a spectral split of the common joint domain. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private read_centered_bound from QG.Scalar.Fields.Newton.Readings.NewtonReadBounds
open private movingCorePower_zero from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {H : Hilbert} {J : Spectrum H} {d : ℕ}

local notation "CoreEnd" => Module.End ℂ (movingEnergyCore J)

private theorem short_read_power_le (hJ : J.nonnegative) {p q : ℕ} (hpq : p ≤ q)
    (v : movingEnergyCore J) : ‖movingCorePower J p v‖ ≤ ‖movingCorePower J q v‖ := by
  obtain ⟨y, hy, hyN⟩ := powerMono hJ (Nat.cast_le.mpr hpq) (movingCorePower_graph J q v)
  rwa [← graphUnique (movingCorePower_graph J p v) hy] at hyN

/-- On the low part of the split, all nonconstant Taylor layers have one
joint weight of gain. The high part uses the operator and scalar bounds. -/
theorem short_read_bounds [Nonempty (Fin d)] (hJ : J.nonnegative) (m : ℕ)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {R B P : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hP : 1 ≤ P) :
    ∃ C ≥ (1 : ℝ), ∀ x, ‖x‖ ≤ R →
    ∀ {L : ℝ}, 1 ≤ L → ∀ (S : Sectors H) (V : Unitary H H) (Y : Op H)
      (p : ∀ n, Shell n → Fin d → ℝ) (A U : Fin d → CoreEnd),
      ‖Y‖ ≤ B → (∀ n k, |g (p n k)| ≤ B) →
      (∀ j q, q < shortOrder m - 1 →
        movingCoreBound (A j) q (q+4) P ∧ movingCoreBound (U j) q (q+4) P) →
      (∀ j (v : movingEnergyCore J) n, ∀ᵐ k ∂volume,
        S.wave n (V ((((L⁻¹ : ℝ) : ℂ) • U j + ((L⁻¹ : ℝ) : ℂ)^2 • A j) v).val) k =
          ((p n k j - x j : ℝ) : ℂ) • S.wave n (V v.val) k) →
      (∀ n (v : H.E), ∀ᵐ k ∂volume,
        S.wave n (Y v) k = (g (p n k) : ℂ) • S.wave n v k) →
      ShortJet J V Y L (g x) m C := by
  obtain ⟨M, hM, data⟩ := newton_read_remainder (E := J) hg m hR hB
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  let layerCost (i : ℕ) := (d : ℝ)^i * (M * (2*P)^i)
  let W := ∑ i ∈ Finset.range m, layerCost (i+1)
  let E := M * d * (2*P)^(m+1)
  have hE : 0 ≤ E := by unfold E; positivity
  let C := max (max 1 (B + M + E)) W
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hErrorC : B + M + E ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro x hx L hL S V Y p A U hY bounded prices centred wave
  obtain ⟨jet, remainder⟩ := data x hx
  have hScalar : |g x| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using jet 0 (Nat.zero_le m)
  refine ⟨hY.trans (by linarith only [hErrorC, hM₀, hE]),
    hScalar.trans (by linarith only [hErrorC, hB, hE]), ?_⟩
  have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  let T (j : Fin d) := ((L⁻¹ : ℝ) : ℂ) • U j + ((L⁻¹ : ℝ) : ℂ)^2 • A j
  have hT (j : Fin d) (q : ℕ) (hq : q < shortOrder m - 1) :
      movingCoreBound (T j) q (q+4) (2 * P * L⁻¹) :=
    read_centered_bound hL hP (prices j q hq).1 (prices j q hq).2
  intro v
  obtain ⟨l, h, hSplit, hLow, hHigh⟩ := newton_jet_split J hJ hL (m+1) v
  let w : movingEnergyCore J := ∑ i ∈ Finset.range m, newtonReadLayer g x T (i+1) l
  have hPolynomial : V (newtonReadPolynomial g x T m l).val = g x • V l.val + V w.val := by
    rw [newtonReadPolynomial, Finset.sum_range_succ', newton_read_layer_zero, add_comm]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply,
      Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, w]
    rw [Complex.coe_smul]
  have hReference : shortWeight J L (m+1) l ≤ shortWeight J L (m+1) v := hLow _ le_rfl
  have hRemainder :
      ‖Y (V l.val) - (g x • V l.val + V w.val)‖ ≤ E * shortWeight J L (m+1) v := by
    have hPrice (j : Fin d) (q : ℕ) (hq : q < (m+1)*4) :
        movingCoreBound (T j) q (q+4) (2*P*L⁻¹) :=
      hT j q (by dsimp [shortOrder]; omega)
    have hBound := remainder S V Y p T (by positivity : 0 ≤ 2*P*L⁻¹)
      (by decide : 0 < 4) hPrice centred bounded l fun n => wave n _
    rw [hPolynomial] at hBound
    have hOrder : (m+1)*4 ≤ 32*(m+1) := by omega
    calc
      _ ≤ M * d * ((2*P*L⁻¹)^(m+1) * ‖movingCorePower J ((m+1)*4) l‖) := hBound
      _ = E * (L⁻¹ ^ (m+1) * ‖movingCorePower J ((m+1)*4) l‖) := by
        rw [mul_pow]; dsimp only [E]; ring
      _ ≤ E * shortWeight J L (m+1) l :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (short_read_power_le hJ hOrder l) (pow_nonneg hInv _)) hE
      _ ≤ _ := mul_le_mul_of_nonneg_left hReference hE
  have hHighNorm : ‖h.val‖ ≤ shortWeight J L (m+1) v := by
    simpa only [shortWeight, pow_zero, one_mul, mul_zero, movingCorePower_zero]
      using hHigh 0 (Nat.zero_le _)
  have hHighError : ‖Y (V h.val) - g x • V h.val‖ ≤ (B + M) * shortWeight J L (m+1) v := calc
    _ ≤ ‖Y (V h.val)‖ + ‖g x • V h.val‖ := norm_sub_le _ _
    _ ≤ B * ‖h.val‖ + M * ‖h.val‖ := by
      rw [norm_smul, Real.norm_eq_abs, V.norm_map]
      exact add_le_add
        ((Y.le_opNorm _).trans (by rw [V.norm_map]; exact mul_le_mul_of_nonneg_right hY (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hScalar (norm_nonneg _))
    _ = (B + M) * ‖h.val‖ := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hHighNorm (add_nonneg hB hM₀)
  refine ⟨w, ?_, ?_⟩
  · have hApply : Y (V v.val) - (g x • V v.val + V w.val) =
        (Y (V l.val) - (g x • V l.val + V w.val)) +
          (Y (V h.val) - g x • V h.val) := by
      rw [hSplit]
      simp only [Submodule.coe_add, map_add, smul_add]
      abel
    rw [hApply]
    exact (norm_add_le _ _).trans ((add_le_add hRemainder hHighError).trans (by
      rw [← add_mul, add_comm E]
      exact mul_le_mul_of_nonneg_right hErrorC (by unfold shortWeight; positivity)))
  · have hLayer (i : ℕ) (hi : i ∈ Finset.range m) :
        shortWeight J L m (newtonReadLayer g x T (i+1) l) ≤
          layerCost (i+1) * shortWeight J L (m+1) v := by
      have hi' : i + 1 ≤ m := Finset.mem_range.mp hi
      have hLayerPrice := newton_read_layer_bound_step
        (T := T) (m := 32*m) (by positivity : 0 ≤ 2*P*L⁻¹) (by decide : 0 < 4)
        (fun j q _ hq => hT j q (by dsimp [shortOrder]; omega)) (jet (i+1) hi') l
      have hOrder : 32*m + (i+1)*4 ≤ 32*(m+(i+1)) := by omega
      calc
        _ ≤ L⁻¹ ^ m * ((d : ℝ)^(i+1) *
            (M * (2*P*L⁻¹)^(i+1)) * ‖movingCorePower J (32*m+(i+1)*4) l‖) :=
          mul_le_mul_of_nonneg_left hLayerPrice (pow_nonneg hInv _)
        _ ≤ L⁻¹ ^ m * ((d : ℝ)^(i+1) *
            (M * (2*P*L⁻¹)^(i+1)) * ‖movingCorePower J (32*(m+(i+1))) l‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (short_read_power_le hJ hOrder l) (by positivity))
            (pow_nonneg hInv _)
        _ = layerCost (i+1) * shortWeight J L (m+(i+1)) l := by
          unfold layerCost shortWeight
          rw [mul_pow, pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLow (m+(i+1)) (by omega)) (by unfold layerCost; positivity)
    calc
      _ ≤ ∑ i ∈ Finset.range m, shortWeight J L m (newtonReadLayer g x T (i+1) l) := by
        simp only [shortWeight, w, map_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hInv _)
      _ ≤ ∑ i ∈ Finset.range m, layerCost (i+1) * shortWeight J L (m+1) v :=
        Finset.sum_le_sum hLayer
      _ = W * shortWeight J L (m+1) v := by unfold W; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold shortWeight; positivity)

end QG.Scalar.Fields
