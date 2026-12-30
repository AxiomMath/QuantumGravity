import QG.Scalar.Measurements.Stations.Variation.StationVarySplit
import QG.Scalar.Measurements.Stations.Variation.StationVaryDated

/-! Join the equatorial synthesis estimate and the displacement at the actual dates. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private ampLp_finite_sum real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane

theorem StationVarySynthesis.joined {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {b L G R M₁ M₂ : ℝ}
    {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
    {W : P.box → Label → ModeIndex → ℝ × ℝ → ℝ}
    {N : ℕ} {ι : Type} [Fintype ι] {f : P.box → ι → Bool → Amp}
    {J : P.box → ModeIndex → ℝ × ℝ → ℝ} {z : ι → Bool → ℝ}
    (h : StationVarySynthesis c b W N L (∑ i, ∑ j, (z i j)^2)
      (fun θ => ∑ i, ∑ j, z i j • f θ i j) J)
    (hb : 0 < b) (hN : 0 < N) (θ φ : P.box)
    (hDate : StationVaryDated S P R) (hG : 0 ≤ G)
    (hf : stationBoundedAxesOn N b G (f θ))
    {u v u' v' : ℝ × ℝ → ℝ}
    (hW : StationWaveWard b 0 u v (W θ)) (hV : StationWaveWard b 0 u' v' (W φ))
    (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂)
    (hFixed : ∀ w, ∀ T : Finset ModeIndex,
      |∑ m ∈ T, stationVaryPair b (W θ) (J θ-J φ) w m| ≤
        M₁ * N * ‖θ.val-φ.val‖ * Real.sqrt (∑ i, ∑ j, (z i j)^2) * normAmp (amplitude c.hbar w))
    (hChange : ∀ w, ∀ T : Finset ModeIndex,
      |∑ m ∈ T, stationVaryPair b (W θ-W φ) (J φ) w m| ≤
        M₂ * Real.sqrt N * ‖θ.val-φ.val‖ * Real.sqrt (∑ i, ∑ j, (z i j)^2) *
          normAmp (amplitude c.hbar w))
    (t : ι → Bool → ℝ) (ht : ∀ i j, t i j ∈ Icc 0 P.time) :
    let U := stationVaryReturn S (P.z θ.val) (P.z φ.val)
    normAmp ((∑ i, ∑ j, z i j • U (t i j) (f θ i j)) - ∑ i, ∑ j, z i j • f φ i j) ≤
      (R*G + M₁ + M₂) * N * ‖θ.val-φ.val‖ * Real.sqrt (∑ i, ∑ j, (z i j)^2) := by
  intro U
  let initial (η : P.box) : Amp := ∑ i, ∑ j, z i j • f η i j
  let transported : Amp := ∑ i, ∑ j, z i j • U (t i j) (f θ i j)
  let scale := (N:ℝ) * ‖θ.val-φ.val‖ * Real.sqrt (∑ i, ∑ j, (z i j)^2)
  have hScale : 0 ≤ scale := by dsimp only [scale]; positivity
  have hNOne : (1:ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hN)
  have hSqrtScale :
      Real.sqrt N * ‖θ.val-φ.val‖ * Real.sqrt (∑ i, ∑ j, (z i j)^2) ≤ scale :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_self_iff.mpr (Or.inr hNOne)) (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hPair (w : Label) (T : Finset ModeIndex) :
      |∑ m ∈ T, (stationVaryPair b (W θ) (J θ) w m - stationVaryPair b (W φ) (J φ) w m)| ≤
        (M₁+M₂) * scale * normAmp (amplitude c.hbar w) := by
    rw [stationVary_split hb le_rfl hW hV (h.slice θ) (h.slice φ) w T]
    have hFirst : |∑ m ∈ T, stationVaryPair b (W θ) (J θ-J φ) w m| ≤
        M₁ * scale * normAmp (amplitude c.hbar w) :=
      (hFixed w T).trans_eq (by dsimp only [scale]; ring)
    have hSecond : |∑ m ∈ T, stationVaryPair b (W θ-W φ) (J φ) w m| ≤
        M₂ * scale * normAmp (amplitude c.hbar w) := by
      calc
        _ ≤ M₂ * (Real.sqrt N * ‖θ.val-φ.val‖ * Real.sqrt (∑ i, ∑ j, (z i j)^2)) *
            normAmp (amplitude c.hbar w) := (hChange w T).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtScale h₂)
          (Real.sqrt_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by ring))
  have hInitial : normAmp (initial θ - initial φ) ≤ (M₁+M₂) * scale :=
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two).trans
      (h.dual θ φ (mul_nonneg (add_nonneg h₁ h₂) hScale) hPair)
  have hMotion : normAmp (transported - initial θ) ≤ (R*G) * scale :=
    (hDate θ φ hf hG t ht z).trans_eq (by dsimp only [scale]; ring)
  have hInput (i : ι) (j : Bool) : Amplitude (f θ i j) := by
    cases j
    · exact (hf.1.1 i).1
    · exact (hf.1.1 i).2
  have hMovedTerm (i : ι) (j : Bool) : Amplitude (z i j • U (t i j) (f θ i j)) := by
    rw [real_smul_amp]
    exact amplitude_smul _ (mapValid (stationVaryReturn.bounded S _ _ _) (hInput i j))
  have hMoved : Amplitude transported :=
    (ampLp_finite_sum Finset.univ _ (fun i => (ampLp_finite_sum Finset.univ _ (hMovedTerm i)).1)).1
  have hDisplacement := amplitude_sub hMoved (h.valid θ)
  have hDifference := amplitude_sub (h.valid θ) (h.valid φ)
  have hTriangle : normAmp (transported - initial φ) ≤
      normAmp (transported - initial θ) + normAmp (initial θ - initial φ) := by
    rw [show transported - initial φ =
      (transported - initial θ) + (initial θ - initial φ) by abel]
    rw [← ampLp_norm (amplitude_add hDisplacement hDifference),
      ampLp_add hDisplacement hDifference, ← ampLp_norm hDisplacement, ← ampLp_norm hDifference]
    exact norm_add_le _ _
  exact hTriangle.trans ((add_le_add hMotion hInitial).trans_eq (by dsimp only [scale]; ring))

end QG.Scalar.Measurements.Stations
