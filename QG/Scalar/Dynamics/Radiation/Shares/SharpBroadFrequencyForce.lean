import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadFrequencyVelocity
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedPrice

/-! A momentum-weighted norm bound on the retained opening force. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private opening_active_near from QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedPrice
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The active near and far sums each spend half of the prescribed
momentum-weighted coefficient. -/
theorem broad_physical_force {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} {δ a A ε : ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    {ω : Space3 → ℝ} (hω : Measurable ω)
    (hKind : ω = (fun k => ‖k‖) ∨ ω = (fun k => Real.sqrt (c.hbar * ‖k‖)))
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        Amplitude (weightAmp ω f) → normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
        let u := openingForce C w δ a j M T hL hf
        Amplitude (weightAmp ω u) ∧
          normAmp (weightAmp ω u) ≤ L*ε*normAmp (weightAmp ω f) := by
  obtain ⟨K, hK, hPrice⟩ := broad_physical_velocity C w hω hKind
  let η := (ε/2)/(1+K)
  have hη : 0 < η := by unfold η; positivity
  have hSize : K*η ≤ ε/2 := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hη.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  filter_upwards [opening_gain hw 123 hδ ha hA hη]
    with L hGain hL j z M T hI hTop f hf hwf hw₂ h₂ u
  let F := normAmp (weightAmp ω f)
  let V (i : ℕ) := newtonCubicVelocity C w i hL hf
  let U := openingNearForce C w δ a j hL hf
  let P (i : ℕ) := L*(K*openingGain w 123 L f i)*F
  have hL₀ := zero_le_one.trans hL
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hVel (i : ℕ) : Amplitude (weightAmp ω (V i)) ∧ normAmp (weightAmp ω (V i)) ≤ P i := by
    obtain ⟨hAmp, hNorm⟩ := hPrice hL i hf hw₂
    refine ⟨hAmp, hNorm.trans ?_⟩
    let b := wickVertexDyadicStageLength (w.J i)
    have hb : 0 ≤ b := zero_le_one.trans (idealColourCut_stage w i).1
    have hJ : 1 ≤ (w.J i)^(1/64:ℝ) := Real.one_le_rpow
      ((by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1) (by norm_num)
    change L*(K*b^123*openingLoad w i L f)*F ≤ L*(K*openingGain w 123 L f i)*F
    apply mul_le_mul_of_nonneg_right _ hF
    apply mul_le_mul_of_nonneg_left _ hL₀
    rw [openingGain, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg hK (pow_nonneg hb _)) hJ) (openingLoad_nonneg ..)
  have hSum (I : Finset ℕ) (g : ℕ → Amp) (hActive : ∀ i ∈ I, OpeningActive w δ a L (r j) f i)
      (hTerm : ∀ i ∈ I, Amplitude (weightAmp ω (g i)) ∧ normAmp (weightAmp ω (g i)) ≤ P i) :
      Amplitude (weightAmp ω (∑ i ∈ I, g i)) ∧
        normAmp (weightAmp ω (∑ i ∈ I, g i)) ≤ L*(ε/2)*F := by
    let G (i : ℕ) := weightAmp ω (g i)
    have hEq : weightAmp ω (∑ i ∈ I, g i) = ∑ i ∈ I, G i := by
      funext k
      simp only [G, weightAmp, Finset.sum_apply, Finset.smul_sum]
    rw [hEq]
    have hAmp (i : ℕ) (hi : i ∈ I) : Amplitude (G i) := (hTerm i hi).1
    refine ⟨amplitude_sum G I hAmp, ?_⟩
    have hR : 0 < r j := pow_pos (by norm_num) _
    have hGainSum := hGain hR hTop hf (hwf 2) h₂ I hActive
    calc
      _ ≤ ∑ i ∈ I, normAmp (G i) := normAmp_finset_le I G hAmp
      _ ≤ ∑ i ∈ I, P i := Finset.sum_le_sum fun i hi => (hTerm i hi).2
      _ = L*(K*∑ i ∈ I, openingGain w 123 L f i)*F := by
        simp only [P, Finset.mul_sum, Finset.sum_mul]
      _ ≤ L*(ε/2)*F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hGainSum hK).trans hSize) hL₀) hF
  let M' := M.filter fun i => openingProfile w δ a j L f i ≠ 0
  have hNearActive (i : ℕ) (hi : i ∈ M') : OpeningActive w δ a L (r j) f i := by
    obtain ⟨hiM, hiProfile⟩ := Finset.mem_filter.mp hi
    exact opening_active_near hI hiM hiProfile
  have hNearTerm (i : ℕ) : Amplitude (weightAmp ω (U i)) ∧ normAmp (weightAmp ω (U i)) ≤ P i := by
    dsimp only [U, openingNearForce]
    rw [weightAmp_real_smul]
    refine ⟨line_valid (hVel i).1 _, ?_⟩
    rw [normAmp_real_smul _ (hVel i).1, abs_pow]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (opening_profile_bound w δ a j L f i))).trans (hVel i).2
  have hNearSum : (∑ i ∈ M', U i) = ∑ i ∈ M, U i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i hi hn
    have hp : openingProfile w δ a j L f i = 0 := by
      by_contra hp
      exact hn (Finset.mem_filter.mpr ⟨hi, hp⟩)
    exact (opening_near_zero C w δ a j hL hf i hp).1
  have hNear := hSum M' U hNearActive (fun i _ => hNearTerm i)
  rw [hNearSum] at hNear
  have hFar := hSum T V (fun i hi => by
    have hR := (hI.far hi).1
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hL (by norm_num :
      (98/100:ℝ) ≤ 102/100)).trans hR, Or.inl hR⟩) (fun i _ => hVel i)
  change Amplitude (weightAmp ω ((∑ i ∈ M, U i) + ∑ i ∈ T, V i)) ∧
    normAmp (weightAmp ω ((∑ i ∈ M, U i) + ∑ i ∈ T, V i)) ≤ L*ε*F
  rw [weighted_amp_add]
  exact ⟨amplitude_add hNear.1 hFar.1, (normAmp_add_bound hNear.1 hFar.1).trans
    ((add_le_add hNear.2 hFar.2).trans_eq (by ring))⟩
theorem broad_frequency_force {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} {δ a A ε : ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        Amplitude (weightAmp (fun k => ‖k‖) f) → normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
        let u := openingForce C w δ a j M T hL hf
        Amplitude (weightAmp (fun k => ‖k‖) u) ∧
          normAmp (weightAmp (fun k => ‖k‖) u) ≤ L*ε*normAmp (weightAmp (fun k => ‖k‖) f) :=
  broad_physical_force C hw measurable_norm (.inl rfl) hδ ha hA hε

theorem broad_energy_force {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} {δ a A ε : ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
        let u := openingForce C w δ a j M T hL hf
        Amplitude (toEnergy c u) ∧
          normAmp (toEnergy c u) ≤ L*ε*normAmp (toEnergy c f) :=
  broad_physical_force C hw (ω := fun k => Real.sqrt (c.hbar * ‖k‖))
    (by fun_prop) (.inr rfl) hδ ha hA hε

end QG.Scalar.Dynamics.Radiation
