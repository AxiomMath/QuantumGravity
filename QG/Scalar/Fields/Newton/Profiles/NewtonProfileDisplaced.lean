import QG.Scalar.Fields.Newton.Profiles.NewtonProfileHomogeneous
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSpectral
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileStage

/-! Restore the actual carrier projection and cap on each meeting shell. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition Canonical.RadialDelay QG.Spectral
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- At every retained shell through the upper cutoff, the exact mask
on the displaced vector has error at most five inverse eighth powers.
The polynomial is independent of the incident vector and of the energy
ceiling. Its three leading coefficients use the actual two charges. -/
theorem newton_profile_displaced {N : ℕ} {c : Constants}
    (w : SplittingWindows N c) (W : Windows) {Ec δ a : ℝ}
    {B : ℕ → ℕ → Op completedHilbert} (hB : NewtonColourProfiles w W Ec δ a B)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P))
    {b A η : ℝ} (hb : 0 < b) (hA : 0 < A) (hδ : 0 < δ) (ha : 0 < a)
    (hη : 0 < η) (m : ℕ) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
      Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      normAmp (weightAmp (labelWeight (m+49)) f) ≤ L^(1/4:ℝ) →
      ∀ {d : ℝ}, b*L ≤ d → ∀ (z : Bool) (j : ℕ), d/8 ≤ c.mass * r j →
        ∀ i, newtonRawKeep w.d z j i → r (w.d+i) ≤ L^32 →
        let E := (completedSectors.fock c.hbar).energy
        let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
        let l := (w.J i : ℝ)
        let t := 1 / r (w.d+i)
        let u := l^32 / r (w.d+i)
        let χ := newtonColourLogFactor δ a l
        let ψ := newtonColourAffineFactor δ l
        let x := newtonProfileCentre c L (r j) t f
        let y := newtonProfileCentre c L (r j) u f
        ∃ F G : Module.End ℂ (movingEnergyCore E),
          (∀ v : movingEnergyCore E,
            ‖B j i (U v.1) - U (F v).1‖ ≤ 5*(L^8)⁻¹ * ‖movingCorePower E 46 v‖) ∧
          (∀ k ≤ m, movingCoreBound F k (k+44) (L^η)) ∧
          (normAmp (weightAmp (labelWeight (m+49)) f) ≤ L^(1/1024:ℝ) →
            ∀ k ≤ m, movingCoreBound (F-G) k (k+44) (L^(-3+1/64:ℝ))) ∧
          ∃ (T : NewtonProfileInsertion completedSectors c L (r j) t f)
            (V : NewtonProfileInsertion completedSectors c L (r j) u f),
            F = newtonProfilePair χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear ∧
            G = newtonProfilePairJet χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear := by
  obtain ⟨ρ, hρ, hCap⟩ := newton_profile_homogeneous w W Ec δ a hB masks hP hCompact hb hA
  have hη' : 0 < min (1/4096) (η/48) := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hCap, newton_profile_spectral completedSectors c hδ ha hη m,
    newton_profile_stage (c := c) hb hη', eventually_ge_atTop (1:ℝ)]
    with L cap spectral stage hL
  intro p hp f hfE hClose hEnergy hf hfW hWeight d hd z j hj i hi hs E U l t u χ ψ x y
  obtain ⟨hRadius,hStage,hSmall⟩ := stage w z hd hj hi hs
  obtain ⟨T,V,hApprox,hPrice,hJet⟩ := spectral l hStage hSmall (r j) (r (w.d+i)) hf hfW hWeight
  let F := newtonProfilePair χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear
  let G := newtonProfilePairJet χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear
  refine ⟨F, G, ?_, hPrice, hJet, T, V, rfl, rfl⟩
  have h17 : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) := by
    have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 17) (hfW (m+49))
      zero_le_one fun k => by
        rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _),
          one_mul]
        exact labelWeight_mono (by omega : 17 ≤ m+49) k).2
    exact h.trans ((one_mul _).trans_le hWeight)
  intro v
  let X := ((newtonColourCharge c (r j) t).spectral completedSectors).bounded (fun q => (χ q : ℂ))
  let Y := ((newtonColourCharge c (r j) u).spectral completedSectors).bounded (fun q => (ψ q : ℂ))
  have h16 : Graph (E.power 16) v.1 (movingCorePower E 16 v) := by
    simpa only [Nat.cast_ofNat] using movingCorePower_graph E 16 v
  have h₁ := cap p hp hfE hClose hEnergy hf hfW h17 h16 j i hRadius
  have hE := (completedSectors.energyScale c.quantum).nonnegative
  obtain ⟨w', hw', hwN⟩ := powerMono hE (by norm_num : (16:ℝ) ≤ ↑(46:ℕ))
    (movingCorePower_graph E 46 v)
  rw [← graphUnique h16 hw'] at hwN
  have hL₀ := zero_lt_one.trans_le hL
  calc
    _ ≤ ‖B j i (U v.1) - X (Y (U v.1))‖ + ‖X (Y (U v.1)) - U (F v).1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4*(L^8)⁻¹ * ‖movingCorePower E 46 v‖ + (L^8)⁻¹ * ‖movingCorePower E 46 v‖ :=
      add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hwN (by positivity))) (hApprox v)
    _ = _ := by ring

end QG.Scalar.Fields
