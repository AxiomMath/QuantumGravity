import QG.Scalar.Fields.Newton.Profiles.NewtonChargePowers
import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePair
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRate

/-! Both physical Newton charges after scaling and displacement. The common polynomial may
be inserted before or after the cubic. `sp:II:dy:pure-cost`. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {H : Hilbert}

/-- Coefficients of a displaced charge, with their original maximal graphs. -/
structure NewtonProfileInsertion (S : Sectors H) (c : Constants) (L B t : ℝ) (f : Amp) where
  additive : Module.End ℂ (movingEnergyCore (S.fock c.hbar).energy)
  linear : Module.End ℂ (movingEnergyCore (S.fock c.hbar).energy)
  X : Spectrum H
  stone : Stone X (fun s => S.displacement
    (s • (Complex.I • weightAmp (newtonChargeWeight c L B t) f)))
  additive_graph : ∀ v, Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S))
    v.1 (additive v).1
  linear_graph : ∀ v, Graph X.operator v.1 (linear v).1

/-- The scalar term of the rescaled occupation. -/
def newtonProfileCentre (c : Constants) (L B t : ℝ) (f : Amp) : ℝ :=
  (pairAmp f (weightAmp (newtonChargeWeight c L B t) f)).re

/-- At the two physical radii the *same* ordered expansion gives a
norm error across the whole displaced graph ball, a subpower price for
the output graph, and the quadratic jet on small weighted centres. -/
theorem newton_profile_spectral (S : Sectors H) (c : Constants)
    {δ a η : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hη : 0 < η) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ j ≥ (2 : ℝ), j ≤ L^(min (1/4096) (η/48) : ℝ) →
      ∀ (B s : ℝ) {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight (N+49)) f) ≤ L^(1/4:ℝ) →
        let E := (S.fock c.hbar).energy
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let t := 1/s
        let u := j^32/s
        let χ := newtonColourLogFactor δ a j
        let ψ := newtonColourAffineFactor δ j
        let x := newtonProfileCentre c L B t f
        let y := newtonProfileCentre c L B u f
        let X := ((newtonColourCharge c B t).spectral S).bounded (fun q => (χ q : ℂ))
        let Y := ((newtonColourCharge c B u).spectral S).bounded (fun q => (ψ q : ℂ))
        ∃ (T : NewtonProfileInsertion S c L B t f) (V : NewtonProfileInsertion S c L B u f),
          let P := newtonProfilePair χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear
          let Q := newtonProfilePairJet χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear
          (∀ v : movingEnergyCore E,
            ‖X (Y (U v.1)) - U (P v).1‖ ≤ (L^8)⁻¹ * ‖movingCorePower E 46 v‖) ∧
          (∀ m ≤ N, movingCoreBound P m (m+44) (L^η)) ∧
          (normAmp (weightAmp (labelWeight (N+49)) f) ≤ L^(1/1024:ℝ) →
            ∀ m ≤ N, movingCoreBound (P-Q) m (m+44) (L^(-3+1/64:ℝ))) := by
  obtain ⟨C, hC, hPowers⟩ := newton_charge_powers S c (N+46)
  obtain ⟨D, hD, hDer⟩ := newtonColourFactor_jet_bound hδ ha 12
  filter_upwards [eventually_ge_atTop (1:ℝ), newton_profile_rate hC hD hη,
    newton_profile_small_jet_rate hC hD] with L hL hRate hJet
  intro j hj hStage B s f hf hfW hWeight E U t u χ ψ x y X Y
  let w := normAmp (weightAmp (labelWeight (N+49)) f)
  let M := D * j^12
  let price := L⁻¹ * (C * (1+w))
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hj₀ : 0 ≤ j := by linarith
  have hM : 0 ≤ M := mul_nonneg hD (pow_nonneg hj₀ _)
  have hL₀ := zero_lt_one.trans_le hL
  have hStage' : j ≤ L^(min (1/128) (η/48) : ℝ) :=
    hStage.trans (Real.rpow_le_rpow_of_exponent_le hL (min_le_min (by norm_num) le_rfl))
  obtain ⟨hp, hError, hBound⟩ := hRate j hj₀ hStage' w hw hWeight
  have hPrice : price ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by dsimp only [price]; positivity, hp⟩
  have hEq : C * (1+w) / L = price := div_eq_inv_mul _ _
  obtain ⟨A, Z, R, hZ, hA, hR, hT, hK, hKp⟩ := hPowers hL B t hf hfW
  obtain ⟨A', Z', R', hZ', hA', hR', hV, hJ, hJp⟩ := hPowers hL B u hf hfW
  let T : NewtonProfileInsertion S c L B t f := ⟨A, R, Z, hZ, hA, hR⟩
  let V : NewtonProfileInsertion S c L B u f := ⟨A', R', Z', hZ', hA', hR'⟩
  let K := ((L⁻¹:ℝ) : ℂ) • R + ((L⁻¹:ℝ) : ℂ)^2 • A
  let J := ((L⁻¹:ℝ) : ℂ) • R' + ((L⁻¹:ℝ) : ℂ)^2 • A'
  have hLeft (m i : ℕ) (h : m+2*i ≤ N+46) : movingCoreBound (K^i) m (m+2*i) (price^i) := by
    rw [← hEq]
    exact hKp m i h
  have hRight (m i : ℕ) (h : m+2*i ≤ N+46) : movingCoreBound (J^i) m (m+2*i) (price^i) := by
    rw [← hEq]
    exact hJp m i h
  have hE := (S.energyScale c.quantum).nonnegative
  have hBoth := newton_profile_pair_bounds (N := N) hE hM hC hw
    ⟨inv_nonneg.mpr hL₀.le, inv_le_one_of_one_le₀ hL⟩ hp χ ψ x y (hDer j hj)
    A R A' R' (fun m hm => hT m (by omega)) (fun m hm => hV m (by omega))
    (fun m i hi => hLeft m i (by omega)) (fun m i hi => hRight m i (by omega))
  refine ⟨T, V, ?_⟩
  intro P Q
  refine ⟨?_, fun m hm => movingCoreBound_mono hBound (hBoth m hm).1, ?_⟩
  · intro v
    obtain ⟨hχ, hψ⟩ := newtonColourFactor_smooth hδ ha hj
    have h := newton_profile_product_error hE ((newtonColourCharge c B t).spectral S)
      ((newtonColourCharge c B u).spectral S) U χ ψ hχ hψ
      (newtonColourLogFactor_abs_le_one δ a j) (newtonColourAffineFactor_abs_le_one δ j)
      x y 11 hM hPrice (hDer j hj) K J hK hJ
      (hLeft 0 12 (by omega)) (hRight 0 12 (by omega))
      (fun i hi => hRight 24 i (by omega)) v
    have hScalar : M * (1 + ((↑(11:ℕ):ℝ)+1)*M) * price^(11+1) ≤ (L^8)⁻¹ := by
      rw [Nat.cast_ofNat, show (11:ℝ)+1 = 12 by norm_num]
      exact hError
    exact h.trans (mul_le_mul_of_nonneg_right hScalar (norm_nonneg _))
  · intro hw' m hm
    have hj' := hStage.trans (Real.rpow_le_rpow_of_exponent_le hL (min_le_left _ _))
    exact movingCoreBound_mono (hJet j hj₀ hj' w hw hw') (hBoth m hm).2

end QG.Scalar.Fields
