import QG.Scalar.Fields.Newton.Profiles.NewtonProfileCap

/-! Homogeneous graph estimate for the two Newton colour profiles. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral

set_option autoImplicit false

/-- The cap-removal estimate on the actual scaled, displaced column scales
with the norm of the order-16 free-energy graph output. It holds for every
input in that domain, uniformly under the same amplitude and dyad bounds. -/
theorem newton_profile_homogeneous {N : ℕ} {c : Constants}
    (w : SplittingWindows N c) (W : Windows) (Ec δ a : ℝ)
    {B : ℕ → ℕ → Op completedHilbert} (hB : NewtonColourProfiles w W Ec δ a B)
    (hMask : ∀ j i, NewtonColourMask c (B j i))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P))
    {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v z : completedHilbert.E},
          Graph ((completedSectors.fock c.hbar).energy.power 16) v z →
          ∀ j i : ℕ, L^(3/5 : ℝ) ≤ r (w.d + i) →
            let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
            let s := r (w.d + i)
            let t := (w.J i : ℝ)
            let X := ((newtonColourCharge c (r j) (1/s)).spectral completedSectors).bounded
              (fun q => (newtonColourLogFactor δ a t q : ℂ))
            let Y := ((newtonColourCharge c (r j) (t^32/s)).spectral completedSectors).bounded
              (fun q => (newtonColourAffineFactor δ t q : ℂ))
            ‖B j i u - X (Y u)‖ ≤ 4 * (L^8)⁻¹ * ‖z‖ := by
  obtain ⟨ρ, hρ, hCap⟩ := newton_profile_cap w W Ec δ a hB hMask hP hCompact hb hA
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hCap, eventually_ge_atTop (1 : ℝ)] with L hCap hL
  intro p hp f hfE hClose hEnergy hf hfW hWeight v z hz j i hs u s t X Y
  by_cases hzZero : z = 0
  · subst z
    have hvNorm := powerExpansive (completedSectors.energyScale c.quantum).nonnegative
      (by norm_num : (0 : ℝ) ≤ 16) hz
    have hvZero : v = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [norm_zero] using hvNorm)
      (norm_nonneg _))
    simp [u, hvZero]
  · have hzPos : 0 < ‖z‖ := norm_pos_iff.mpr hzZero
    let α : ℂ := ‖z‖
    have hαNorm : ‖α‖ = ‖z‖ :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (norm_nonneg _))
    have hGraph : Graph ((completedSectors.fock c.hbar).energy.power 16)
        (α⁻¹ • v) (α⁻¹ • z) :=
      graphMem.mpr (((completedSectors.fock c.hbar).energy.power 16).graph.smul_mem
        α⁻¹ (graphMem.mp hz))
    have hNorm : ‖α⁻¹ • z‖ ≤ L^(1/4 : ℝ) := by
      rw [norm_smul, norm_inv, hαNorm, inv_mul_cancel₀ hzPos.ne']
      exact Real.one_le_rpow hL (by norm_num)
    have hError := hCap p hp hfE hClose hEnergy hf hfW hWeight hGraph hNorm j i hs
    let u₀ := completedSectors.scaling L (completedSectors.displacement (L • f) (α⁻¹ • v))
    change ‖B j i u₀ - X (Y u₀)‖ ≤ 4 * (L^8)⁻¹ at hError
    have hu₀ : u₀ = α⁻¹ • u := by simp only [u₀, u, map_smul]
    rw [hu₀] at hError
    simp only [map_smul, ← smul_sub, norm_smul, norm_inv, hαNorm] at hError
    exact (inv_mul_le_iff₀' hzPos).mp hError

end QG.Scalar.Fields
