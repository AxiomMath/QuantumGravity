import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyCover
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseBands

/-! The pulse error on a first-order free-energy graph. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 900000 in
/-- On one neighborhood of the compact set of nonzero energy centers,
the pulse changes the displaced column by at most `L^(-7/8)` under
the order-two label bound and first free-energy graph bound. -/
theorem newton_pulse_first (R : Canonical.RadialProduct.Data pack collision F)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) {P : Set Amp}
    (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
      Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/32 : ℝ) →
      ∀ {v : x.H.E}, (S.fock c.hbar).energy.graphBound 1 v (L^(1/32 : ℝ)) →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖R.pulse.apply u - u‖ ≤ L^(-(7/8) : ℝ) := by
  let Q (L : ℝ) (f : Amp) :=
    Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
    normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/32 : ℝ) →
    ∀ {v : x.H.E}, (S.fock c.hbar).energy.graphBound 1 v (L^(1/32 : ℝ)) →
      let u := S.scaling L (S.displacement (L • f) v)
      ‖R.pulse.apply u - u‖ ≤ L^(-(7/8) : ℝ)
  refine newton_energy_cover c (fun p hp => (hP p hp).1) hCompact Q ?_
  intro p hp
  obtain ⟨I, b, C, r, hb, hC, hr, hI, hLo, hSep, hTest⟩ :=
    newton_energy_annuli c (hP p hp).1 (hP p hp).2
  obtain ⟨K, hK, hBands⟩ := newton_pulse_bands R S hFree hb hC 1
  have hTop := tendsto_rpow_atTop (by norm_num : 0 < (1/16 : ℝ))
  refine ⟨r, hr, ?_⟩
  filter_upwards [hBands, eventually_ge_atTop (1 : ℝ), hTop.eventually_ge_atTop (2 * K)]
    with L hBand hL hGrow
  intro f hEnergy hNear hf hfW hWeight v hv u
  have hLpos := zero_lt_one.trans_le hL
  obtain ⟨y, hy, hyNorm⟩ := hv
  obtain ⟨hMin, hMax, hCounts⟩ := hTest f hf hEnergy hNear
  have hBound := hBand I hI hLo hSep hf hfW hMin hMax hCounts
    (by simpa only [Nat.cast_one] using hy)
  simp only [pow_one] at hBound
  have hOne : 1 ≤ L^(1/32 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hWeight' : 1 + normAmp (weightAmp (labelWeight 2) f) ≤ 2 * L^(1/32 : ℝ) := by
    rw [two_mul]
    exact add_le_add hOne hWeight
  calc
    ‖R.pulse.apply u - u‖ ≤ K * L⁻¹ * (1 + normAmp (weightAmp (labelWeight 2) f)) * ‖y‖ := hBound
    _ ≤ K * L⁻¹ * (2 * L^(1/32 : ℝ)) * L^(1/32 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWeight' (mul_nonneg hK (inv_nonneg.mpr hLpos.le)))
        hyNorm (norm_nonneg _) (by positivity)
    _ = (2 * K) * L^(-(15/16) : ℝ) := by
      rw [← Real.rpow_neg_one L]
      calc
        _ = (2 * K) * (L^(-1 : ℝ) * L^(1/32 : ℝ) * L^(1/32 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
    _ ≤ L^(1/16 : ℝ) * L^(-(15/16) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hLpos.le _)
    _ = _ := by rw [← Real.rpow_add hLpos]; norm_num

end QG.Scalar.Laboratory
