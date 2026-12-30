import QG.Scalar.Laboratory.NewtonMomentumDyads
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! The centred temporal graph from the five dyads on the displaced joint band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open QG.Scalar.Laboratory (NewtonWeight newton_gram_band_first newton_pulse_first newton_first_dyads)
open private dyad_free_price from QG.Scalar.Laboratory.NewtonMomentumDyads
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell

set_option autoImplicit false
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1200000 in
/-- A uniform bound on the near dyads of the displaced column supplies
a centred graph near the actual pulsed column. -/
theorem newton_kick_trial {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data pack collision F)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) {a ζ : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C a ζ) (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 ≤ K)
    (cost : ∀ {q : ℝ}, 0 < q → ∀ (d : ℝ) (v : x.H.E),
      x.F.energy.P (Iic (2*q)) v = v →
      ∃ y, Graph (R.upper.fit.flat.mult fun p => ((p.1 - d : ℝ) : ℂ)) v y ∧
        ‖y‖ ≤ K * ‖v‖ + ‖(coarseFreeEnergy x q + D.compression (32*q)) v - d • v‖)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' Q)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ρ > (0:ℝ), ∃ J ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
      ∀ {t : ℝ} {v u : x.H.E}, |t| ≤ B →
      (S.jointEnergy c.hbar 1).P (Iic (L^(1/256:ℝ))) v = v → ‖v‖ ≤ 1 →
      let w := S.scaling L (S.displacement (L • f) v)
      let e := normAmp (toEnergy c f)^2
      ‖u-w‖ ≤ 2*L^(-(7/8):ℝ) →
      (∀ I : Finset ℕ, I.card ≤ 5 →
        (∀ i, i ∈ I ↔ L*e/4 ≤ a*(2:ℝ)^i ∧ a*(2:ℝ)^i ≤ 4*(L*e)) →
        ‖(∑ i ∈ I, C i w) - (L*t-L*e) • w‖ ≤ 5*L^(1/8:ℝ)) →
      ∃ z y, ‖R.pulse.apply u - z‖ ≤ J*L^(-(7/8):ℝ) ∧
        Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*t : ℝ) : ℂ)) z y ∧
        ‖y‖ ≤ J*L^(1/8:ℝ) := by
  obtain ⟨b, hb, B₀, _, s, hs, energy⟩ := newton_energy_range hQ hCompact
  obtain ⟨r, hr, pulse⟩ := newton_pulse_first R S hFree hQ hCompact
  obtain ⟨N, hN, free⟩ := newton_free_deviation (c := c) S
  let A := max B₀ B
  have hA : 0 ≤ A := hB.trans (le_max_right _ _)
  let M := max 5 (1+N)
  have hFive : 5 ≤ M := le_max_left _ _
  have hM : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 5).trans hFive
  obtain ⟨J, hJ, fit⟩ := newton_first_dyads D hζ R.upper.fit.flat hK cost hb hA hM
  refine ⟨min r s, lt_min hr hs, J, hJ, ?_⟩
  filter_upwards [pulse, eventually_ge_atTop (1:ℝ),
    newton_gram_band_first (S.joint_nonnegative c.quantum zero_le_one)]
    with L pulseAtL hL band
  intro p hp f hEnergy hNear hf hfW h₂ t v u ht hv hvN w e hDist hDyads
  have hL₀ := zero_lt_one.trans_le hL
  have hWeight : normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/32:ℝ) :=
    h₂.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hGraph : (S.fock c.hbar).energy.graphBound 1 v (L^(1/32:ℝ)) :=
    NewtonWeight.free .joint zero_le_one (band hv hvN)
  have hPulse := pulseAtL p hp hEnergy (hNear.trans (min_le_left _ _)) hf hfW hWeight hGraph
  have hRate : 0 ≤ L^(-(7/8):ℝ) := Real.rpow_nonneg hL₀.le _
  have hPulsed : ‖R.pulse.apply u - w‖ ≤ M * L^(-(7/8):ℝ) := by
    calc
      _ ≤ ‖R.pulse.apply u - R.pulse.apply w‖ + ‖R.pulse.apply w - w‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2*L^(-(7/8):ℝ) + L^(-(7/8):ℝ) := by
        rw [← map_sub, R.pulse.apply.norm_map]
        exact add_le_add hDist hPulse
      _ = 3*L^(-(7/8):ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 5).trans hFive) hRate
  have he : e ∈ Icc b B₀ := energy p hp hEnergy (hNear.trans (min_le_right _ _))
  have hLower : b*L ≤ L*e := by
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left he.1 hL₀.le
  have hUpper : L*e ≤ A*L := by
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (he.2.trans (le_max_left _ _)) hL₀.le
  have hTime : |L*t| ≤ A*L := by
    rw [abs_mul, abs_of_pos hL₀, mul_comm A]
    exact mul_le_mul_of_nonneg_left (ht.trans (le_max_right _ _)) hL₀.le
  have hw : ‖w‖ ≤ 1 := by simpa only [w, LinearIsometryEquiv.norm_map] using hvN
  obtain ⟨g, hg, hgN⟩ := hGraph
  obtain ⟨y, hy, hyN⟩ := free hL hf hfW hg
  rw [free_center_energy c f hEnergy] at hyN
  have hwGraph : Graph x.F.energy.operator w y := by rw [hFree]; exact hy
  have hFreePrice : ‖y - (L*e) • w‖ ≤ M * L^(1/8:ℝ) :=
    hyN.trans (dyad_free_price hL hN (le_max_right _ _) (norm_nonneg g) hWeight hgN)
  exact fit hL hLower hUpper hTime hw
    (by rw [sub_self, norm_zero]; exact mul_nonneg hM hRate) hPulsed hwGraph hFreePrice
    (fun I hI hi => (hDyads I hI hi).trans
      (mul_le_mul_of_nonneg_right hFive (Real.rpow_nonneg hL₀.le _)))

end QG.Scalar.Fields
