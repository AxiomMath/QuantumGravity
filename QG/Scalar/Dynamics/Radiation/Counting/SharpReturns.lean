import QG.Scalar.Fields.Returns.Sharp.SharpReturnInstalledGraphs
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Two-kick obstructions in the canonical charge and outgoing domains. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson QG.Spectral QG.Canonical.BindingRanges
open QG.Scalar.Fields
open private sharpStrength_small sharpCount_top sharpCount_bounded neg_largeCharge_of_exitDomain
  from QG.Scalar.Fields.Returns.Sharp.SharpClosingReturns

variable {c : Constants} {x : Realized c}

private theorem neg_outgoing_of_eventual_ordinary_domain (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (t : ℝ) (r : Amp) (m : ℝ)
    (v : x.H.E) (γ : ℕ → ℝ)
    (hv : ∀ n, sharpPhysicalExit w z hz false n t v ∉ (x.F.energy.power m).domain)
    (hOrdinary : ∀ᶠ n in atTop,
      rareReturnOutgoingOrdinary x (closingPulse c t z hz) r sharpScale (sharpStrength false) n v ∈
        (x.F.energy.power m).domain) :
    ¬ Outgoing w (closingPulse c t z hz) r sharpScale (sharpStrength false) γ m v := by
  intro h
  obtain ⟨n, hn, hfree⟩ := ((h 1 zero_lt_one).and hOrdinary).exists
  obtain ⟨u, hu, _⟩ := hn
  have hsum := (x.F.energy.power m).domain.add_mem hu.choose hfree
  let a := rareReturnOutgoingOrdinary x (closingPulse c t z hz) r sharpScale (sharpStrength false) n v
  change cis (-γ n) • sharpPhysicalExit w z hz false n t v - a + a ∈
    (x.F.energy.power m).domain at hsum
  rw [sub_add_cancel] at hsum
  have hne : cis (-γ n) ≠ 0 := Complex.exp_ne_zero _
  exact hv n (by simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
    (x.F.energy.power m).domain.smul_mem (cis (-γ n))⁻¹ hsum)

/-- An all-scale failure of the physical exit graph at each strict subcritical
order gives the canonical obstructions. The ordinary graph uses the same
return wave as the two-kick history and is needed only eventually. -/
theorem sharpReturns_of_fixedDuration (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {s : Set ℝ}
    (hFixed : ∀ (large : Bool) {order j : ℝ}, 0 ≤ order → order < 5*j/3 →
      ∃ z : Label, ∃ hz : Annular (amplitude c.hbar z), ∃ (t : s) (v : x.H.E),
        0 < (t : ℝ) ∧ v ∈ (x.F.energy.power order).domain ∧
          ∀ n, sharpPhysicalExit w z hz large n t v ∉
            ((sharpOutputEnergy x large).power j).domain) :
    Canonical.SharpReturns w e := by
  have hNonneg := (freeOrbit x.F c.quantum).positive
  constructor
  · intro q hq
    obtain ⟨z, hz, t, v, _, hv, hbad⟩ := hFixed true (j := 1) hq.1 (by simpa using hq.2)
    let d := closingPulse c t z hz
    have hd : closing c d := closingPulse_closing c t z hz
    obtain ⟨r, hr⟩ := returnWave_of_closing e d hd
    exact ⟨d, r, sharpScale, sharpStrength true, hd, hr, sharpStrength_small true, sharpCount_top,
      v, hv, neg_largeCharge_of_exitDomain w z hz t r v hbad⟩
  · intro m hm q hq
    have hp : 0 ≤ max q m := hm.le.trans (le_max_right q m)
    have hpj : max q m < 5*m/3 := max_lt hq.2 (by linarith)
    obtain ⟨z, hz, t, v, _, hv, hbad⟩ := hFixed false hp hpj
    let d := closingPulse c t z hz
    have hd : closing c d := closingPulse_closing c t z hz
    obtain ⟨r, hr⟩ := returnWave_of_closing e d hd
    have hSmall := sharpStrength_small false
    obtain ⟨C, _, hOrdinary⟩ := rareReturn_outgoing_ordinary_bound d r sharpScale
      (sharpStrength false) (rareReturn_outgoing_ordinary_integer_of_returnWave d sharpScale
        (sharpStrength false) hSmall.1 sharpCount_bounded S hF hr) m hm.le
    have hFree : ∀ᶠ n in atTop,
        rareReturnOutgoingOrdinary x d r sharpScale (sharpStrength false) n v ∈
          (x.F.energy.power m).domain := by
      have hvₘ := powerDomainAnti hNonneg (le_max_right q m) hv
      filter_upwards [hOrdinary] with n hn
      obtain ⟨u, hu, _⟩ := hn v ((x.F.energy.power m) ⟨v, hvₘ⟩) ⟨hvₘ, rfl⟩
      exact hu.choose
    refine ⟨d, r, sharpScale, sharpStrength false, hd, hr, hSmall, sharpCount_bounded,
      fun γ => ⟨v, powerDomainAnti hNonneg (le_max_left q m) hv, ?_⟩⟩
    exact neg_outgoing_of_eventual_ordinary_domain w z hz t r m v γ hbad hFree

variable {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

theorem sharpReturns_of_factors (e : Canonical.Background x)
    (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    {fraction : ℝ} (hfrac : 0 < fraction) (hLate : LateClockSourceSupport B.clock fraction)
    (hParticle : SmallGraphLoss x.F.energy f.particle)
    (hParticleInv : SmallGraphLoss x.F.energy f.particle.symm)
    (hRadial : SmallGraphLoss x.F.energy f.radial)
    (hRadialInv : SmallGraphLoss x.F.energy f.radial.symm)
    (hRegularInv : SmallGraphLoss x.F.energy f.regular.symm)
    (hPlacementInv : SmallGraphLoss x.F.energy f.placement.symm)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0) :
    Canonical.SharpReturns w e := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  exact sharpReturns_of_fixedDuration w e S hF (s := s) fun large _ _ hOrder hMargin =>
    sharpReturn_normalized_fixedDuration_of_factors hAssigned A E S shear basis hx hfrac hLate
      hParticle hParticleInv hRadial hRadialInv hRegularInv hPlacementInv large hOrder hMargin
      hs hne hpos

end QG.Scalar.Dynamics.Radiation
