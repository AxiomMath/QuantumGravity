import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyCover
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseShell

/-! Applied comparison on compact sets of nonzero energy coordinates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    {D : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

set_option maxHeartbeats 1400000 in
/-- One neighbourhood works at all centres and for every trial comparison
column b. The two incoming graph vectors may have different sizes. -/
theorem newton_shell_compare (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let V := U.trans R.pulse.apply
        ∀ {w}, Graph D.operator (U v) w →
          ∃ y, Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) (V v) (V y) ∧
            ∀ {b t}, Graph ((S.fock c.hbar).energy.power 16) b t →
              ‖y - b‖ ≤ 2 * (L^4)⁻¹ * ‖z‖ + ‖w - U b‖ + (L^10)⁻¹ * ‖t‖ := by
  let Q (L : ℝ) (f : Amp) :=
        Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖R.pulse.apply u - u‖ ≤ (L^10)⁻¹ * ‖z‖ ∧
          ∀ {w}, Graph D.operator u w →
          ∃ y, Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) (R.pulse.apply u) y ∧
            ‖y - w‖ ≤ 2 * (L^4)⁻¹ * ‖z‖
  obtain ⟨r,hr,hAll⟩ := newton_energy_cover c (fun p hp => (hP p hp).1) hCompact Q
    (fun p hp => newton_pulse_shell R T S hFree hFlat hC hSpatial hζ hK hTransfer
      (hP p hp).1 (hP p hp).2)
  refine ⟨r,hr,?_⟩
  filter_upwards [hAll] with L hApply p hp f hE hClose hf hfW h₄ h₁₇ v z hz U V w hw
  have hGraph := hApply p hp hE hClose hf hfW h₄ h₁₇ hz
  obtain ⟨u,hu,huN⟩ := hGraph.2 hw
  refine ⟨V.symm u,by rwa [V.apply_symm_apply],?_⟩
  intro b t ht
  have hPulse : ‖V b - U b‖ ≤ (L^10)⁻¹ * ‖t‖ :=
    (hApply p hp hE hClose hf hfW h₄ h₁₇ ht).1
  rw [← V.norm_map (V.symm u - b), map_sub, V.apply_symm_apply]
  exact (norm_sub_le_norm_sub_add_norm_sub u (U b) (V b)).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub u w (U b)).trans
      (add_le_add huN le_rfl)) ((norm_sub_rev _ _).trans_le hPulse))

end QG.Scalar.Fields
