import QG.Scalar.Fields.Newton.Profiles.NewtonFlatCost
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseGraph
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseInverse

/-! The first applied graph at a displaced positive energy, with both
the rounded row decisions and the cancelling pulse installed. -/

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

set_option maxHeartbeats 1000000 in
/-- The error is relative to the incoming graph. The same neighbourhood
controls the bare pulse on any additional controlled column. -/
theorem newton_pulse_shell (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    {p : Amp} (hp : Amplitude p) (hpNorm : 0 < normAmp p) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖R.pulse.apply u - u‖ ≤ (L^10)⁻¹ * ‖z‖ ∧
          ∀ {w}, Graph D.operator u w →
          ∃ y, Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) (R.pulse.apply u) y ∧
            ‖y - w‖ ≤ 2 * (L^4)⁻¹ * ‖z‖ := by
  obtain ⟨B,hB,hCost⟩ := newton_flat_cost T hC hSpatial hζ hK hTransfer 6
  obtain ⟨r,hr,hPulse⟩ := newton_pulse_graph R S hFree hp hpNorm
  obtain ⟨I,b,N,s,hb,_,hs,_,_,_,hTest⟩ := newton_energy_annuli c hp hpNorm
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [hPulse, newton_pulse_inverse c S hb, eventually_ge_atTop B,
    eventually_gt_atTop (0:ℝ)] with L hP hInv hLarge hL
  intro f hE hClose hf hfW h₄ h₁₇ v z hz u
  obtain ⟨hNorm,t,ht,htN⟩ := hP hf hfW hE (hClose.trans (min_le_left _ _)) h₄ h₁₇ hz
  refine ⟨hNorm,?_⟩
  intro w hw
  have hMin := (hTest f hf hE (hClose.trans (min_le_right _ _))).1
  obtain ⟨k,hk,hkN⟩ := hInv hf hfW hMin h₁₇ hz
  rw [← hFree] at hk
  obtain ⟨y,hy,hyN⟩ := hCost hw hk
  rw [← hFlat] at hy
  let E := R.upper.fit.flat.mult fun p => (p.1:ℂ)
  have hSum : Graph E (R.pulse.apply u - u + u) (t + y) :=
    graphMem.mpr (E.graph.add_mem (graphMem.mp ht) (graphMem.mp hy))
  rw [sub_add_cancel] at hSum
  have hRate : B * (L^5)⁻¹ ≤ (L^4)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right hLarge (by positivity : 0 ≤ (L^5)⁻¹)).trans_eq ?_
    rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  refine ⟨t+y, hSum, ?_⟩
  rw [add_sub_assoc, two_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add htN (hyN.trans ?_))
  exact (mul_le_mul_of_nonneg_left hkN hB).trans
    ((mul_assoc B _ _).symm.le.trans (mul_le_mul_of_nonneg_right hRate (norm_nonneg _)))

end QG.Scalar.Fields
