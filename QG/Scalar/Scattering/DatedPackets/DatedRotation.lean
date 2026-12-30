import QG.Scalar.Scattering.DatedPackets.DatedColourPrefix

/-! Both graphs come from the chronological product already installed in
the physical factor. The window witnesses are retained for wave calculations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

variable {N : ℕ} {w : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {R : WickShellRamp} {ρ : ℝ → ℝ}

/-- The two spectra realizing the physical rotation with the dated estimates. -/
structure DatedRotation (x : Realized c) (S : Sectors x.H)
    (Z : Unitary x.H x.H) (G : Fin 2 → Spectrum x.H) : Prop where
  step : ∀ i, DatedColourStep x S (G i)
  stone : ∃ V : Fin 2 → ℝ → Unitary x.H x.H, Z = (V 0 1).trans (V 1 1) ∧
    ∀ i, Stone (G i) (fun t => V i (-t*c.hbar))

set_option maxHeartbeats 800000 in
theorem SplittingWindows.Rotation.dated
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hF : x.F = S.fock c.hbar) (hd : 25 ≤ w.d)
    {Z : Unitary x.H x.H} (hZ : w.Rotation C R ρ S Z) :
    ∃ G : Fin 2 → Spectrum x.H, DatedRotation x S Z G ∧
      ∀ i, ∃ U : ℕ → Op x.H, w.DatedWindow C R ρ S U ∧ w.DatedLimit x S i U (G i) := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  have hw (i : Fin 2) : w.DatedWindow C R ρ S (U i 1) := hU i 1
  have h (i : Fin 2) : ∃ G : Spectrum x.H, Stone G (fun t => V i (-t*c.hbar)) ∧
      DatedColourStep x S G ∧ w.DatedLimit x S i (U i 1) G := by
    obtain ⟨G,hG,hGraph⟩ := poleColour_windowGraph C c R hρ hρ₀ hρ₁ S hd
      w.J w.stage w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
      (U i) (hU i) (W i) (V i) (hW i) (hV i)
    refine ⟨G,stoneOfGroup G ?_,(hw i).graph hρ hρ₀ hρ₁ hF i (fun j => hGraph j 0)⟩
    intro t u
    rw [hG, neg_mul, neg_neg, mul_div_cancel_right₀ _ c.quantum.ne']
  choose G hs hg hl using h
  exact ⟨G,⟨hg,V,rfl,hs⟩,fun i => ⟨U i 1, hw i, hl i⟩⟩

end QG.Scalar.Scattering
