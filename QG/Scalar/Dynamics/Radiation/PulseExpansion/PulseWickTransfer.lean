import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourShell
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

/-! Symmetry and additive energy transfer survive removal of the two
cutoffs at each original contact. -/

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private idealColourCut_row_price idealColourCut_row_unique
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The transfer width is that of the physical projection, uniformly in
the cap and the reference energy window. -/
theorem pulse_contact_transfer
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n))
    (n : ℕ) (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ v : (idealColourEnergyPower S c).domain,
      Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T v))) :
    (∀ u v : (idealColourEnergyPower S c).domain, ⟪T u, (v : H.E)⟫_ℂ = ⟪(u : H.E), T v⟫_ℂ) ∧
    ∀ D : ℝ, ∀ v : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic D) v = (v : H.E) →
      (S.fock c.hbar).energy.P (Iic (D + 2*w.C₁/idealColourCutRadius w n)) (T v) = T v := by
  let A k := idealColourCutShell w S n (V k n)
  constructor
  · intro u v
    apply tendsto_nhds_unique ((hT u).inner tendsto_const_nhds)
    refine (tendsto_const_nhds.inner (hT v)).congr fun k => ?_
    have hA : IsSelfAdjoint (A k) := by
      apply wickVertexDyadic_projectedShell_selfAdjoint
      change star (V k n + star (V k n)) = V k n + star (V k n)
      rw [star_add, star_star, add_comm]
    exact (hA.isSymmetric (u : H.E) (v : H.E)).symm
  · intro D v hv
    let E := (S.fock c.hbar).energy
    let Q := E.P (Iic (D + 2*w.C₁/idealColourCutRadius w n))
    obtain ⟨_,_,hRow⟩ := idealColourCut_row_price P R hρ hρ₀ hρ₁ w S
    refine tendsto_nhds_unique (Q.continuous.tendsto _ |>.comp (hT v)) ((hT v).congr ?_)
    intro k
    let d := (2*w.C₁+1)*((k:ℝ)+1)
    have hw : 0 ≤ 2*w.C₁+1 := by linarith [w.energy,c.quantum]
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    obtain ⟨U,hU,_,hWin⟩ := hRow n d hd _ _
      (idealColourCut_reference_bounded w d n) (idealColourCut_reference_cutoff w d n)
    rw [idealColourCut_row_unique hU (hV k n)] at hWin
    have he := DFunLike.congr_fun (hWin D) (v : H.E)
    simpa only [Q, E, Function.comp_apply, ContinuousLinearMap.comp_apply, hv] using he.symm

end QG.Scalar.Dynamics.Radiation
