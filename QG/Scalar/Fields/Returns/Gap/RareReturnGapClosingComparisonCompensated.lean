import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonIdentity
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonSource

/-! Subtract the first kick's exact jet inside the signed wait comparison. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The clock bound applies to the first kicked state after subtraction
of both vacuum and its exact first derivative. A source primitive keeps
the leading part of this reached clock difference. The first derivative's
clock defect appears inside the difference of the phase-corrected last
kick and identity. The transported source and this last-kick term are
compared with the physical centre together. -/
theorem rareReturn_closing_jet_compensated_graph {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ) {L : ℝ} (hL : 0 < L)
    (b p a : ℝ) (phase : ℂ) (centre : x.H.E) (source primitive : ℝ → x.H.E)
    {M K K' : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let V := U.trans D
    let W₁ (β : ℝ) := A.W S B ((β : ℂ) • g)
    let W₂ := A.W S B (-((b : ℂ) • q))
    let R (u : x.H.E) := W₁ b S.vac - S.vac - (b : ℂ) • u
    let Δ (v : x.H.E) := D (x.F.free t (U v) - U (x.F.free t v))
    let C (v : x.H.E) := phase⁻¹ • V (W₂ (V.symm v))
    let τ := -1 / c.hbar
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt primitive ((-t / c.hbar) • (Complex.I • source s)) s) →
    (∀ u, HasDerivAt (fun β => W₁ β S.vac) u 0 →
      ∃ v', Graph x.F.energy.operator (R u) v' ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∃ y,
          Graph x.F.energy.operator (U (x.F.free (t*s) (R u))) y ∧
          x.F.energy.graphBound a
            (x.F.free (T-T*s) (D (y - U (x.F.free (t*s) v'))) - source s) M) →
    (∀ u y, HasDerivAt (fun β => W₁ β S.vac) u 0 →
      Graph (x.F.energy.power a) (Δ (R u) - (primitive 1 - primitive 0)) y →
      x.F.energy.graphBound p (C (Δ (R u) - (primitive 1 - primitive 0))) (K * ‖y‖)) →
    (∀ u, HasDerivAt (fun β => W₁ β S.vac) u 0 →
      x.F.energy.graphBound p
        (C (primitive 1 - primitive 0) + (b : ℂ) • (C (Δ u) - Δ u) - centre) K') →
    ∃ pair : x.H.E, (∀ n, n ≠ 2 → S.wave n pair =ᵐ[volume] 0) ∧
      HasDerivAt (fun β : ℝ => D
        ((A.form (shift q)).quadraticPart.action S B ((-τ)*β)
          (x.F.free t ((A.form (shift g)).quadraticPart.action S B (τ*β) S.vac)))) (D pair) 0 ∧
      let Y := W₂ (x.F.free t (W₁ b S.vac))
      let exit := D (x.energyMap (exitRun w (closingPulse c T z hz) L b x.o))
      x.F.energy.graphBound p (phase⁻¹ • exit - V (phase⁻¹ • Y) -
        (b : ℂ) • (rareReturn_exitDerivative w (closingPulse c T z hz) L - V pair) - centre)
        (K * (|t| / c.hbar * M) + K') := by
  intro t g q U D V W₁ W₂ R Δ C τ hPrimitive hResidual hCarry hCross
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨u, pair, hu, hPair, hPure, _, hIdentity⟩ :=
    rareReturn_closing_compensated_wait_identity hAssigned w A S B hx z hz T hL
  obtain ⟨v', hv', hGap⟩ := hResidual u hu
  obtain ⟨y, hy, hn⟩ := rareReturn_closing_wait_graph_subtract_source
    S hF hL T a hv' hM source primitive hPrimitive hGap
  obtain ⟨z₁, hz₁, hn₁⟩ := hCarry u y hu hy
  obtain ⟨z₂, hz₂, hn₂⟩ := hCross u hu
  refine ⟨pair, hPair, hPure, ?_⟩
  dsimp only
  have hEq := hIdentity b phase
  change phase⁻¹ • D (x.energyMap (exitRun w (closingPulse c T z hz) L b x.o)) -
    V (phase⁻¹ • W₂ (x.F.free t (W₁ b S.vac))) -
    (b : ℂ) • (rareReturn_exitDerivative w (closingPulse c T z hz) L - V pair) =
      C (Δ (W₁ b S.vac - S.vac)) - (b : ℂ) • Δ u at hEq
  rw [hEq]
  refine ⟨z₁ + z₂, ?_, ?_⟩
  · have h := graphMem.mpr ((x.F.energy.power p).graph.add_mem (graphMem.mp hz₁) (graphMem.mp hz₂))
    change Graph (x.F.energy.power p)
      (C (Δ (R u) - (primitive 1 - primitive 0)) +
        (C (primitive 1 - primitive 0) + (b : ℂ) • (C (Δ u) - Δ u) - centre))
      (z₁ + z₂) at h
    have hComm : Δ (R u) = Δ (W₁ b S.vac - S.vac) - (b : ℂ) • Δ u := by
      simp only [R, Δ, map_sub, map_smul, smul_sub]
      abel
    convert h using 1
    rw [hComm]
    simp only [C, map_sub, map_smul, smul_sub, smul_comm phase⁻¹ (b : ℂ)]
    abel
  · exact (norm_add_le _ _).trans (add_le_add (hn₁.trans (mul_le_mul_of_nonneg_left hn hK)) hn₂)

end QG.Scalar.Fields
