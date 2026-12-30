import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkFinite
import QG.Scalar.Scattering.Trees.Expansion.FastTreeThird

/-! At any positive inner radii we may take finite colour prefixes
along a sequence. Each occupation of the resulting columns is an
ordered walk on the original freely timed packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting
open private choose_prefix from QG.Scalar.Scattering.Trees.Expansion.FastTreeThird

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}

/-- The inner radius can shrink faster than a. The input is ordered,
and no relation among the particle spins is required. -/
theorem DatedFlightColumns.annular_walk {n : ℕ}
    (D : ∀ i : Fin n → MarkKind, DatedFlightColumns z S T i) (i : EndKind n)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d) (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ b, windows.DatedWindow C (ramp c) (profile c) S (clock b))
    (hl : ∀ b, windows.DatedLimit x S b (clock b) (Γ b)) (d : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    {price : ℕ → ℝ} (Y : ∀ j, DatedResidueFamily z n (a j*ρ)⁻¹ (price j))
    (t : ℕ → ℝ) (U : ℕ → Sector n) (hu : ∀ j, Ordered (cartesian c (U j)))
    (hann : ∀ᶠ j in atTop, ∃ δ > (0:ℝ),
      ∀ᵐ q ∂volume, cartesian c (U j) q ≠ 0 → ∀ b, ‖q b‖ ∈ Icc δ (a j*ρ)) :
    ∃ X : ℕ → ℕ → x.H.E,
      (∀ k m, FastTreeWalk c (datedGapCut c W j₀ windows.d)
        (fun j (_ : Unit) => labTimedSector (t j) (cartesian c (U j))) k
        (fun j _ => S.wave m (x.F.free (t j) (X j k)))) ∧
      ∀ᶠ j in atTop, ∀ k ≤ d, cubicEnd D Γ (Y j) i (t j) (U j) k = X j k := by
  have h := cubicEnd_annular (d := d) (K := n+d) le_rfl D i hT white hF hs hΓ hU hl hρ
  let E j M := finiteEnd D (n+d) (fastTreePrefix windows S clock M) (Y j) i (t j) (U j)
  have he : ∀ᶠ j in atTop, ∀ᶠ M in atTop, ∀ k ≤ d,
      cubicEnd D Γ (Y j) i (t j) (U j) k = E j M k := by
    filter_upwards [ha.eventually h,hann] with j hj hband
    obtain ⟨δ,hδ,hb⟩ := hband
    exact (hj δ hδ).mono fun _ hM => hM (Y j) (t j) (U j) (hu j) hb
  obtain ⟨M,hM⟩ := choose_prefix he
  exact ⟨fun j => E j (M j),prefix_walk D hF hT hs hd hU (n+d) M Y t U hu i,hM⟩

end QG.Scalar.Scattering
