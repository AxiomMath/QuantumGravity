import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkResidue
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBudget
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLayer

/-! Ordered pair tests at one annulus for all marks. The last argument
can be chosen anywhere in the supported Cartesian unit ball. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition

variable {c : Constants} {n : ℕ} {P : Set (Shell n)} {δ ρ a : ℝ}

/-- Both faces of the scaled annulus persist for merely ordered packets. -/
theorem softMark_annulus (hP : IsCompact P) (hδ : 0 < δ)
    (hp : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (ha : 0 < a) {u : Sector n} (hu : supported P u) :
    let U := cartesian c (rescalePacket a u)
    Ordered U ∧ ∀ᵐ q ∂volume, U q ≠ 0 → ∀ i, ‖q i‖ ∈ Icc (a*δ) (a*ρ) := by
  have ho := ordered_cartesian_supported c hP
    (fun k hk i => norm_pos_iff.mp ((mul_pos c.quantum hδ).trans_le (hp k hk i).1)) hu
  have hv := ordered_rescale c _ ha _ ho
  refine ⟨hv,?_⟩
  filter_upwards [(softMark_supported (supported_rescale hu ha) hv).2] with q hq hn i
  obtain ⟨k,hk,he⟩ := not_imp_comm.mp hq hn
  have hi := congrFun he i
  have hnorm := congrArg norm hi
  change ‖a • k i‖ = ‖c.hbar • q i‖ at hnorm
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg c.quantum.le] at hnorm
  constructor
  · apply (mul_le_mul_iff_right₀ c.quantum).mp
    rw [← hnorm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp k hk i).1 ha.le
  · apply (mul_le_mul_iff_right₀ c.quantum).mp
    rw [← hnorm,mul_left_comm c.hbar]
    exact mul_le_mul_of_nonneg_left (hp k hk i).2 ha.le

theorem softMark_test (hP : IsCompact P) (hδ : 0 < δ)
    (hp : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (ha : 0 < a) {u : Sector n} (hu : supported P u) {C : ℝ} (hn : normSector (cartesian c u) ≤ C) :
    DatedTest c (a*ρ) C (rescalePacket a u) := by
  obtain ⟨ho,hs⟩ := softMark_annulus hP hδ hp ha hu
  exact ⟨ho,(ordered_rescale_norm c u ha).trans_le hn,hs.mono fun _ h ne i => (h ne i).2⟩

variable {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {σ : Shear c} {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {ramp : WickShellRamp} {profile : ℝ → ℝ} {clock : Fin 2 → ℕ → Op x.H}

theorem DatedFlightColumns.bare_ball
    (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j) (i : EndKind n)
    (hT : OrderedVertex S σ T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ l, windows.DatedWindow C ramp profile S (clock l))
    (hl : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    (hP : IsCompact P) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    {d : ℕ} (hd : n ≤ d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueFamily z n (a*ρ)⁻¹ r),
      ∀ t u, supported P u → normSector (cartesian c u) ≤ H → ∀ k ≤ d,
        DatedHardLayer x S n k a K (bareCoefficient D Γ Y i t (rescalePacket a u) k) := by
  obtain ⟨K,hK,hb⟩ := bare_test_budget D i hT white hF hΓ hd hρ hH
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,bare_annular_floor D i hT white hF hΓ hU hl hδ hρ d,
    eventually_mem_nhdsWithin] with a hb' hf ha r Y t u hu hn k hk
  obtain ⟨ho,hs⟩ := softMark_annulus hP hδ hp ha hu
  obtain ⟨hD,hE,hN⟩ := hb' Y t _ (softMark_test hP hδ hp ha hu hn) k hk
  exact ⟨hD,hE,hN,hf Y t _ ho hs k hk⟩

end QG.Scalar.Scattering
