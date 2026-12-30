import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkTrial
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSecond

/-! All five physical corrections for the hard row reduce to the
three two-cubic readings, uniformly on the whole ordered output ball.
This reduction is independent of the two dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition RadialRegistration DatedFlightColumns
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {δ ρ : ℝ} {a : ℕ → ℝ}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {T : Op x.H} {σ : Shear c}
    {ramp : WickShellRamp} {profile : ℝ → ℝ}
    {clock : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

set_option maxHeartbeats 900000 in
theorem RadialRegistration.Calibrated.correction_second (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar) (M : Ends z)
    (hard : Hard P Q) (hf : SmoothPackets c F P)
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (hP : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (hQ : ∀ k ∈ Q, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (ha₀ : Tendsto a atTop (𝓝[>] 0)) (ha' : ∀ l, 0 < a l) (r s : ℕ → ℝ)
    (u v : ℕ → Sector 2) (hu : ∀ l, u l ∈ F) (hv : ∀ l, supported Q (v l))
    (hn : ∀ l, normSector (cartesian c (v l)) ≤ 1)
    (hU : ∀ l, windows.DatedWindow C ramp profile S (clock l))
    (hLimit : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    (hΓ : DatedRotation x S Z Γ)
    (hT : OrderedVertex S σ T) (white : WhiteBasis)
    (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i) (i j : EndKind 2)
    {price : ℕ → ℝ} (Y : ∀ l, DatedResidueFamily z 2 (a l*ρ)⁻¹ (price l)) :
    let b := fun l => rescalePacket (a l) (u l)
    let d := fun l => rescalePacket (a l) (v l)
    let X := fun l => endCoefficient D Γ R M (Y l) i (r l) (b l)
    let X' := fun l => endCoefficient D Γ R M (Y l) j (s l) (d l)
    let U := fun l => cubicEnd D Γ (Y l) i (r l) (b l)
    let V := fun l => cubicEnd D Γ (Y l) j (s l) (d l)
    Tendsto (fun l => (DatedExpansion.correction 2 (X l) (X' l) - datedSecond (U l) (V l)) /
      (a l : ℂ)^2) atTop (𝓝 0) := by
  intro b d X X' U V
  obtain ⟨B,hB,hbound⟩ := smoothPackets_cartesian_norm_le hard.1 (mul_pos c.quantum hδ)
    (fun k hk l => (hP k hk l).1) hf
  obtain ⟨K,hK,hK'⟩ := bare_ball D i hT white hF hΓ hU hLimit hard.1 hδ hρ hP le_rfl hB
  obtain ⟨H,hH,hH'⟩ := bare_ball D j hT white hF hΓ hU hLimit hard.2.1 hδ hρ hQ
    le_rfl zero_le_one
  let L := fun l => bareCoefficient D Γ (Y l) i (r l) (b l)
  let L' := fun l => bareCoefficient D Γ (Y l) j (s l) (d l)
  have hL : ∀ᶠ l in atTop, ∀ k ≤ 2, DatedHardLayer x S 2 k (a l) K (L l k) :=
    (ha₀.eventually hK').mono fun l h =>
      h (Y l) (r l) _ (hf.1 _ (hu l)).1 (hbound _ (hu l))
  have hL' : ∀ᶠ l in atTop, ∀ k ≤ 2, DatedHardLayer x S 2 k (a l) H (L' l k) :=
    (ha₀.eventually hH').mono fun l h => h (Y l) (s l) _ (hv l) (hn l)
  refine (h.lower_second R hp gain hF ha₀ r s hK hH L L' hL hL').congr' ?_
  have hsmall := datedBudget_energy ha₀
  filter_upwards [hL,hL',hsmall.eventually_le_const zero_lt_one,
    hsmall.eventually (gt_mem_nhds R.low.shifts.small.1)] with l h₁ h₂ hle hlt
  have hu' := supported_rescale (hf.1 _ (hu l)).1 (ha' l)
  have hv' := supported_rescale (hv l) (ha' l)
  have hard' := hard_dilate hard (ha' l)
  obtain ⟨ho,ho'⟩ := hard_cartesian c hard' hu' hv'
  have e₁ : L l 0 = p.inject 2 (b l) := bare_zero D Γ (Y l) i (r l) hF ho
  have e₂ : L' l 0 = p.inject 2 (d l) := bare_zero D Γ (Y l) j (s l) hF ho'
  have h₀ := (h₁ 0 (by decide)).energy
  have h₀' := (h₂ 0 (by decide)).energy
  rw [e₁] at h₀
  rw [e₂] at h₀'
  have he : datedSecond (L l) (L' l) = datedSecond (U l) (V l) :=
    bare_second D Γ (Y l) i j (r l) (s l) hF hard' hu' hv'
  dsimp only [X,X']
  rw [end_lower D Γ (Y l) i (r l) _ M R h ha hle hlt h₀,
    end_lower D Γ (Y l) j (s l) _ M R h ha hle hlt h₀',← he]
  rfl

end QG.Scalar.Scattering
