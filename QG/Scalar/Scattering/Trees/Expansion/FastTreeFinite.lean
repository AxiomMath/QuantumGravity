import QG.Scalar.Scattering.Trees.Expansion.FastTreePath
import QG.Scalar.Scattering.Trees.Expansion.DatedCubicLayer

/-! An exact sum of finitely many bounded blocks on the marked
test. All coefficients through the chosen order use the same prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}
variable {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}

namespace DatedFlightColumns

/-- The ordered end at a finite colour prefix. The shear is still the
actual vacuum-divided polynomial, on the forward residue. -/
def finiteEnd (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (K : ℕ) (B : Fin 2 → Op x.H) {L r : ℝ} (Y : DatedResidueFamily z n L r)
    (i : EndKind n) (t : ℝ) (u : Sector n) (k : ℕ) : x.H.E :=
  match i with
  | some l => ∑ e ∈ DatedPath.layer n k with e.slots = ∅,
      e.finiteColumn (D l) K B t ((Y l).forward.act u)
  | none => if k = 0 then p.inject n u else 0

theorem cubicEnd_finite {d K : ℕ} (hk : n+d ≤ K)
    (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j) (i : EndKind n)
    (hT : OrderedVertex S A T) (white : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hs : Scheduled W j₀ windows)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i))
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P)
    (hF' : SmoothPackets c F P) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ q ∈ P, ∀ i, ‖q i‖ ∈ Icc (c.hbar*δ) (c.hbar*ρ))
    (tensor : Bool) (ht : ∀ u ∈ F, ∀ q s, u q s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ {r : ℝ}
      (Y : DatedResidueFamily z n (a*ρ)⁻¹ r), ∀ t, ∀ u ∈ F, ∀ k ≤ d,
      cubicEnd D Γ Y i t (rescalePacket a u) k =
        finiteEnd D K (fastTreePrefix windows S clock M) Y i t (rescalePacket a u) k := by
  cases i with
  | none => exact .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ _ => rfl
  | some l =>
    let I := (Finset.range (d+1)).sigma (DatedPath.layer n)
    have hall := (eventually_all_finset I).mpr fun ek hek => by
      obtain ⟨hk',he⟩ := Finset.mem_sigma.mp hek
      obtain ⟨h₁,h₂⟩ := (DatedPath.mem_layer ek.2).mp he
      have hb : n + ek.2.cubics ≤ K := by
        unfold DatedPath.weight at h₂
        have := Finset.mem_range.mp hk'
        omega
      exact ek.2.finite_prefix h₁ hb (D l) hT white hF hs hΓ hU hl hP hF' hδ hρ hp tensor ht
    filter_upwards [hall] with a ha
    filter_upwards [(eventually_all_finset I).mpr ha] with M hM r Y t u hu k hkd
    simp only [cubicEnd,cubic,finiteEnd]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hem,hslot⟩ := Finset.mem_filter.mp he
    have heI : (⟨k,e⟩ : Σ _ : ℕ, DatedPath n) ∈ I :=
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkd),hem⟩
    exact (hM _ heI (Y l) t u hu).trans (by dsimp only; rw [hslot]; rfl)

end DatedFlightColumns

end QG.Scalar.Scattering
