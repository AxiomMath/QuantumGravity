import QG.Scalar.Scattering.DatedPackets.DatedLowerRemainder
import QG.Scalar.Scattering.Trees.Expansion.DatedPathFive

/-! Strip the conjugated lower product on a hard input, including a
free end. The empty mark has only the free injection in degree zero. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {S : Sectors x.H} {a : ℕ → ℝ} {n k : ℕ} {K H : ℝ}

variable {w : Field x} {z : Residues p f w} {T : Op x.H}
    {L r : ℝ} {σ : Shear c}
variable {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {ramp : WickShellRamp} {profile : ℝ → ℝ} {clock : Fin 2 → ℕ → Op x.H}

namespace DatedFlightColumns

def bareCoefficient (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (Y : DatedResidueFamily z n L r) (i : EndKind n)
    (t : ℝ) (u : Sector n) : ℕ → x.H.E :=
  match i with
  | some j => (D j).coefficient Γ (Y j) t u
  | none => fun k => if k = 0 then p.inject n u else 0

theorem bare_zero (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (Y : DatedResidueFamily z n L r) (i : EndKind n)
    (t : ℝ) (hF : x.F = S.fock c.hbar) {u : Sector n} (hu : Ordered (cartesian c u)) :
    bareCoefficient D Γ Y i t u 0 = p.inject n u := by
  cases i with
  | none => exact ite_eq_left rfl
  | some j => exact (D j).coefficient_zero Γ (Y j) hF t hu

theorem end_lower (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (Y : DatedResidueFamily z n L r) (i : EndKind n)
    (t : ℝ) (u : Sector n) (M : Ends z) (R : RadialProduct.Data p A f)
    (h : Calibrated p A f W start) (ha : Assigned x f) {E : ℝ}
    (hE : E ≤ 1) (he : E < c.mass * R.M.B) (hu : boundedEnergy x E (p.inject n u)) :
    endCoefficient D Γ R M Y i t u = fun k => datedLower R.low t (bareCoefficient D Γ Y i t u k) := by
  cases i with
  | some j => rfl
  | none =>
    funext k
    dsimp only [endCoefficient,bareCoefficient]
    split
    · exact datedFlight_free M R h ha.1 t u hE he hu
    · exact (map_zero _).symm

theorem bare_bound (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (i : EndKind n)
    (hT : OrderedVertex S σ T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ l, windows.DatedWindow C ramp profile S (clock l))
    (hl : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P)
    (hF' : SmoothPackets c F P) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ q ∈ P, ∀ i, ‖q i‖ ∈ Icc (c.hbar*δ) (c.hbar*ρ))
    (tensor : Bool) (ht : ∀ u ∈ F, ∀ q s, u q s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) {d : ℕ} (hd : n ≤ d) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueFamily z n (a*ρ)⁻¹ r),
      ∀ t, ∀ u ∈ F, ∀ k ≤ d,
      DatedHardLayer x S n k a K (bareCoefficient D Γ Y i t (rescalePacket a u) k) := by
  let j := i.getD (fun _ => .both)
  obtain ⟨K,hK,hb⟩ := (D j).hard_budget hT white hF hΓ hd hP hF' hδ hρ hp
  obtain ⟨_,_,htrial⟩ := datedFlight_trial hP hF' hδ hp
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,(D j).hard_floor hT white hF hΓ hU hl hP hF' hδ hρ hp tensor ht d,
    eventually_mem_nhdsWithin] with a hb hf ha r Y t u hu k hk
  change 0 < a at ha
  have hraw : DatedHardLayer x S n k a K
      ((D j).coefficient Γ (Y j) t (rescalePacket a u) k) := by
    obtain ⟨hd,he,hn⟩ := hb (Y j) t u hu k hk
    exact ⟨hd,he,hn,hf (Y j) t u hu k hk⟩
  cases i with
  | some j' => exact hraw
  | none =>
    by_cases hk₀ : k = 0
    · subst k
      have ho := (htrial a ha _ hu).1
      rw [bare_zero D Γ Y none t hF ho, ← (D j).coefficient_zero Γ (Y j) hF t ho]
      exact hraw
    · simp only [bareCoefficient,ite_eq_right hk₀]
      refine ⟨fun m hm => (hm (map_zero _)).elim,map_zero _,?_,map_zero _⟩
      rw [norm_zero,datedBudget]
      positivity

end DatedFlightColumns

end QG.Scalar.Scattering
