import QG.Scalar.Scattering.DatedPackets.DatedCorrectionThird

/-! Application to the fixed-mark sequential criterion. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H}
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    {δ ρ : ℝ} {a : ℕ → ℝ} {t : ℕ → Dates}

open Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {windows : SplittingWindows N c}
    {W' : RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {T : Op x.H}
    {clock : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

open DatedFlightColumns

/-- The unshifted part at total weight three, tested with both date
assignments. No uniform price for the choice of representatives is needed. -/
def DatedThirdLimit (z : Residues p f w)
    (U : ∀ {L r : ℝ}, DatedResidueFamily z 2 L r → EndKind 2 → ℝ → Sector 2 → ℕ → x.H.E)
    (V : ∀ {L r : ℝ}, DatedResidueFamily z 3 L r → EndKind 3 → ℝ → Sector 3 → ℕ → x.H.E) : Prop :=
  ∀ P Q, Hard P Q → ∀ F G, SmoothPackets c F P → SmoothPackets c G Q →
  (∀ u ∈ F, ScalarPair u) → (∀ v ∈ G, TensorTriple v) →
  ∀ δ ρ : ℝ, 0 < δ → 0 < ρ →
  (∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ)) →
  (∀ k ∈ Q, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ)) →
  ∀ a t, fastDates a t → (∀ l, 0 < a l) → ∀ out : Bool,
  ∀ (u : ℕ → Sector 2) (v : ℕ → Sector 3), (∀ l, u l ∈ F) → (∀ l, v l ∈ G) →
  ∀ (i : EndKind 2) (j : EndKind 3) (price : ℕ → ℝ)
    (Y : ∀ l, DatedResidueFamily z 2 (a l*ρ)⁻¹ (price l))
    (Y' : ∀ l, DatedResidueFamily z 3 (a l*ρ)⁻¹ (price l)),
    let r := fun l => if out then (t l).outgoing else (t l).incoming
    let s := fun l => if out then (t l).incoming else (t l).outgoing
    let X := fun l => U (Y l) i (r l) (rescalePacket (a l) (u l))
    let Z' := fun l => V (Y' l) j (s l) (rescalePacket (a l) (v l))
    Tendsto (fun l => datedThird (X l) (Z' l) / (a l : ℂ)^3) atTop (𝓝 0)

theorem DatedFiveLimit.of_bare (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar) (M : Ends z)
    (hd : 25 ≤ windows.d) (hs : Scheduled W' j₀ windows)
    (hU : ∀ l, windows.DatedWindow C (ramp c) (profile c) S (clock l))
    (hLimit : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    (hΓ : DatedRotation x S Z Γ)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (hlim : DatedThirdLimit z (bareCoefficient D Γ) (bareCoefficient B Γ)) :
    DatedFiveLimit D B Γ R M := by
  intro P Q hard F G hF' hG hsc hten δ ρ η hδ hρ _ hP hQ a t ht ha' out u v hu hv i j L r Y Y'
  have he := h.correction_third ha R hp gain hF M hard hF' hG hsc hten
    hδ hρ hP hQ ht ha' out u v hu hv hd hs hU hLimit hΓ hT white D B i j Y Y'
  have hb := hlim P Q hard F G hF' hG hsc hten δ ρ hδ hρ hP hQ a t ht ha' out u v hu hv i j r Y Y'
  have hsum := he.add hb
  rw [add_zero] at hsum
  exact hsum.congr fun _ => by rw [← add_div,sub_add_cancel]

end QG.Scalar.Scattering
