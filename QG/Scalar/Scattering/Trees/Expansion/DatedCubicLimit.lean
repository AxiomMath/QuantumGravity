import QG.Scalar.Scattering.DatedPackets.DatedResidueThird
import QG.Scalar.Scattering.DatedPackets.DatedThirdLimit

/-! The two signed fast readings require only three cubic operations in
total, with the forward residue cancelling on every incident label. -/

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

theorem DatedFiveLimit.of_cubic (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar) (M : Ends z)
    (hd : 25 ≤ windows.d) (hs : Scheduled W' j₀ windows)
    (hU : ∀ l, windows.DatedWindow C (ramp c) (profile c) S (clock l))
    (hLimit : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    (hΓ : DatedRotation x S Z Γ)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S white)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S white j g))
    (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (hlim : DatedThirdLimit z (cubicEnd D Γ) (cubicEnd B Γ)) :
    DatedFiveLimit D B Γ R M := by
  apply DatedFiveLimit.of_bare h ha R hp gain hF M hd hs hU hLimit hΓ hT white D B
  intro P Q hard F G hF' hG hsc hten δ ρ hδ hρ hP hQ a t ht ha' out u v hu hv i j price Y Y' r s
  have hthird := hlim P Q hard F G hF' hG hsc hten δ ρ hδ hρ hP hQ a t ht ha' out u v hu hv
    i j price Y Y'
  obtain ⟨E,hE,H,hH⟩ := datedGap_sum p hs hF hU hLimit hΓ 1
  refine hthird.congr' ?_
  filter_upwards [(tendsto_inv_nhdsGT_zero.comp ht.1).eventually
    (hH.active p hE hd hs hF hU hLimit hT white hδ hρ)] with l hl
  have he := hl.third_eq hH le_rfl hF hx ha hvac D B (Y l) (Y' l) i j (r l) (s l)
    (hF'.1 _ (hu l)).2.1 (hG.1 _ (hv l)).2.1 (hsc _ (hu l)) (hten _ (hv l)) hδ hρ
    (datedBand_smooth hard.1 hF' hδ hP (hu l)) (datedBand_smooth hard.2.1 hG hδ hQ (hv l))
  exact congrArg (· / (a l : ℂ)^3) he.symm

end QG.Scalar.Scattering
