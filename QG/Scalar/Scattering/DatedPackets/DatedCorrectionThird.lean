import QG.Scalar.Scattering.Trees.Expansion.DatedBareThree
import QG.Scalar.Scattering.Clustering.DatedConversion

/-! The overall effect of the lower product on the nine terms in the
dated marked expansion is little-o of the dilation cube, once the two
conversion readings are applied. -/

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

set_option maxHeartbeats 950000 in
theorem RadialRegistration.Calibrated.correction_third (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar) (M : Ends z)
    (hard : Hard P Q) (hF' : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hsc : ∀ u ∈ F, ScalarPair u) (hten : ∀ v ∈ G, TensorTriple v)
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (hP : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (hQ : ∀ k ∈ Q, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (ht : fastDates a t) (ha' : ∀ l, 0 < a l) (out : Bool)
    (u : ℕ → Sector 2) (v : ℕ → Sector 3) (hu : ∀ l, u l ∈ F) (hv : ∀ l, v l ∈ G)
    (hd : 25 ≤ windows.d) (hs : Scheduled W' j₀ windows)
    (hU : ∀ l, windows.DatedWindow C (ramp c) (profile c) S (clock l))
    (hLimit : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    (hΓ : DatedRotation x S Z Γ)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (i : EndKind 2) (j : EndKind 3)
    {price : ℕ → ℝ} (Y : ∀ l, DatedResidueFamily z 2 (a l*ρ)⁻¹ (price l))
    (Y' : ∀ l, DatedResidueFamily z 3 (a l*ρ)⁻¹ (price l)) :
    let r := fun l => if out then (t l).outgoing else (t l).incoming
    let s := fun l => if out then (t l).incoming else (t l).outgoing
    let U := fun l => bareCoefficient D Γ (Y l) i (r l) (rescalePacket (a l) (u l))
    let V := fun l => bareCoefficient B Γ (Y' l) j (s l) (rescalePacket (a l) (v l))
    let X := fun l => endCoefficient D Γ R M (Y l) i (r l) (rescalePacket (a l) (u l))
    let Z' := fun l => endCoefficient B Γ R M (Y' l) j (s l) (rescalePacket (a l) (v l))
    Tendsto (fun l => (DatedExpansion.correction 3 (X l) (Z' l) - datedThird (U l) (V l)) /
      (a l : ℂ)^3) atTop (𝓝 0) := by
  intro r s U V X Z'
  have hScalar : ∀ u ∈ F, ∀ q s, u q s ≠ 0 →
      ∀ i, if false then s i ≠ sc else s i = sc := by
    intro u hu q s hs
    have hall : allScalar s := by_contra fun hn => hs (hsc _ hu q s hn)
    exact fun i => hall i
  have hTensor : ∀ v ∈ G, ∀ q s, v q s ≠ 0 →
      ∀ i, if true then s i ≠ sc else s i = sc := by
    intro v hv q s hs i
    exact fun hi => hs (hten _ hv q s ⟨i,hi⟩)
  obtain ⟨K,hK,hK'⟩ := bare_bound D i hT white hF hΓ hU hLimit hard.1 hF' hδ hρ hP
    false hScalar (by decide : 2 ≤ 3)
  obtain ⟨H,hH,hH'⟩ := bare_bound B j hT white hF hΓ hU hLimit hard.2.1 hG hδ hρ hQ
    true hTensor (by decide : 3 ≤ 3)
  have hU' : ∀ᶠ l in atTop, ∀ k ≤ 3, DatedHardLayer x S 2 k (a l) K (U l k) :=
    (ht.1.eventually hK').mono fun l h => h (Y l) (r l) _ (hu l)
  have hV' : ∀ᶠ l in atTop, ∀ k ≤ 3, DatedHardLayer x S 3 k (a l) H (V l k) :=
    (ht.1.eventually hH').mono fun l h => h (Y' l) (s l) _ (hv l)
  have eU (l) : U l 0 = p.trial (a l) (u l) :=
    bare_zero D Γ (Y l) i (r l) hF (ordered_rescale c _ (ha' l) _ (hF'.1 _ (hu l)).2.1)
  have eV (l) : V l 0 = p.trial (a l) (v l) :=
    bare_zero B Γ (Y' l) j (s l) hF (ordered_rescale c _ (ha' l) _ (hG.1 _ (hv l)).2.1)
  have hconv (i' : Fin 2 → MarkKind) (j' : Fin 3 → MarkKind) :=
    h.conversion_coefficients ha R hp gain hF M hard hF' hG hsc hten
    hδ hρ hP hQ ht ha' out u v hu hv hd hs hU hLimit hΓ hT white
      (D i') (B j') (fun l => Y l i') (fun l => Y' l j')
  have h₃ : Tendsto (fun l => ⟪datedLower R.low (s l) (V l 0),
      datedLower R.low (r l) (orderedCount S 3 (U l 1))⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
    simp only [eV]
    cases i with
    | none => simp [U,bareCoefficient]
    | some i' => exact (hconv i' (fun _ => .both)).1
  have h₂ : Tendsto (fun l => ⟪datedLower R.low (s l) (orderedCount S 2 (V l 1)),
      datedLower R.low (r l) (U l 0)⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
    simp only [eU]
    cases j with
    | none => simp [V,bareCoefficient]
    | some j' => exact (hconv (fun _ => .both) j').2
  refine (h.lower_third R hp gain hF ht.1 r s hK hH U V hU' hV' h₃ h₂).congr' ?_
  have hsmall := datedBudget_energy ht.1
  filter_upwards [hU',hV',hsmall.eventually_le_const zero_lt_one,
    hsmall.eventually (gt_mem_nhds R.low.shifts.small.1)] with l h₁ h₂ hle hlt
  have hu₀ := (h₁ 0 (by decide)).energy
  have hv₀ := (h₂ 0 (by decide)).energy
  rw [eU] at hu₀
  rw [eV] at hv₀
  dsimp only [X,Z']
  rw [end_lower D Γ (Y l) i (r l) _ M R h ha hle hlt hu₀,
    end_lower B Γ (Y' l) j (s l) _ M R h ha hle hlt hv₀]

end QG.Scalar.Scattering
