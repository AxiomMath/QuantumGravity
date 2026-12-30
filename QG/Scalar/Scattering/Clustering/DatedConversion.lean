import QG.Scalar.Scattering.Clustering.DatedConversionSharp

/-! The conversion terms in the two physical marked amplitudes. The
chronological spectrum supplies the two divided rows, including the sign
of the merge, at the original packet scale. -/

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
    {i : Fin 2 → MarkKind} {j : Fin 3 → MarkKind}

open Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {windows : SplittingWindows N c}
    {W' : RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {T : Op x.H}
    {clock : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

/-- One limit for each physical occupation that can convert. There is no
lower bound on the rate of escape of the scaled dates. -/
theorem RadialRegistration.Calibrated.conversion_coefficients (h : Calibrated p A f W start)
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
    (D : DatedFlightColumns z S T i) (B : DatedFlightColumns z S T j)
    {price : ℕ → ℝ} (Y : ∀ l, DatedResidueMaps z i (a l*ρ)⁻¹ (price l))
    (Y' : ∀ l, DatedResidueMaps z j (a l*ρ)⁻¹ (price l)) :
    let r := fun l => if out then (t l).outgoing else (t l).incoming
    let s := fun l => if out then (t l).incoming else (t l).outgoing
    let U := fun l => D.coefficient Γ (Y l) (r l) (rescalePacket (a l) (u l)) 1
    let V := fun l => B.coefficient Γ (Y' l) (s l) (rescalePacket (a l) (v l)) 1
    Tendsto (fun l => ⟪datedLower R.low (s l) (p.trial (a l) (v l)),
      datedLower R.low (r l) (orderedCount S 3 (U l))⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) ∧
    Tendsto (fun l => ⟪datedLower R.low (s l) (orderedCount S 2 (V l)),
      datedLower R.low (r l) (p.trial (a l) (u l))⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
  intro r s U V
  obtain ⟨E,hE,H,hH⟩ := datedGap_sum p hs hF hU hLimit hΓ 1
  have hactive := (tendsto_inv_nhdsGT_zero.comp ht.1).eventually
    (hH.active p hE hd hs hF hU hLimit hT white hδ hρ)
  obtain ⟨K,hK,hbound⟩ := D.hard_budget hT white hF hΓ (by decide : 2 ≤ 3)
    hard.1 hF' hδ hρ hP
  refine h.conversion_sharp ha R hp gain hF M hard hF' hG hsc hten
    hδ hρ hP hQ ht ha' out u v hu hv (i := i) (j := j)
    (cut := (lateShear c).cut) (D := datedGapCut c W' j₀ windows.d) U V ?_ hK ?_
  · obtain ⟨E',_,_,_,htrial⟩ := fastTrial_window p hard hF' hG
    have he : Tendsto (fun l => a l * E') atTop (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_iff.mp ht.1).1.mul_const E'
    filter_upwards [hactive,he.eventually (ge_mem_nhds hE)] with l hl hsmall
    have hw := htrial (a l) (ha' l) _ (hu l) _ (hv l)
    exact ⟨hl.scalar_packet hH le_rfl hF D (Y l) (r l) (hF'.1 _ (hu l)).2.1
      (hsc _ (hu l)) (datedBand_smooth hard.1 hF' hδ hP (hu l))
      (boundedEnergy_mono hsmall hw.1),
      hl.tensor_packet hH le_rfl hF B (Y' l) (s l) (hG.1 _ (hv l)).2.1
        (hten _ (hv l)) hδ hρ (datedBand_smooth hard.2.1 hG hδ hQ (hv l))
        (boundedEnergy_mono hsmall hw.2.1)⟩
  · filter_upwards [ht.1.eventually hbound] with l hl
    simpa only [pow_one] using (hl (Y l) (r l) _ (hu l) 1 (by decide)).2

end QG.Scalar.Scattering
