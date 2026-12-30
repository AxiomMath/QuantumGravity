import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkMixedWords
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkAfter
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkRaised

/-! The physical mixed row reduced to two explicit active integrals.
The free dates, ordered test ball, occupation cuts and both walks
are retained on the same tail. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {M : Ends z} {S : Sectors x.H}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {a : ℕ → ℝ} {r R : ℝ}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z O : Unitary x.H x.H} {T : Op x.H} {j₀ : ℕ}

set_option maxHeartbeats 1650000 in
/-- On the physical ordered test ball only the raising before both
outgoing cubics and the raising between opposite ends remain. -/
theorem RadialRegistration.Calibrated.soft_mixed_reduction (h : Calibrated p A f W start)
    (ha : Assigned x f) (L : RadialProduct.Data p A f) (hp : LowerClockPrescription L.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hm : OrderedColumns S T M) (hreg : f.regular = Z.trans O) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, O],
      ∀ v, boundedEnergy x E v → finiteCount x 6 v → Y v = v)
    (hard : Hard P Q) (hf : SmoothPackets c F P) (hr : 0 < r) (hR : r ≤ R)
    {t : ℕ → Dates} (ht : fastDates a t)
    (u : ℕ → Sector 2) (v : ℕ → Sector 3) (hu : ∀ l, u l ∈ F)
    (hv : ∀ l, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v l))
    (hn : ∀ l, normSector (cartesian c (v l)) ≤ 1) (i : EndKind 2) (j : EndKind 3) :
    ∃ n : ℕ, ∃ X Y : ℕ → ℕ → x.H.E,
      let b := fun l => a (l+n)
      let t₁ := fun l => (t (l+n)).incoming
      let t₂ := fun l => (t (l+n)).outgoing
      let U := fun l => rescalePacket (b l) (u (l+n))
      let V := fun l => softPacket (b l) (v (l+n))
      let Z' l d := softMarkRaised x (c.mass * L.M.B) d 1 (X l 1) (Y l 1) +
        softMarkRaised x (c.mass * L.M.B) d 0 (p.inject 2 (U l)) (Y l 2)
      (∀ l, 0 < b l) ∧
      SoftMarkFlights p S (datedGapCut c W j₀ windows.d) b t₁ t₂ U V X Y ∧
      Tendsto (fun l => (tested M i j (U l) (V l) (some (t (l+n))) -
        tested M none none (U l) (V l) (some (t (l+n))) - (Z' l (t₁ l) - Z' l (t₂ l))) /
          (b l : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨n,X,Y,hb,hX,herr⟩ := h.soft_mixed_words ha L hp gain hF hs hd hZ hT white hm
    hreg hE hfix hard hf hr ht.1 t u v hu hv hn i j
  refine ⟨n,X,Y,hb,hX,?_⟩
  let q (l : ℕ) := l+n
  let t₁ := fun l => (t (q l)).incoming
  let t₂ := fun l => (t (q l)).outgoing
  have ht' : fastDates (a ∘ q) (t ∘ q) :=
    ⟨ht.1.comp (tendsto_add_atTop_nat n),ht.2.comp (tendsto_add_atTop_nat n)⟩
  have hafter := softMark_after (datedGapCut c W j₀ windows.d) p hF L.low.shifts.small.1 hp.half
    hard hf hr hR ht' hb (u := u ∘ q) (v := v ∘ q) (fun l => hu (q l)) (fun l => hv (q l))
    (fun l => hn (q l)) (fun l => X l 2) (hX.left 2)
  have he := hX.entries hF L.low.shifts.small.1 hp.half ht'.1
    (fun l => ordered_rescale c _ (hb l) _ (hf.1 _ (hu (q l))).2.1)
  have hsum := herr.add ((hafter t₁).sub (hafter t₂))
  rw [sub_zero,add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [he] with l hl
  rw [hl (t₁ l),hl (t₂ l)]
  dsimp only [Function.comp_apply,q,t₁,t₂]
  rw [← sub_div,← add_div]
  congr 1
  abel

end QG.Scalar.Scattering
