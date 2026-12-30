import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBetween
import QG.Scalar.Integration.Experiments.RegisteredMixedTest

/-! Both ordered soft tests on the measured ends. The last slot of
the correction may have any spin. The formation comparison keeps
the prescribed tensor support and the actual two dates. -/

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

set_option maxHeartbeats 1400000 in
theorem RadialRegistration.Calibrated.soft_mixed_limit (h : Calibrated p A f W start)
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
    Tendsto (fun l => (tested M i j (rescalePacket (a l) (u l)) (softPacket (a l) (v l))
      (some (t l)) - tested M none none (rescalePacket (a l) (u l))
        (softPacket (a l) (v l)) (some (t l))) / (a l : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨n,X,Y,hb,hX,herr⟩ := h.soft_mixed_opposite ha L hp gain hF hs hd hZ hT white hm
    hreg hE hfix hard hf hr hR ht u v hu hv hn i j
  let q (l : ℕ) := l+n
  let t₁ := fun l => (t (q l)).incoming
  let t₂ := fun l => (t (q l)).outgoing
  have ht' : fastDates (a ∘ q) (t ∘ q) :=
    ⟨ht.1.comp (tendsto_add_atTop_nat n),ht.2.comp (tendsto_add_atTop_nat n)⟩
  let D := datedGapCut c W j₀ windows.d
  have hstage (b : ℕ) : (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + b)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + b)) : ℝ) ≤
        1 + Real.log (1 + (2 : ℝ) ^ (D.first + b)) := by
    change (3 : ℝ) ≤ (W.stage ((2 : ℝ) ^ (windows.d + b)) : ℝ) ∧
      (W.stage ((2 : ℝ) ^ (windows.d + b)) : ℝ) ≤
        1 + Real.log (1 + (2 : ℝ) ^ (windows.d + b))
    rw [← hs.index b]
    exact windows.stage b
  have between (d : ℕ → ℝ) (hd : ∀ l, |a (q l) * d l| ≤
      max |a (q l) * t₁ l| |a (q l) * t₂ l|) :=
    softMark_between (D := D) (d := d) hF hstage
      L.low.shifts.small.1 hp.half hard hf hr hR ht' hb (u := u ∘ q) (v := v ∘ q)
      (fun l => hu (q l)) (fun l => hv (q l)) (fun l => hn (q l))
      (fun l => X l 1) (fun l => Y l 1) (hX.left 1 3) (hX.right 1 4) hd
  apply (tendsto_add_atTop_iff_nat n).mp
  have hsum := herr.add ((between t₁ fun _ => le_max_left _ _).sub
    (between t₂ fun _ => le_max_right _ _))
  rw [sub_zero,add_zero] at hsum
  refine hsum.congr fun l => ?_
  dsimp only [Function.comp_apply,q,t₁,t₂]
  rw [← sub_div,← add_div,sub_add_cancel]

set_option maxHeartbeats 1600000 in
/-- The ordered hard and mixed output balls, both at independent
fast dates and for the stationary reading, on the same calibration. -/
theorem RadialRegistration.Calibrated.soft_columns {τ : ℝ} (D : SmoothMixedCollision c A τ)
    (h : Calibrated p (adjusted A D.adjustment) f W start)
    (ha : Assigned x f) (L : RadialProduct.Data p (adjusted A D.adjustment) f)
    (hp : LowerClockPrescription L.low)
    (gain : LowerGainOrdinaryRows p (adjusted A D.adjustment)) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hm : OrderedColumns S T M) (hreg : f.regular = Z.trans O) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, O],
      ∀ v, boundedEnergy x E v → finiteCount x 6 v → Y v = v) :
    SoftDatedColumns M ∧ SoftColumns M := by
  have hh : QG.Scalar.Integration.Marked.HardReadings M := by
    intro U V hUV G hG a t ht ε hε
    exact h.soft_marked_hard D ha L hp gain hF hs hd hZ hT white hm hreg hE
      (fun Y hY v hv hc => hfix Y hY v hv (finiteCount_mono (by decide) hc))
      hUV hG ht hε
  have hmixed : QG.Scalar.Integration.Marked.MixedMarkLimit M := by
    intro U V hUV G hG r R hr hR a t ht u v hu hv _ hn i j
    exact h.soft_mixed_limit ha L hp gain hF hs hd hZ hT white hm hreg hE hfix
      hUV hG hr hR.le ht u v hu hv hn i j
  have hdated := QG.Scalar.Integration.Marked.dated_of_mixed M D h ha.1 L hp gain hh hmixed
  exact ⟨hdated,h.soft_of_dated D hdated⟩

end QG.Scalar.Scattering
