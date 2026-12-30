import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkWords
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDecay
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkUniform
import QG.Scalar.Scattering.SoftLimits.Packets.SoftUnmarkedEnds

/-! The hard component of the physical soft experiment, throughout
the supported ordered unit ball and at all the required dates. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {M : Ends z} {S : Sectors x.H}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {a : ℕ → ℝ}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z O : Unitary x.H x.H} {T : Op x.H} {j₀ : ℕ}

namespace RadialRegistration.Calibrated

theorem soft_pair_limit (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hm : OrderedColumns S T M) (hreg : f.regular = Z.trans O) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, O],
      ∀ v, boundedEnergy x E v → finiteCount x 4 v → Y v = v)
    (hard : Hard P Q) (hf : SmoothPackets c F P)
    {t : ℕ → Dates} (ht : fastDates a t)
    (u v : ℕ → Sector 2) (hu : ∀ l, u l ∈ F) (hv : ∀ l, supported Q (v l))
    (hn : ∀ l, normSector (cartesian c (v l)) ≤ 1) (i j : EndKind 2) :
    Tendsto (fun l => (tested M i j (rescalePacket (a l) (u l))
      (rescalePacket (a l) (v l)) (some (t l)) - tested M none none
        (rescalePacket (a l) (u l)) (rescalePacket (a l) (v l)) (some (t l))) /
          (a l : ℂ)^2) atTop (𝓝 0) := by
  obtain ⟨n,X,Y,hb,hX,hY,herr⟩ := h.soft_pair_words ha R hp gain hF hs hd hZ hT white hm
    hreg hE hfix hard hf ht.1 t u v hu hv hn i j
  let q (l : ℕ) := l+n
  have ht' : fastDates (a ∘ q) (t ∘ q) :=
    ⟨ht.1.comp (tendsto_add_atTop_nat n),ht.2.comp (tendsto_add_atTop_nat n)⟩
  have hzero := softMark_second (datedGapCut c W j₀ windows.d) hF hard hf ht' hb
    (u := u ∘ q) (v := v ∘ q) (fun l => hu (q l)) (fun l => hv (q l)) (fun l => hn (q l))
    X Y hX hY
  apply (tendsto_add_atTop_iff_nat n).mp
  have hsum := herr.add hzero
  rw [add_zero] at hsum
  refine hsum.congr fun l => ?_
  dsimp only [Function.comp_apply,q]
  rw [← add_div,sub_add_cancel]

/-- First conjunct of SoftColumns, with the same arbitrary marked
ends, the exact coefficient and every ordered test in the ball. -/
theorem soft_marked_hard {τ : ℝ} (D : SmoothMixedCollision c A τ)
    (h : Calibrated p (adjusted A D.adjustment) f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p (adjusted A D.adjustment) f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p (adjusted A D.adjustment)) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hm : OrderedColumns S T M) (hreg : f.regular = Z.trans O) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, O],
      ∀ v, boundedEnergy x E v → finiteCount x 4 v → Y v = v)
    (hard : Hard P Q) (hf : SmoothPackets c F P)
    {t : ℕ → Dates} (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ d ∈ [none,some (t n)],
      ∀ v, supported Q v → normSector (cartesian c v) ≤ 1 →
        ∀ i j, hardError M i j u v (a n) d < ε * a n ^ 2 := by
  let G := {v : Sector 2 | supported Q v ∧ normSector (cartesian c v) ≤ 1}
  have hmarked := softMark_uniform M F G (fun n => rescalePacket (a n))
    (fun n => rescalePacket (a n)) t (a := a) (ht.1.eventually self_mem_nhdsWithin)
    (fun u v hu hv => h.soft_pair_limit ha R hp gain hF hs hd hZ hT white hm hreg hE hfix
      hard hf ht u v hu (fun l => (hv l).1) (fun l => (hv l).2)) (half_pos hε)
  obtain ⟨_,_,_,hres,_⟩ := D.installation p
  have hstat := h.core.soft_hard_undated h.generator hres D.solution.chargePrice M hard hf
    ht.1 ε hε
  have hfree := h.soft_formed D ha.1 R hp gain M hard hf zero_lt_one
    (by norm_num : (1 : ℝ) < 2) ht (half_pos hε)
  filter_upwards [hmarked,hstat,hfree] with n hmark h₀ h₁ u hu d hd' v hv hn i j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl | rfl
  · exact h₀ u hu v hv hn i j
  · have hsum := add_lt_add (hmark u hu v ⟨hv,hn⟩ i j) ((h₁ u hu).1 v hv hn)
    rw [← add_mul,add_halves] at hsum
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt hsum

end RadialRegistration.Calibrated
end QG.Scalar.Scattering
