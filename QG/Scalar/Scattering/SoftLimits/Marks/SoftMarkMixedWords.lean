import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkComparison

/-! The actual ordered mixed experiment through degree three at two
independent free dates. Use one common spectral prefix on both ends. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting RadialRegistration
open DatedFlightColumns
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {M : Ends z} {S : Sectors x.H}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {a : ℕ → ℝ} {r R : ℝ}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z O : Unitary x.H x.H} {T : Op x.H} {j₀ : ℕ}

set_option maxHeartbeats 1650000 in
/-- After division by a³ the difference of the two experiments is
the signed sum of the three possible positions of one raising. -/
theorem RadialRegistration.Calibrated.soft_mixed_words (h : Calibrated p A f W start)
    (ha : Assigned x f) (L : RadialProduct.Data p A f) (hp : LowerClockPrescription L.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hm : OrderedColumns S T M) (hreg : f.regular = Z.trans O) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, O],
      ∀ v, boundedEnergy x E v → finiteCount x 6 v → Y v = v)
    (hard : Hard P Q) (hf : SmoothPackets c F P) (hr : 0 < r)
    (ha₀ : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → Dates)
    (u : ℕ → Sector 2) (v : ℕ → Sector 3) (hu : ∀ l, u l ∈ F)
    (hv : ∀ l, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v l))
    (hn : ∀ l, normSector (cartesian c (v l)) ≤ 1) (i : EndKind 2) (j : EndKind 3) :
    ∃ n : ℕ, ∃ X Y : ℕ → ℕ → x.H.E,
      let b := fun l => a (l+n)
      let t₁ := fun l => (t (l+n)).incoming
      let t₂ := fun l => (t (l+n)).outgoing
      let U := fun l => rescalePacket (b l) (u (l+n))
      let V := fun l => softPacket (b l) (v (l+n))
      let J := delayFreeConjugate x (hardShiftGatedRaising L.low.shifts.small.1 hp.half)
      let Z' l d := softMarkShifted p (J d) (U l) (V l) (X l) (Y l)
      (∀ l, 0 < b l) ∧
      SoftMarkFlights p S (datedGapCut c W j₀ windows.d) b t₁ t₂ U V X Y ∧
      Tendsto (fun l => (tested M i j (U l) (V l) (some (t (l+n))) -
        tested M none none (U l) (V l) (some (t (l+n))) - (Z' l (t₁ l) - Z' l (t₂ l))) /
          (b l : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨Γ,hΓ,hW⟩ := SplittingWindows.Rotation.dated
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hF hd hZ
  choose clock hU hl using hW
  let D := fun l : Fin 2 → MarkKind => Classical.choice (datedFlight_columns z S T hF l)
  let D' := fun l : Fin 3 → MarkKind => Classical.choice (datedFlight_columns z S T hF l)
  obtain ⟨δ,hδ,ρ₁,hρ₁,h₁,_⟩ := fastCubic_annulus c hard
  obtain ⟨ρ₂,_,h₂⟩ := softMark_mixed_band (R := R) c hard hr
  let ρ := max ρ₁ ρ₂
  have hρ : 0 < ρ := hρ₁.trans_le (le_max_left _ _)
  have hP (k) (hk : k ∈ P) (l) : ‖k l‖ ∈ Icc (c.hbar*δ) (c.hbar*ρ) :=
    ⟨(h₁ k hk l).1,(h₁ k hk l).2.trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) c.quantum.le)⟩
  obtain ⟨B,hB,hbound⟩ := smoothPackets_cartesian_norm_le hard.1 (mul_pos c.quantum hδ)
    (fun k hk l => (hP k hk l).1) hf
  obtain ⟨η,_,hpair⟩ := test_pair D D' hm hT white hF hΓ L ha h hreg
    (by decide : 2 ≤ 3) le_rfl hE hfix
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨n,hN⟩ := eventually_atTop.mp (ha₀.eventually (eventually_mem_nhdsWithin.and
    (h₂.and (hpair hρ hB htwo zero_lt_one))))
  let q (l : ℕ) := l+n
  let b := a ∘ q
  let t₁ := fun l => (t (q l)).incoming
  let t₂ := fun l => (t (q l)).outgoing
  let U := fun l => rescalePacket (b l) (u (q l))
  let V := fun l => softPacket (b l) (v (q l))
  have hb : Tendsto b atTop (𝓝[>] 0) := ha₀.comp (tendsto_add_atTop_nat n)
  have ht (l) := hN (q l) (Nat.le_add_left n l)
  have hb' (l) : 0 < b l := (ht l).1
  let Y := fun l => Classical.choice (ht l).2.2.1
  let Y' := fun l => Classical.choice (ht l).2.2.2.1
  have hV (l) := (ht l).2.1.2.2 _ (hv (q l)) (hn (q l))
  have hband (l) (k : Shell 3) (hk : c.hbar • k ∈ softMarkBand Q r R (b l)) :
      (∀ i, ‖k i‖ ∈ Icc ((b l)^7) (b l*ρ)) ∧ ‖k 2‖ ≤ (b l)^5 := by
    obtain ⟨hcap,hsoft⟩ := (ht l).2.1.2.1 k hk
    exact ⟨fun i => ⟨(hcap i).1,(hcap i).2.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (hb' l).le)⟩,hsoft⟩
  have htest (l) : DatedTest c (b l*ρ) 2 (V l) := by
    refine ⟨(hV l).2.1.1,(hV l).2.2,?_⟩
    filter_upwards [(hV l).2.1.2] with k hk hne i'
    exact ((hband l k (not_imp_comm.mp hk hne)).1 i').2
  obtain ⟨X,X',hX,hcor⟩ := h.correction_mixed ha L hp gain hF M hard hr hδ hρ hP hb hb'
    t₁ t₂ (u ∘ q) (fun l => (hf.1 _ (hu (q l))).1) hB (fun l => hbound _ (hu (q l))) V
    (fun l => (ht l).2.1.1) hband (fun l => (hV l).1) (fun l => (hV l).2.1)
    (fun l => (hV l).2.2) hs hd hU hl hΓ hT white D D' i j Y Y'
  refine ⟨n,X,X',hb',hX,?_⟩
  let A' l := tested M i j (U l) (V l) (some (t (q l))) -
    tested M none none (U l) (V l) (some (t (q l)))
  let K l := DatedExpansion.correction 3 (endCoefficient D Γ L M (Y l) i (t₁ l) (U l))
    (endCoefficient D' Γ L M (Y' l) j (t₂ l) (V l))
  have hk : Tendsto (fun l => (A' l - K l) / (b l : ℂ)^3) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb.eventually (hpair hρ hB htwo hε)] with l hpair'
    rw [dist_zero_right,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hb' l).le,
      div_lt_iff₀ (pow_pos (hb' l) 3)]
    exact hpair'.2.2 (Y l) (Y' l) (t (q l)) (U l) (V l)
      (softMark_test hard.1 hδ hP (hb' l) (hf.1 _ (hu (q l))).1 (hbound _ (hu (q l))))
      (htest l) i j
  have hsum := hk.add hcor
  rw [add_zero] at hsum
  refine hsum.congr fun l => ?_
  dsimp only [A',K,U,V,t₁,t₂,b,q,Function.comp_apply]
  rw [← add_div,sub_add_sub_cancel]

end QG.Scalar.Scattering
