import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCorrection
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkWalk

/-! Physical hard-pair difference as two cubic walks, with a remainder
of smaller order than the square of the scale. No restrictions on
the dates enter the reduction. -/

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
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {a : ℕ → ℝ}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z O : Unitary x.H x.H} {T : Op x.H} {j₀ : ℕ}

set_option maxHeartbeats 1350000 in
/-- On an entire tail the actual difference has just the two-vertex
words at leading order. Each side has its own marked end, frequency
prefix and free date. -/
theorem RadialRegistration.Calibrated.soft_pair_words (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hm : OrderedColumns S T M) (hreg : f.regular = Z.trans O) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, O],
      ∀ v, boundedEnergy x E v → finiteCount x 4 v → Y v = v)
    (hard : Hard P Q) (hf : SmoothPackets c F P)
    (ha₀ : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → Dates)
    (u v : ℕ → Sector 2) (hu : ∀ l, u l ∈ F) (hv : ∀ l, supported Q (v l))
    (hn : ∀ l, normSector (cartesian c (v l)) ≤ 1) (i j : EndKind 2) :
    ∃ n : ℕ, ∃ X Y : ℕ → ℕ → x.H.E,
      let b := fun l => a (l+n)
      let r := fun l => (t (l+n)).incoming
      let s := fun l => (t (l+n)).outgoing
      let U := fun l => rescalePacket (b l) (u (l+n))
      let V := fun l => rescalePacket (b l) (v (l+n))
      let G := datedGapCut c W j₀ windows.d
      (∀ l, 0 < b l) ∧
      (∀ k m, FastTreeWalk c G (fun l (_ : Unit) => labTimedSector (r l) (cartesian c (U l))) k
        (fun l _ => S.wave m (x.F.free (r l) (X l k)))) ∧
      (∀ k m, FastTreeWalk c G (fun l (_ : Unit) => labTimedSector (s l) (cartesian c (V l))) k
        (fun l _ => S.wave m (x.F.free (s l) (Y l k)))) ∧
      Tendsto (fun l => (tested M i j (U l) (V l) (some (t (l+n))) -
        tested M none none (U l) (V l) (some (t (l+n))) - datedSecond (X l) (Y l)) /
          (b l : ℂ)^2) atTop (𝓝 0) := by
  obtain ⟨Γ,hΓ,hW⟩ := SplittingWindows.Rotation.dated
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hF hd hZ
  choose clock hU hl using hW
  let D := fun l : Fin 2 → MarkKind => Classical.choice (datedFlight_columns z S T hF l)
  obtain ⟨δ,hδ,ρ,hρ,hP,hQ⟩ := fastCubic_annulus c hard
  obtain ⟨B,hB,hbound⟩ := smoothPackets_cartesian_norm_le hard.1 (mul_pos c.quantum hδ)
    (fun k hk l => (hP k hk l).1) hf
  obtain ⟨η,_,hpair⟩ := test_pair D D hm hT white hF hΓ R ha h hreg le_rfl le_rfl hE hfix
  obtain ⟨n,hN⟩ := eventually_atTop.mp (ha₀.eventually (eventually_mem_nhdsWithin.and
    (hpair hρ hB zero_le_one zero_lt_one)))
  let q (l : ℕ) := l+n
  let b := a ∘ q
  let r := fun l => (t (q l)).incoming
  let s := fun l => (t (q l)).outgoing
  let U := fun l => rescalePacket (b l) (u (q l))
  let V := fun l => rescalePacket (b l) (v (q l))
  have hb : Tendsto b atTop (𝓝[>] 0) := ha₀.comp (tendsto_add_atTop_nat n)
  have hb' (l) : 0 < b l := (hN (q l) (Nat.le_add_left n l)).1
  let Z' := fun l => Classical.choice (hN (q l) (Nat.le_add_left n l)).2.1
  have h₁ (l) := softMark_annulus hard.1 hδ hP (hb' l) (hf.1 _ (hu (q l))).1
  have h₂ (l) := softMark_annulus hard.2.1 hδ hQ (hb' l) (hv (q l))
  obtain ⟨X,hX,hX'⟩ := annular_walk D i hT white hF hs hd hΓ hU hl 2 hρ hb Z' r U
    (fun l => (h₁ l).1) (.of_forall fun l => ⟨_,mul_pos (hb' l) hδ,(h₁ l).2⟩)
  obtain ⟨Y,hY,hY'⟩ := annular_walk D j hT white hF hs hd hΓ hU hl 2 hρ hb Z' s V
    (fun l => (h₂ l).1) (.of_forall fun l => ⟨_,mul_pos (hb' l) hδ,(h₂ l).2⟩)
  refine ⟨n,X,Y,hb',hX,hY,?_⟩
  let A' l := tested M i j (U l) (V l) (some (t (q l))) -
    tested M none none (U l) (V l) (some (t (q l)))
  let K l := DatedExpansion.correction 2 (endCoefficient D Γ R M (Z' l) i (r l) (U l))
    (endCoefficient D Γ R M (Z' l) j (s l) (V l))
  have hk : Tendsto (fun l => (A' l - K l) / (b l : ℂ)^2) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb.eventually (hpair hρ hB zero_le_one hε)] with l hpair'
    rw [dist_zero_right,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hb' l).le,
      div_lt_iff₀ (sq_pos_of_pos (hb' l))]
    exact hpair'.2.2 (Z' l) (Z' l) (t (q l)) (U l) (V l)
      (softMark_test hard.1 hδ hP (hb' l) (hf.1 _ (hu (q l))).1 (hbound _ (hu (q l))))
      (softMark_test hard.2.1 hδ hQ (hb' l) (hv (q l)) (hn (q l))) i j
  have hsum := hk.add (h.correction_second ha R hp gain hF M hard hf hδ hρ hP hQ hb hb'
    r s (u ∘ q) (v ∘ q) (fun l => hu (q l)) (fun l => hv (q l)) (fun l => hn (q l))
    hU hl hΓ hT white D i j Z')
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hX',hY'] with l hx hy
  change (A' l - K l) / (b l : ℂ)^2 +
    (K l - datedSecond (cubicEnd D Γ (Z' l) i (r l) (U l))
      (cubicEnd D Γ (Z' l) j (s l) (V l))) / (b l : ℂ)^2 =
    (A' l - datedSecond (X l) (Y l)) / (b l : ℂ)^2
  rw [← add_div,sub_add_sub_cancel,datedSecond,datedSecond,
    hx 0 (by decide),hx 1 (by decide),hx 2 le_rfl,hy 0 (by decide),hy 1 (by decide),hy 2 le_rfl]

end QG.Scalar.Scattering
