import QG.Scalar.Scattering.SoftLimits.Packets.SoftFixedBand
import QG.Scalar.Scattering.Radial.SoftAngularCompact

/-! Compactness of the output on a single marked angular band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.ActiveBands

open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

/-- On a fixed outgoing band, every sequence of smooth inputs and positive
scales tending to zero has a subsequence converging in Cartesian sector norm. -/
theorem softFixed_compact (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    (d : Data) (o : Bool) (n : ℕ) {U V : Set (Shell 2)} (hU : IsCompact U)
    (hV : IsCompact V) (hfuture : ∀ y ∈ V, total y ∈ futureCone)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    {u : ℕ → Sector 2} (hu : ∀ m, u m ∈ F) :
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    let f m := Q.indicator (softAngularImage
      (softScaledBlock (weightedMark A c o (d.angular n)) (a m)) (a m) (symmetrize (u m)))
    ∃ (s : ℕ → ℕ) (g : Sector 3), StrictMono s ∧
      (∀ j, MemLp (fun k => cartesian c g k j) 2 volume) ∧
      (∀ᶠ m in atTop, ∀ j, MemLp (fun k => cartesian c (f (s m)) k j) 2 volume) ∧
      Tendsto (fun m => normSector (cartesian c (f (s m) - g))) atTop (𝓝 0) := by
  intro Q f
  obtain ⟨hQ, ⟨δ, hδ, hleg⟩, hcone, _⟩ :=
    softBand_data (R := R) (softHard_empty hV hfuture) hr
  have hP : IsCompact (permutedShellSet U) := compact_permutedShellSet hU
  obtain ⟨C, hC, hD, hB⟩ := softFixedBand_bound A c hA d o n hP hV hfuture hr hR
  obtain ⟨s, v, M, hs, hM, hInputs, hv, hmove⟩ := softAngular_subseq hU hF hu
  let b (m : ℕ) := a (s m)
  let B (m : ℕ) := softScaledBlock (weightedMark A c o (d.angular n)) (b m)
  let D := softFixedBandResidue c d o n
  let G := softAngularImage D 0 v
  let w (m : ℕ) := softAngularImage (B m) (b m) (symmetrize (u (s m)))
  have hb : Tendsto b atTop (𝓝[>] 0) := ha.comp hs.tendsto_atTop
  obtain ⟨hMem, hLim⟩ := softAngular_norm (c := c) (B := B) hP.isClosed hQ hδ hleg
    (fun k hk => (hcone k hk).1) hb hC hM (hb.eventually hB) hD hInputs (fun _ => hv)
    (fun hp i => hmove hp i) (by
      filter_upwards [ae_restrict_mem hQ.measurableSet, ae_restrict_of_ae softShellAlignment]
        with k hk hgap
      obtain ⟨hFuture, hLast⟩ := hcone k hk
      filter_upwards [hgap hFuture hLast] with θ hg _ i j
      exact (softFixedBand_limit (c := c) hA d o n hFuture hLast hg i j).comp hb)
  have hMeas (j : Spins 3) : Measurable (fun k => G k j) :=
    (softAngularSum_measurable hD.1 hv.1 0 j).stronglyMeasurable.integral_prod_right'.measurable
  let L : ℝ := (Fintype.card (Spins 2) : ℝ) * (C * M) * phaseTwo.real univ
  have hL : 0 ≤ L := mul_nonneg (by positivity) measureReal_nonneg
  have hBound (k : Shell 3) (hk : k ∈ Q) (j : Spins 3) : ‖G k j‖ ≤ L :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (hD.sum_le hC hv hk j))
  obtain ⟨_, hG⟩ := (softBand_norm c hQ hδ hleg (w := fun _ => G)
    (Eventually.of_forall fun _ => hMeas) hL (Eventually.of_forall fun _ => hBound)).1.exists
  have hEq (m : ℕ) : Q.indicator (w m - G) = f (s m) - Q.indicator G := by
    change Q.indicator (w m - G) = Q.indicator (w m) - Q.indicator G
    funext k
    by_cases hk : k ∈ Q <;> simp [hk]
  change ∀ᶠ m in atTop, ∀ j,
    MemLp (fun k => cartesian c (Q.indicator (w m - G)) k j) 2 volume at hMem
  change Tendsto (fun m => normSector (cartesian c (Q.indicator (w m - G)))) atTop (𝓝 0) at hLim
  simp only [hEq] at hMem hLim
  refine ⟨s, Q.indicator G, hs, hG, ?_, hLim⟩
  filter_upwards [hMem] with m hm j
  have hAdd : (fun k => cartesian c (f (s m) - Q.indicator G) k j) +
      (fun k => cartesian c (Q.indicator G) k j) = (fun k => cartesian c (f (s m)) k j) := by
    funext k
    simp only [Pi.add_apply, cartesian, Pi.sub_apply, sub_div, sub_add_cancel]
  exact hAdd ▸ (hm j).add (hG j)

end QG.Scalar.Scattering
