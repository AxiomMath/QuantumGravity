import QG.Scalar.Fields.Returns.Laws.Concentration
import QG.Scalar.Fields.Returns.Laws.CoherentPowers

/-! Volume II · Counting law. Remove the outgoing phase in the original field coordinates
and change to the diagonal energy coordinates only at the exit. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {A : Spectrum H} {u : ℕ → H.E} {q : H.E}

/-- Strong convergence in norm and one uniform graph bound above each
requested order imply convergence in the full family of energy graphs. -/
theorem tracks_of_bounds (hA : A.nonnegative) (ht : Tendsto u atTop (𝓝 q))
    (hq : ∀ m : ℕ, q ∈ (A.power m).domain)
    (hb : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop, A.graphBound m (u n) C) :
    tracks A u (fun _ => q) := by
  classical
  intro m δ hδ
  obtain ⟨C, hC⟩ := hb (m + 1)
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  let T := A.power m
  let z (n : ℕ) := if h : u n ∈ T.domain then T ⟨u n, h⟩ else 0
  have hz : ∀ᶠ n in atTop, Graph T (u n) (z n) := by
    filter_upwards [hC] with n hn
    obtain ⟨v,hv,_⟩ := hn
    have h : u n ∈ T.domain := powerDomainAnti hA hlt.le hv.choose
    exact ⟨h, by simp only [z, h, dite_true]⟩
  obtain ⟨y,hy⟩ := graphExists.mp (hq m)
  have hm := fixedPowerLimit hA (Nat.cast_nonneg m) hlt ht hC hz hy
  filter_upwards [hz, Metric.tendsto_nhds.mp hm δ hδ] with n hn h
  rw [dist_eq_norm] at h
  exact ⟨_, graphSub hn hy, h.le⟩

theorem tracks.norm_limit (h : tracks A u (fun _ => q)) : Tendsto u atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h 0 _ (half_pos hε)] with n hn
  obtain ⟨y,hy,hy'⟩ := hn
  rw [Nat.cast_zero, powerZero] at hy
  rw [dist_eq_norm, hy]
  exact hy'.trans_lt (half_lt_self hε)

theorem tracks.bounded (h : tracks A u (fun _ => q)) (j : ℕ)
    (hq : q ∈ (A.power j).domain) :
    ∃ C, ∀ᶠ n in atTop, A.graphBound j (u n) C := by
  obtain ⟨z, hz⟩ := graphExists.mp hq
  refine ⟨1 + ‖z‖, ?_⟩
  filter_upwards [h j 1 one_pos] with n hn
  obtain ⟨v,hv,hv'⟩ := hn
  have hg : Graph (A.power j) (u n - q + q) (v + z) :=
    graphMem.mpr ((A.power j).graph.add_mem (graphMem.mp hv) (graphMem.mp hz))
  rw [sub_add_cancel] at hg
  exact ⟨_, hg, (norm_add_le _ _).trans (by linarith)⟩

/-- Low-energy comparison on fixed columns and a possibly different input
order for each output graph. -/
def lowIdentity (A : Spectrum H) (U : ℝ → Unitary H H) : Prop :=
  (∀ v, Tendsto (fun L => U L v) atTop (𝓝 v)) ∧
    ∀ m : ℕ, ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L in atTop, ∀ v z,
      Graph (A.power k) v z → A.graphBound m (U L v) (C * ‖z‖)

theorem lowIdentity.moving {U : ℝ → Unitary H H} (h : lowIdentity A U)
    (hA : A.nonnegative) (hq : ∀ m : ℕ, q ∈ (A.power m).domain)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hu : tracks A u (fun _ => q)) :
    tracks A (fun n => U (L n) (u n)) (fun _ => q) := by
  apply tracks_of_bounds hA _ hq
  · intro m
    obtain ⟨k,C,hC,hk⟩ := h.2 m
    obtain ⟨B,hB⟩ := hu.bounded k (hq k)
    refine ⟨C * B, ?_⟩
    filter_upwards [hB, hL.eventually hk] with n hn him
    obtain ⟨z,hz,hz'⟩ := hn
    obtain ⟨y,hy,hy'⟩ := him _ _ hz
    exact ⟨_,hy,hy'.trans (mul_le_mul_of_nonneg_left hz' hC)⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hu.norm_limit _ (half_pos hε),
      Metric.tendsto_nhds.mp ((h.1 q).comp hL) _ (half_pos hε)] with n ha hb
    refine (dist_triangle _ (U (L n) q) _).trans_lt ?_
    rw [(U (L n)).isometry.dist_eq]
    exact (add_lt_add ha hb).trans_eq (add_halves ε)

variable {c : Constants} {x : Realized c}

def spectralComparison (x : Realized c) (L : ℝ) : Unitary x.H x.H :=
  ((x.F.scaling L).trans x.energyMap).trans (x.F.scaling L).symm

def outgoingVacuum (w : Field x) (d : History) (L b γ : ℝ) : x.H.E :=
  cis (-γ) • comoving x L (unitaryOp (exitRun w d L b)) x.o

theorem spectralComparison_exit (w : Field x) (d : History) {L : ℝ} (hL : 0 < L) (b γ : ℝ) :
    spectralComparison x L (outgoingVacuum w d L b γ) = spectralExit w d L b γ := by
  rw [outgoingVacuum, map_smul]
  change cis (-γ) • (x.F.scaling L).symm (x.energyMap (x.F.scaling L
    ((x.F.scaling L).symm (exitRun w d L b (x.F.scaling L x.o))))) = _
  rw [scaling_vacuum x hL, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem free_vacuum (x : Realized c) (t : ℝ) : x.F.free t x.o = x.o := by
  let T := freeOrbit x.F c.quantum
  rw [show x.o = x.F.o from x.Q.vacuum, ← T.time, T.stationary]

theorem poisson_of_outgoing (w : Field x) (d : History) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hc : lowIdentity x.F.energy (spectralComparison x))
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) {L b γ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {s : ℝ} (hs : Tendsto (countScale L b) atTop (𝓝 s))
    (ho : ∀ m : ℕ, Outgoing w d r L b γ m x.o) : Poisson w d r L b s := by
  let f (t : ℝ) := S.displacement (t • r) S.vac
  let u (n : ℕ) := outgoingVacuum w d (L n) (b n) (γ n)
  have hf : SmoothFamily x.F.energy f := by
    rw [hF]
    exact smooth_coherent_line c S hr he
  have hq (m : ℕ) : f s ∈ (x.F.energy.power m).domain := by
    obtain ⟨_,_,hg⟩ := hf m
    exact (hg s).choose
  have hv : tracks x.F.energy u (fun n => f (countScale L b n)) := by
    intro m δ hδ
    filter_upwards [ho m δ hδ] with n hn
    have hvac : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
    have hD : x.F.D (countScale L b n • r) (x.F.free (duration d) x.o) =
        f (countScale L b n) := by
      rw [free_vacuum, hvac, hF]
      rfl
    rw [hD] at hn
    exact hn
  have ha := (freeOrbit x.F c.quantum).positive
  apply poisson_of_tracks w d S hF hr hL (γ := γ)
  · intro j _
    obtain ⟨m,hm⟩ := exists_nat_ge j
    exact powerDomainAnti ha hm (hq m)
  · have ht := hc.moving ha hq hL (hv.trans (smooth_tracks hf hs))
    intro m δ hδ
    filter_upwards [ht m δ hδ, hL.eventually (eventually_gt_atTop 0)] with n hn hp
    rw [← spectralComparison_exit w d hp]
    exact hn

end QG.Scalar.Fields
