import QG.Scalar.Fields.Returns.Laws.ChargeGraph
import QG.Boson.SmoothFamily

/-! From comoving spectral columns to uniform Borel readings, including
the atom at zero and any real polynomial weight. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants} {x : Realized c}
  {A : Spectrum H} {u v z : ℕ → H.E}

/-- Convergence to a possibly moving column, in all integer energy graphs. -/
def tracks (A : Spectrum H) (u v : ℕ → H.E) : Prop :=
  ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, A.graphBound m (u n - v n) δ

theorem tracks.trans (h : tracks A u v) (k : tracks A v z) : tracks A u z := by
  intro m δ hδ
  filter_upwards [h m _ (half_pos hδ), k m _ (half_pos hδ)] with n hn kn
  obtain ⟨a, ha, ha'⟩ := hn
  obtain ⟨b, hb, hb'⟩ := kn
  have hg : Graph (A.power m) (u n - v n + (v n - z n)) (a + b) :=
    graphMem.mpr ((A.power m).graph.add_mem (graphMem.mp ha) (graphMem.mp hb))
  rw [sub_add_sub_cancel] at hg
  exact ⟨_, hg, (norm_add_le a b).trans (by linarith)⟩

theorem tracks.real_order (h : tracks A u v) (hA : A.nonnegative) (j : ℝ)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, A.graphBound j (u n - v n) δ := by
  obtain ⟨m, hm⟩ := exists_nat_ge j
  filter_upwards [h m δ hδ] with n hn
  obtain ⟨a, ha, ha'⟩ := hn
  obtain ⟨b, hb, hb'⟩ := powerMono hA hm ha
  exact ⟨b, hb, hb'.trans ha'⟩

theorem smooth_tracks {f : ℝ → H.E} (hf : SmoothFamily A f)
    {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop (𝓝 s)) :
    tracks A (fun n => f (t n)) (fun _ => f s) := by
  intro m δ hδ
  obtain ⟨y, hy, hg⟩ := hf m
  filter_upwards [Metric.tendsto_nhds.mp ((hy.tendsto s).comp ht) δ hδ] with n hn
  rw [dist_eq_norm] at hn
  exact ⟨_, graphSub (hg _) (hg s), hn.le⟩

theorem tv_event {μ : ℕ → Measure Four} {ν : Measure Four} (h : WeightedTV μ ν)
    {D : Set Four} (hD : MeasurableSet D) :
    Tendsto (fun n => (μ n).real D) atTop (𝓝 (ν.real D)) := by
  let f := D.indicator (fun _ => (1 : ℂ))
  have hf : BorelWeight 0 f := by
    refine ⟨measurable_const.indicator hD, fun p _ => ?_⟩
    rw [Real.rpow_zero]
    by_cases hp : p ∈ D <;> simp [f, hp]
  have he (η : Measure Four) : (∫ p, f p ∂η) = (η.real D : ℂ) := by
    rw [integral_indicator_const _ hD, Complex.real_smul, mul_one]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h 0 le_rfl ε hε] with n hn
  have hk := (hn f hf).2.2
  rwa [he, he, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hk

variable (w : Field x) (d : History) {L b : ℕ → ℝ} {r : Amp} {s : ℝ}

theorem poisson_of_tv (S : Sectors x.H) (hr : Amplitude r) (hL : Tendsto L atTop atTop)
    (ht : WeightedTV (fun n => scaledLaw w d (L n) (b n)) (poissonLaw c S r s)) :
    Poisson w d r L b s := by
  refine ⟨_, poissonLaw_probability c S r s, poissonLaw_characteristic c S hr s, ht, ?_⟩
  have hm : MeasurableSet {p : Four | p.1 = 0} := measurable_fst (measurableSet_singleton _)
  rw [← poissonLaw_zero_energy c S hr s]
  refine (tv_event ht hm).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [scaledLaw, measureReal_def, Measure.map_apply (by fun_prop) hm]
  have he : (fun p : Four => L n • p) ⁻¹' {p | p.1 = 0} = {p | p.1 = 0} := by
    ext p
    simp [hn.ne']
  rw [he, measureReal_def]

def spectralExit (w : Field x) (d : History) (L b γ : ℝ) :=
  cis (-γ) • (x.F.scaling L).symm (x.energyMap (exitRun w d L b x.o))

theorem vacuum_norm (x : Realized c) : ‖x.o‖ = 1 := by
  have h := congrArg Complex.re x.D.S.normalized
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
  change ‖x.o‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg x.o]

theorem cis_unit (t : ℝ) : ‖cis t‖ = 1 := by simp [cis, Complex.norm_exp]

theorem spectralExit_unit (L b γ : ℝ) : ‖spectralExit w d L b γ‖ = 1 := by
  rw [spectralExit, norm_smul, cis_unit, one_mul, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, vacuum_norm]

theorem phase_invariant {Y : Type} [MeasurableSpace Y] (B : Spectral H Y) (a : ℝ) (q : H.E) :
    B.law (cis a • q) = B.law q := by
  let := B.finite q
  let := B.finite (cis a • q)
  refine finiteMeasureExt fun D hD => ?_
  rw [B.mass _ _ hD, B.mass _ _ hD, map_smul, norm_smul, cis_unit, one_mul]

theorem poisson_of_tracks (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hr : Amplitude r) (hL : Tendsto L atTop atTop) {γ : ℕ → ℝ}
    (hq : ∀ j : ℝ, 0 ≤ j → S.displacement (s • r) S.vac ∈ (x.F.energy.power j).domain)
    (hd : tracks x.F.energy (fun n => spectralExit w d (L n) (b n) (γ n))
      (fun _ => S.displacement (s • r) S.vac)) : Poisson w d r L b s := by
  apply poisson_of_tv w d S hr hL
  have ht := charge_tv x.F c.quantum _ _
    (Eventually.of_forall fun n => spectralExit_unit w d (L n) (b n) (γ n)) hq
    (fun j _ => hd.real_order (freeOrbit x.F c.quantum).positive j)
  intro j hj ε hε
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht j hj ε hε] with n hn hk
  rw [scaled_exit_law w d S hF hn, poissonLaw, ← hF]
  simp only [spectralExit, phase_invariant] at hk
  exact hk

end QG.Scalar.Fields
