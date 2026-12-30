import QG.Scalar.Dynamics.Radiation.Counting.ClosingListExit
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts

/-! Hilbert-norm comparison under chronological pulse composition at bounded counts. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields QG.Spectral
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private outgoing_actual_norm outgoing_ordinary_norm
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts

variable {c : Constants} {x : Realized c}

private theorem cis_add_angle (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_neg_mul (t : ℝ) : cis (-t) * cis t = 1 := by
  rw [← cis_add_angle, neg_add_cancel]
  simp [cis]

private def physicalColumn (w : Field x) (d : History) (L b : ℝ) (v : x.H.E) : x.H.E :=
  (x.F.scaling L).symm (exitRun w d L b (x.F.scaling L v))

private theorem actualColumn_apply (w : Field x) (d : History) (L b γ : ℕ → ℝ)
    (n : ℕ) (v : x.H.E) :
    rareReturnOutgoingActual w d L b γ n v = cis (-γ n) • physicalColumn w d (L n) (b n) v :=
  rfl

private theorem physicalColumn_peel (w : Field x) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    {L : ℝ} (hL : 0 < L) (b : ℝ) (v : x.H.E) :
    physicalColumn w (closingRest c T z hz u t tail) L b
        (physicalColumn w (closingPulse c T z hz) L b v) =
      cis (closingListWeylAngle c T z hz u L b) •
        physicalColumn w ((z, T) :: (u, t) :: tail) L b v := by
  simp only [physicalColumn, LinearIsometryEquiv.apply_symm_apply]
  rw [closingList_exit_peel w T z hz u t tail hL, map_smul]

private theorem ordinaryColumn_apply (d : History) (r : Amp) (L b : ℕ → ℝ)
    (n : ℕ) (v : x.H.E) :
    rareReturnOutgoingOrdinary x d r L b n v =
      x.F.D (countScale L b n • r) (x.F.free (duration d) v) := rfl

private theorem ordinaryColumn_congr (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p d : History} (ht : duration p = duration d)
    {r R : Amp} (hr : Amplitude r) (hR : Amplitude R)
    (he : r =ᵐ[MeasureTheory.volume] R) (L b : ℕ → ℝ) (n : ℕ) (v : x.H.E) :
    rareReturnOutgoingOrdinary x p r L b n v = rareReturnOutgoingOrdinary x d R L b n v := by
  simp only [ordinaryColumn_apply, hF, ht]
  exact DFunLike.congr_fun (S.displacement_congr (line_valid hr _) (line_valid hR _)
    (he.mono fun k hk => by simp only [Pi.smul_apply, hk])) _

private theorem actualColumn_dist (w : Field x) (d : History) (L b γ : ℕ → ℝ)
    (n : ℕ) (v u : x.H.E) :
    dist (rareReturnOutgoingActual w d L b γ n v)
        (rareReturnOutgoingActual w d L b γ n u) = dist v u := by
  rw [dist_eq_norm, ← map_sub, outgoing_actual_norm, dist_eq_norm]

private theorem ordinaryColumn_dist (d : History) (r : Amp) (L b : ℕ → ℝ)
    (n : ℕ) (v u : x.H.E) :
    dist (rareReturnOutgoingOrdinary x d r L b n v)
        (rareReturnOutgoingOrdinary x d r L b n u) = dist v u := by
  rw [dist_eq_norm, ← map_sub, outgoing_ordinary_norm, dist_eq_norm]

/-- The order-zero comparison on fixed finite-energy incident columns. -/
def ClosingListNormOnCaps (w : Field x) (d : History) (r : Amp) (L b γ : ℕ → ℝ) : Prop :=
  ∀ (D : ℝ) (v : x.H.E), x.F.energy.P (Iic D) v = v →
    Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v -
      rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0)

/-- The order-zero comparison on all fixed incident columns, with one phase. -/
def ClosingListNorm (w : Field x) (d : History) (r : Amp) (L b γ : ℕ → ℝ) : Prop :=
  ∀ v : x.H.E, Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v -
    rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0)

private theorem difference_dist_limit {a b : ℕ → x.H.E}
    (h : Tendsto (fun n => a n - b n) atTop (𝓝 0)) :
    Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
  simpa only [dist_eq_norm, norm_zero] using h.norm

private theorem dist_difference_limit {a b : ℕ → x.H.E}
    (h : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [dist_eq_norm, sub_zero] using h

private theorem column_comparison_triangle (w : Field x) (d : History) (r : Amp)
    (L b γ : ℕ → ℝ) (n : ℕ) (u v : x.H.E) :
    dist (rareReturnOutgoingActual w d L b γ n v) (rareReturnOutgoingOrdinary x d r L b n v) ≤
      dist (rareReturnOutgoingActual w d L b γ n u) (rareReturnOutgoingOrdinary x d r L b n u) +
        2 * dist v u := by
  have h := dist_triangle4_right (rareReturnOutgoingActual w d L b γ n v)
    (rareReturnOutgoingOrdinary x d r L b n v) (rareReturnOutgoingActual w d L b γ n u)
    (rareReturnOutgoingOrdinary x d r L b n u)
  rw [actualColumn_dist, ordinaryColumn_dist] at h
  linarith

/-- The norm-one physical and ordinary actions extend the fixed-cap
comparison to each fixed incident vector without changing the phase. -/
theorem closingList_norm_of_caps (w : Field x) (d : History) (r : Amp) (L b γ : ℕ → ℝ)
    (h : ClosingListNormOnCaps w d r L b γ) : ClosingListNorm w d r L b γ := by
  intro v
  apply dist_difference_limit
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨D, hD⟩ := (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto x.F.energy v) _ hδ).exists
  let u := x.F.energy.P (Iic (D : ℝ)) v
  have hu : x.F.energy.P (Iic (D : ℝ)) u = u := by
    simpa only [u, inter_self, mul_apply_eq_comp] using
      (DFunLike.congr_fun (x.F.energy.inter (Iic (D : ℝ)) (Iic (D : ℝ))
        measurableSet_Iic measurableSet_Iic) v).symm
  have huv : dist u v < ε / 4 := hD
  filter_upwards [Metric.tendsto_nhds.mp (difference_dist_limit (h D u hu)) _ (half_pos hε)]
    with n hn
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg] at hn ⊢
  have hT := column_comparison_triangle w d r L b γ n u v
  rw [dist_comm v u] at hT
  linarith

/-- Fixed-vector comparison is uniform on compact incident sets with the
same phase, since both actions preserve distance. -/
theorem closingList_norm_on_compact (w : Field x) (d : History) (r : Amp) (L b γ : ℕ → ℝ)
    (h : ClosingListNorm w d r L b γ) {K : Set x.H.E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v ∈ K,
      dist (rareReturnOutgoingActual w d L b γ n v) (rareReturnOutgoingOrdinary x d r L b n v) <
        ε := by
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨J, hJ, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded _ hδ
  have hlim := (eventually_all_finite hJ).mpr fun u _ =>
    Metric.tendsto_nhds.mp (difference_dist_limit (h u)) _ (half_pos hε)
  filter_upwards [hlim] with n hn v hv
  obtain ⟨u, hu, hnear⟩ := mem_iUnion₂.mp (hcover hv)
  have hclose : dist v u < ε / 4 := hnear
  have hsmall := hn u hu
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg] at hsmall
  linarith [column_comparison_triangle w d r L b γ n u v]

private theorem ordinaryColumn_continuous (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : History) {r : Amp} (hr : Amplitude r) (v : x.H.E) :
    Continuous (fun s : ℝ => x.F.D (s • r) (x.F.free (duration d) v)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [hF]
  apply S.displacement_tendsto (fun q => line_valid hr q) (line_valid hr s)
  have he (q : ℝ) : ampLp (q • r) = (q : ℂ) • ampLp r := by
    change ampLp ((q : ℂ) • r) = _
    exact ampLp_smul (q : ℂ) hr
  simp_rw [he]
  exact ((Complex.continuous_ofReal).smul continuous_const).tendsto s

private theorem ordinaryColumn_compact (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : History) {r : Amp} (hr : Amplitude r) (L b : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (hB : BoundedCounts L b) (v : x.H.E) :
    ∃ K : Set x.H.E, IsCompact K ∧
      ∀ᶠ n in atTop, rareReturnOutgoingOrdinary x d r L b n v ∈ K := by
  obtain ⟨B, hB⟩ := hB
  let f (s : ℝ) := x.F.D (s • r) (x.F.free (duration d) v)
  refine ⟨f '' Icc 0 B, isCompact_Icc.image (ordinaryColumn_continuous S hF d hr v), ?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop 0)] with n hn
  exact ⟨countScale L b n, ⟨mul_nonneg hn (sq_nonneg _), hB n⟩, rfl⟩

private theorem freeFlight_real_smul (t s : ℝ) (f : Amp) :
    freeFlight t (s • f) = s • freeFlight t f := by
  funext k i
  simp only [freeFlight, Pi.smul_apply, Complex.real_smul]
  ring

private theorem ordinary_free_add (t s : ℝ) (v : x.H.E) :
    x.F.free t (x.F.free s v) = x.F.free (s + t) v := by
  rw [← translations_time, ← translations_time, translations_add, ← translations_time]
  congr 1
  simp [add_comm]

private theorem ordinary_free_zero (v : x.H.E) : x.F.free 0 v = v := by
  rw [← translations_time, neg_zero]
  exact translations_zero x.F.charge v

private def ordinaryClosingAngle (d : History) (s : ℝ) (r₁ r₂ : Amp) : ℝ :=
  -(pairAmp (s • r₂) (freeFlight (duration d) (s • r₁))).im

private theorem ordinaryColumn_peel (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p d e : History} (ht : duration p + duration d = duration e)
    {r₁ r₂ r : Amp} (h₁ : Amplitude r₁) (h₂ : Amplitude r₂) (hr : Amplitude r)
    (h : r =ᵐ[MeasureTheory.volume] freeFlight (duration d) r₁ + r₂)
    (L b : ℕ → ℝ) (n : ℕ) (v : x.H.E) :
    rareReturnOutgoingOrdinary x d r₂ L b n
        (rareReturnOutgoingOrdinary x p r₁ L b n v) =
      cis (ordinaryClosingAngle d (countScale L b n) r₁ r₂) •
        rareReturnOutgoingOrdinary x e r L b n v := by
  let s := countScale L b n
  let g := s • r₂
  let f := freeFlight (duration d) (s • r₁)
  have hf : Amplitude f := freeFlight_valid _ (line_valid h₁ _)
  have hg : Amplitude g := line_valid h₂ _
  have hD : S.displacement (g + f) = S.displacement (s • r) := by
    apply S.displacement_congr (amplitude_add hg hf) (line_valid hr _)
    rw [show f = s • freeFlight (duration d) r₁ from freeFlight_real_smul .., ← smul_add, add_comm r₂]
    exact h.symm.mono fun k hk => by simp only [Pi.smul_apply, hk]
  simp only [ordinaryColumn_apply]
  have hFlight := ordinary_free_add (x := x) (duration d) (duration p) v
  rw [ht] at hFlight
  rw [hF] at hFlight ⊢
  change S.displacement g ((S.fock c.hbar).free (duration d)
      (S.displacement (s • r₁) ((S.fock c.hbar).free (duration p) v))) =
    cis (ordinaryClosingAngle d s r₁ r₂) • S.displacement (s • r) ((S.fock c.hbar).free (duration e) v)
  rw [S.free_displacement c.quantum (duration d) (line_valid h₁ _), S.displacement_mul hg hf,
    hFlight, hD]
  simp only [ordinaryPhase, cis, ordinaryClosingAngle, Complex.ofReal_neg, mul_neg, neg_mul, f, g]

private theorem physicalColumn_smul (w : Field x) (d : History) (L b : ℝ) (a : ℂ) (v : x.H.E) :
    physicalColumn w d L b (a • v) = a • physicalColumn w d L b v := by
  simp only [physicalColumn, map_smul]

private theorem closingList_compose_norm (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hB : BoundedCounts L b)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    {r₁ r₂ r : Amp} (h₁ : Amplitude r₁) (h₂ : Amplitude r₂) (hr : Amplitude r)
    (h : r =ᵐ[MeasureTheory.volume] freeFlight (duration (closingRest c T z hz u t tail)) r₁ + r₂)
    {γ₁ γ₂ : ℕ → ℝ}
    (hp : ClosingListNorm w (closingPulse c T z hz) r₁ L b γ₁)
    (hd : ClosingListNorm w (closingRest c T z hz u t tail) r₂ L b γ₂) :
    ∃ γ, ClosingListNorm w ((z, T) :: (u, t) :: tail) r L b γ := by
  let p := closingPulse c T z hz
  let d := closingRest c T z hz u t tail
  let e : History := (z, T) :: (u, t) :: tail
  let η (n : ℕ) := ordinaryClosingAngle d (countScale L b n) r₁ r₂
  let θ (n : ℕ) := closingListWeylAngle c T z hz u (L n) (b n)
  let γ (n : ℕ) := γ₁ n + γ₂ n - θ n + η n
  refine ⟨γ, fun v => dist_difference_limit ?_⟩
  let A₁ := rareReturnOutgoingActual w p L b γ₁
  let A₂ := rareReturnOutgoingActual w d L b γ₂
  let O₁ := rareReturnOutgoingOrdinary x p r₁ L b
  let O₂ := rareReturnOutgoingOrdinary x d r₂ L b
  have hComp : Tendsto (fun n => dist (A₂ n (A₁ n v)) (O₂ n (O₁ n v))) atTop (𝓝 0) := by
    obtain ⟨K, hK, hvK⟩ := ordinaryColumn_compact S hF p h₁ L b hL hB v
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hvK, closingList_norm_on_compact w d r₂ L b γ₂ hd hK (half_pos hε),
      Metric.tendsto_nhds.mp (difference_dist_limit (hp v)) _ (half_pos hε)]
      with n hnK hn₂ hn₁
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg] at hn₁ ⊢
    have hStep := dist_triangle (A₂ n (A₁ n v)) (A₂ n (O₁ n v)) (O₂ n (O₁ n v))
    rw [actualColumn_dist] at hStep
    exact hStep.trans_lt (by simpa only [add_halves] using add_lt_add hn₁ (hn₂ _ hnK))
  apply hComp.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  have hDate : duration p + duration d = duration e := by
    simp only [p, d, e, closingPulse_duration, closingRest_duration]
    rfl
  have hO : O₂ n (O₁ n v) = cis (η n) • rareReturnOutgoingOrdinary x e r L b n v :=
    ordinaryColumn_peel S hF hDate h₁ h₂ hr h L b n v
  have hA : A₂ n (A₁ n v) = cis (η n) • rareReturnOutgoingActual w e L b γ n v := by
    simp only [A₂, A₁, actualColumn_apply, physicalColumn_smul]
    rw [physicalColumn_peel w T z hz u t tail hn]
    simp only [smul_smul, ← cis_add_angle]
    congr 2
    dsimp only [γ, θ]
    ring
  have hη : ‖cis (η n)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [hA, hO, dist_eq_norm, ← smul_sub, norm_smul, hη, one_mul, dist_eq_norm]

private theorem ordinaryColumn_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : History) {r : Amp} (hr : Amplitude r) (hz : r =ᵐ[MeasureTheory.volume] 0)
    (L b : ℕ → ℝ) (n : ℕ) (v : x.H.E) :
    rareReturnOutgoingOrdinary x d r L b n v = x.F.free (duration d) v := by
  rw [ordinaryColumn_congr S hF rfl hr zero_amplitude hz L b n v, ordinaryColumn_apply, smul_zero]
  rw [hF]
  exact S.displacement_zero _

/-- The finite-cap, two-kick norm comparison implies a full-list Hilbert
comparison. All waits are signed, and the zero-label pulse supplies the
terminal wait. The resulting phase is chosen before the incident vector. -/
theorem closingList_norm_of_pulses (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hB : BoundedCounts L b)
    (hPulse : ∀ (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {r : Amp},
      Canonical.ReturnWave B (closingPulse c t z hz) r →
      ∃ γ, ClosingListNormOnCaps w (closingPulse c t z hz) r L b γ)
    {d : History} (hd : closing c d) {r : Amp} (hr : Canonical.ReturnWave B d r) :
    ∃ γ, ClosingListNorm w d r L b γ := by
  induction hn : d.length using Nat.strong_induction_on generalizing d r with
  | h n ih =>
    rcases d with _ | ⟨⟨z, T⟩, d⟩
    · refine ⟨fun _ => 0, fun v => ?_⟩
      have he (n : ℕ) : rareReturnOutgoingActual w [] L b (fun _ => 0) n v -
          rareReturnOutgoingOrdinary x [] r L b n v = 0 := by
        rw [ordinaryColumn_zero S hF [] hr.1 (closingList_nil_returnWave B hr)]
        simp [actualColumn_apply, physicalColumn, closingList_exit_nil, duration,
          ordinary_free_zero, cis]
      simp only [he, tendsto_const_nhds]
    rcases d with _ | ⟨⟨u, t⟩, tail⟩
    · have hz₀ : Annular (amplitude c.hbar (0 : Label)) :=
        (idleHistory_closing c T).1 (0, T) (by simp [idleHistory])
      let p := closingPulse c T 0 hz₀
      obtain ⟨R, hR⟩ := returnWave_of_closing B p (closingPulse_closing c T 0 hz₀)
      obtain ⟨γ, hγ⟩ := hPulse T 0 hz₀ hR
      refine ⟨γ, fun v => (closingList_norm_of_caps w p R L b γ hγ v).congr fun n => ?_⟩
      rw [ordinaryColumn_zero S hF p hR.1 (closingList_idlePulse_returnWave B hz₀
          (amplitude_zero_label c.hbar) hR),
        ordinaryColumn_zero S hF [(z, T)] hr.1 (closingList_singleton_returnWave B hd hr),
        actualColumn_apply, actualColumn_apply]
      simp only [p, closingPulse_duration, physicalColumn,
        show duration [(z, T)] = T by simp [duration], closingList_exit_singleton w hd,
        closingList_exit_idlePulse w hz₀ (amplitude_zero_label c.hbar)]
    · have hz := hd.1 (z, T) (by simp)
      let p := closingPulse c T z hz
      let d := closingRest c T z hz u t tail
      have hd' : closing c d := closingRest_closing hz hd
      obtain ⟨r₁, h₁⟩ := returnWave_of_closing B p (closingPulse_closing c T z hz)
      obtain ⟨r₂, h₂⟩ := returnWave_of_closing B d hd'
      have hlt : d.length < n := by
        rw [← hn]
        simp only [d, closingRest, List.length_cons]
        omega
      obtain ⟨γ₂, hγ₂⟩ := ih d.length hlt hd' h₂ rfl
      obtain ⟨γ₁, hγ₁⟩ := hPulse T z hz h₁
      exact closingList_compose_norm w S hF L b hL hB T z hz u t tail h₁.1 h₂.1 hr.1
        (closingList_returnWave B hz hd hr h₁ h₂)
        (closingList_norm_of_caps w p r₁ L b γ₁ hγ₁) hγ₂

end QG.Scalar.Dynamics.Radiation
