import QG.Scalar.Fields.Reconstruction.ReadingTransfer
import QG.Scalar.Laboratory.CalibrationData
import QG.Scalar.Laboratory.Newton
import QG.Scalar.Laboratory.Paths.PathEnergy
import QG.Cutoffs.Trial
import QG.Geometry.Hamiltonian.ProjectedForce
import QG.Geometry.Constraints.Weights
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Fixed-setting phase limits and the certified Newton calibration readouts. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The terminal Weyl reading is the vacuum coefficient of the returned
operator for the history containing one kick and its wait. -/
theorem phaseProbe_eq_macroscopic (w : Field x) (L t : ℝ) (z h : Label) :
    phaseProbe w L t z h = ev x.o (macroscopic w L [(z,t)] (amplitude c.hbar h)) := by
  let U := run w L [(z,t)]
  change ⟪U x.o, w.W (responseProbe L (amplitude c.hbar h)) (U x.o)⟫_ℂ =
    ⟪x.o, U.symm (w.W (responseProbe L (amplitude c.hbar h)) (U x.o))⟫_ℂ
  rw [← U.inner_map_map x.o, U.apply_symm_apply]

/-- The fixed-setting vector estimate gives convergence of the actual
characteristic, by testing against the unit vacuum. -/
theorem phaseProbe_tendsto_of_macroscopic (w : Field x) {t θ : ℝ} {z h : Label}
    (hmacro : Tendsto (fun L : ℝ => macroscopic w L [(z,t)] (amplitude c.hbar h) x.o)
      atTop (𝓝 (cis θ • x.o))) :
    Tendsto (fun L : ℝ => phaseProbe w L t z h) atTop (𝓝 (cis θ)) := by
  have ho : ‖x.o‖ = 1 := QG.Cutoffs.vacuumNorm x.D
  have hinner : ⟪x.o, cis θ • x.o⟫_ℂ = cis θ := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ho]
    simp
  simpa only [phaseProbe_eq_macroscopic, ev, hinner] using
    (tendsto_const_nhds (x := x.o)).inner (𝕜 := ℂ) hmacro

/-- Consume the actual one-mark rms estimate with the probe setting and wait
fixed before taking the laboratory-scale limit. -/
theorem phaseProbe_tendsto_of_rms (w : Field x) {t θ : ℝ} {z h : Label}
    (hrms : ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      rms (w.Φ (responseProbe L (amplitude c.hbar h)))
        (x.wait (L*t) (launch w z L)) θ δ) :
    Tendsto (fun L : ℝ => phaseProbe w L t z h) atTop (𝓝 (cis θ)) := by
  apply phaseProbe_tendsto_of_macroscopic w
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrms δ hδ] with L hL hRms
  rw [dist_eq_norm]
  exact Fields.macroscopic_of_rms w hL [(z,t)] (QG.Boson.amplitude_valid c.quantum h) hRms

/-- The terminal mark in the actual motion law uses the same kick and wait
as the Newton probe, so its classical phase is the one-wait flow reading. -/
theorem phaseProbe_tendsto_of_moves (w : Field x) (B : QG.Canonical.Background x) (z h : Label) (t : ℝ)
    (hmove : ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      QG.Canonical.Moves w B L δ [(z,t)] (amplitude c.hbar h)) :
    Tendsto (fun L : ℝ => phaseProbe w L t z h) atTop
      (𝓝 (cis (ell c (amplitude c.hbar h) (B.flow (energyData c z) t)))) := by
  have hmark : Mark [(z,t)] [(z,t)] := by
    right
    refine ⟨0, by simp, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp [prefixAt]
  apply phaseProbe_tendsto_of_rms w
  intro δ hδ
  filter_upwards [hmove δ hδ] with L hL
  have h := (hL _ hmark).1
  simp only [QG.Canonical.follow, List.foldl_cons, List.foldl_nil, zero_add] at h
  exact h

/-- Strict margins at the limiting phase imply both eventual certified
margins and convergence of the unwrapped energy-scaled reading. -/
theorem phaseRead_of_phaseProbe (w : Field x) {t θ : ℝ} {z h : Label}
    (hθ : |θ| < Real.pi / 2)
    (hlim : Tendsto (fun L : ℝ => phaseProbe w L t z h) atTop (𝓝 (cis θ))) :
    (∀ᶠ L : ℝ in atTop, phaseMargin w L t z h) ∧
      Tendsto (fun L : ℝ => phaseRead w L t z h) atTop (𝓝 (c.hbar * θ)) := by
  have hnorm : ‖cis θ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hreal : 0 < (cis θ).re := by
    rw [cis, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simpa [Complex.cos_ofReal_re] using Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have harg : (cis θ).arg = θ := by
    rw [cis, mul_comm Complex.I, Complex.exp_mul_I]
    apply Complex.arg_cos_add_sin_mul_I
    have hp := Real.pi_pos
    exact ⟨by linarith [(abs_lt.mp hθ).1], by linarith [(abs_lt.mp hθ).2]⟩
  have hm : ∀ᶠ L : ℝ in atTop, 1/2 < ‖phaseProbe w L t z h‖ :=
    hlim.norm.eventually_const_lt (by rw [hnorm]; norm_num)
  have hr : ∀ᶠ L : ℝ in atTop, 0 < (phaseProbe w L t z h).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hlim).eventually_const_lt hreal
  have ha := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hreal))).tendsto.comp hlim
  refine ⟨?_, ?_⟩
  · filter_upwards [hm, hr] with L hL hRe
    exact ⟨hL, Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe)⟩
  · rw [harg] at ha
    exact ha.const_mul c.hbar

/-- The scalar readout subtracts the exterior-only reference before averaging
with the exterior sign, with both signs used for the inner source. -/
def scalarSignAverage (p q : Test) (a : ℝ) (read : Label → Label → ℝ) : ℝ :=
  (∑ i : Bool, ∑ j : Bool,
    let z := (a * fairSign i) • momentumPulse p
    let y := (a * fairSign j) • momentumPulse q
    fairSign j * (read (z+y) (momentumPulse q) - read y (momentumPulse q))) / 4

/-- The exterior self-interaction is removed by the reference subtraction.
A surviving inner-sign term cancels exactly. A common bound on the four
remaining errors passes through the signed average with the same constant. -/
theorem scalarSignAverage_bound (p q : Test) (a : ℝ) (read : Label → Label → ℝ)
    {free target E : ℝ}
    (h : ∀ i j : Bool,
      let z := (a * fairSign i) • momentumPulse p
      let y := (a * fairSign j) • momentumPulse q
      |read (z+y) (momentumPulse q) - read y (momentumPulse q) -
        (fairSign i * free - fairSign j * target)| ≤ E) :
    |scalarSignAverage p q a read + target| ≤ E := by
  have hff := abs_le.mp (h false false)
  have hft := abs_le.mp (h false true)
  have htf := abs_le.mp (h true false)
  have htt := abs_le.mp (h true true)
  simp only [fairSign, Bool.false_eq_true, ite_false, ite_true, mul_one, one_mul, neg_one_mul] at *
  rw [scalarSignAverage]
  simp only [Fintype.sum_bool, fairSign, Bool.false_eq_true, ite_false, ite_true,
    neg_one_mul, one_mul, mul_one]
  exact abs_le.mpr ⟨by linarith only [hff.2, hft.1, htf.2, htt.1],
    by linarith only [hff.1, hft.2, htf.1, htt.2]⟩

/-- A setting has a prescribed real angle in the principal branch and a
unit characteristic limit at that angle. -/
def NewtonPhaseLimit (w : Field x) (t : ℝ) (z h : Label) (θ : ℝ) : Prop :=
  |θ| < Real.pi / 2 ∧
    Tendsto (fun L : ℝ => phaseProbe w L t z h) atTop (𝓝 (cis θ))

/-- The matched complex limits, for the exact scalar and tensor settings. -/
structure NewtonTimingLimits (w : Field x) (p q f : Test) (e : TT) (a t : ℝ)
    (θ : Label → Label → ℝ) : Prop where
  scalar : ∀ i j : Bool,
    let z := (a * fairSign i) • momentumPulse p
    let y := (a * fairSign j) • momentumPulse q
    NewtonPhaseLimit w t (z+y) (momentumPulse q) (θ (z+y) (momentumPulse q)) ∧
      NewtonPhaseLimit w t y (momentumPulse q) (θ y (momentumPulse q))
  tensor : NewtonPhaseLimit w t (a • configPulse f) ((-e,0),0)
    (θ (a • configPulse f) ((-e,0),0))

def scalarNewtonCenter (c : Constants) (p q : Test) (a t : ℝ) (θ : Label → Label → ℝ) : ℝ :=
  -scalarSignAverage p q a (fun z h => c.hbar * θ z h) /
    (14 * Real.pi * a^3 * t * linkEnergy q p)

def tensorNewtonCenter (c : Constants) (f : Test) (e : TT) (a t : ℝ)
    (θ : Label → Label → ℝ) : ℝ :=
  2 * (c.hbar * θ (a • configPulse f) ((-e,0),0)) / (a^2 * t * forcePair f e)

def NewtonTimingMargins (w : Field x) (p q f : Test) (e : TT) (a t L : ℝ) : Prop :=
  (∀ i j : Bool,
    let z := (a * fairSign i) • momentumPulse p
    let y := (a * fairSign j) • momentumPulse q
    phaseMargin w L t (z+y) (momentumPulse q) ∧ phaseMargin w L t y (momentumPulse q)) ∧
  phaseMargin w L t (a • configPulse f) ((-e,0),0)

/-- At fixed strength and wait, extract every certified margin and the scalar
and signed tensor limits from the actual complex readings. -/
theorem newton_timing_of_phase_limits (w : Field x) {p q f : Test} {e : TT} {a t : ℝ}
    {θ : Label → Label → ℝ} (h : NewtonTimingLimits w p q f e a t θ) :
    (∀ᶠ L : ℝ in atTop, NewtonTimingMargins w p q f e a t L) ∧
    Tendsto (fun L : ℝ => timedScalar w p q a t L) atTop
      (𝓝 (scalarNewtonCenter c p q a t θ)) ∧
    Tendsto (fun L : ℝ => 2 * tensorContrast w f e a t L / (a^2 * t * forcePair f e)) atTop
      (𝓝 (tensorNewtonCenter c f e a t θ)) := by
  have hscalar (i j : Bool) :=
    let ⟨hi, hj⟩ := h.scalar i j
    And.intro (phaseRead_of_phaseProbe w hi.1 hi.2) (phaseRead_of_phaseProbe w hj.1 hj.2)
  have htensor := phaseRead_of_phaseProbe w h.tensor.1 h.tensor.2
  refine ⟨?_, ?_, ?_⟩
  · refine (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hscalar i j).1.1.and (hscalar i j).2.1).and htensor.1
  · have hs := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ =>
        ((hscalar i j).1.2.sub (hscalar i j).2.2).const_mul (fairSign j)
    exact ((hs.div_const 4).neg).div_const _
  · exact (htensor.2.const_mul 2).div_const _

private theorem eventually_error_of_tendsto {f : ℝ → ℝ} {v d E δ : ℝ}
    (h : Tendsto f atTop (𝓝 v)) (hE : |v - d| ≤ E) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, |f L - d| ≤ E + δ := by
  filter_upwards [h.eventually (Metric.ball_mem_nhds v hδ)] with L hL
  rw [Real.dist_eq] at hL
  exact (abs_sub_le (f L) v d).trans (by linarith)

def NewtonTimingBounds (w : Field x) (p q f : Test) (e : TT) (a t L B : ℝ) : Prop :=
  NewtonTimingMargins w p q f e a t L ∧
    0 < tensorContrast w f e a t L ∧
    |2 * tensorContrast w f e a t L / (a^2 * t * forcePair f e) - c.kappa| ≤
      B * (a^2 + t^2) ∧
    |timedScalar w p q a t L - c.G| + |timedTensor w f e a t L - c.G| ≤
      B * (a^2 + t^2)

/-- Transfer the classical normalized rates to the actual signed and squared
readings, with the two settings fixed before the laboratory scale grows. -/
theorem newton_timing_rates (w : Field x) {p q f : Test} {e : TT}
    (hforce : 0 < forcePair f e) (θ : ℝ × ℝ → Label → Label → ℝ)
    (hlim : ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      NewtonTimingLimits w p q f e y.1 y.2 (θ y))
    {K : ℝ} (hK : 0 < K)
    (hgeo : ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      |scalarNewtonCenter c p q y.1 y.2 (θ y) - c.G| ≤ K * (y.1^2 + y.2^2) ∧
      |tensorNewtonCenter c f e y.1 y.2 (θ y) - c.kappa| ≤ K * (y.1^2 + y.2^2)) :
    ∃ B > (0 : ℝ), ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      ∀ᶠ L : ℝ in atTop, NewtonTimingBounds w p q f e y.1 y.2 L B := by
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hbase : ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)), ∀ᶠ L : ℝ in atTop,
      NewtonTimingMargins w p q f e y.1 y.2 L ∧
      |timedScalar w p q y.1 y.2 L - c.G| ≤ (K+1) * (y.1^2 + y.2^2) ∧
      |2 * tensorContrast w f e y.1 y.2 L / (y.1^2 * y.2 * forcePair f e) - c.kappa| ≤
        (K+1) * (y.1^2 + y.2^2) := by
    filter_upwards [hpos.prod_mk hpos, hlim, hgeo] with y hy hl hg
    have hsize : 0 < y.1^2 + y.2^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hy.1) (sq_nonneg _)
    obtain ⟨hM, hS, hT⟩ := newton_timing_of_phase_limits w hl
    filter_upwards [hM, eventually_error_of_tendsto hS hg.1 hsize,
      eventually_error_of_tendsto hT hg.2 hsize] with L hM' hS' hT'
    exact ⟨hM', by linarith only [hS'], by linarith only [hT']⟩
  have hkp : 0 < K+1 := by positivity
  let K' := ((1 + 2 * c.kappa) / (32 * Real.pi)) * (K+1)
  have hK' : 0 < K' := by
    have hk := QG.Geometry.kappa_pos c
    dsimp only [K']
    positivity
  have htensor := tensor_eventually_of_response w hkp hforce
    (hbase.mono fun _ h => h.mono fun _ hL => hL.2.2)
  refine ⟨K+1+K', add_pos hkp hK', ?_⟩
  filter_upwards [hbase, htensor] with y hB hT
  filter_upwards [hB, hT] with L hb ht
  have hsize : 0 ≤ y.1^2 + y.2^2 := by positivity
  refine ⟨hb.1, ht.1, ht.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hsize), ?_⟩
  simpa only [measuredNewton, K', add_mul] using add_le_add hb.2.1 ht.2.2

/-- Apply the relative-energy law to the singleton containing the fixed label. -/
theorem fixed_energy_limit_of_relativeEnergy (w : Field x) (H : RelativeEnergy w)
    {z : Label} (hz : z ≠ 0) (hsmall : smallData x.Q.cutoff.chart.radius z) :
    Tendsto (fun L : ℝ => rawMean x.D.energy (launch w z L) / L)
      atTop (𝓝 (x.Q.cutoff.chart.energy z)) := by
  let C := x.Q.cutoff.chart
  have H' := H 1 (fun _ => z) {z} isCompact_singleton
    (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨0, rfl⟩))
    (fun u hu => (Set.mem_singleton_iff.mp hu).symm ▸ hsmall)
  have hrel (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ L : ℝ in atTop,
      |rawMean x.D.energy (launch w z L) / (L * C.energy z) - 1| < δ :=
    (H' δ hδ).mono fun L Hₗ => (Hₗ z (Set.mem_singleton _) hz).2
  have hE : C.energy z ≠ 0 := by
    intro he
    obtain ⟨L, hL⟩ := (hrel 1 zero_lt_one).exists
    simp [he] at hL
  have hr : Tendsto (fun L : ℝ => rawMean x.D.energy (launch w z L) / (L * C.energy z))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    simpa only [Real.dist_eq] using hrel δ hδ
  have h := hr.mul_const (C.energy z)
  simpa only [div_mul_eq_div_div, div_mul_cancel₀ _ hE, one_mul] using h

/-- The actual chart energy supplies the classical weighing center and its
quadratic calibration error. The raw spectral mean converges at fixed load
before division by the fourth power of the load. -/
theorem newton_weighed_of_energy_limit (w : Field x) {p : Test} (hp : 0 < linkEnergy p p)
    (hlim : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      Tendsto (fun L : ℝ => rawMean x.D.energy (launch w (a • momentumPulse p) L) / L)
        atTop (𝓝 (x.Q.cutoff.chart.energy (a • momentumPulse p)))) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ L : ℝ in atTop, |weighed w p a L - c.G| ≤ B * a^2 := by
  let C := x.Q.cutoff.chart
  let m := (∫ y, p y^2) / 2
  let d := 7 * Real.pi * linkEnergy p p / 2
  let E (a : ℝ) := C.energy (a • momentumPulse p)
  have hd : 0 < d := by dsimp only [d]; positivity
  have h4 : QG.Geometry.rayCoeff 4 E = -(d * c.G) := by
    have h : QG.Geometry.rayCoeff 4 E = (-7 * c.kappa^2 / 64) * linkEnergy p p :=
      QG.Geometry.momentum_fourth C p
    rw [h, QG.Geometry.kappa_sq, Constants.gamma]
    dsimp only [d]
    ring
  have h2 : QG.Geometry.freeEnergy (momentumPulse p) = m := by
    simp [m, QG.Geometry.freeEnergy, QG.Geometry.freeDensity, momentumPulse,
      QG.Geometry.tensorGradient, QG.Geometry.tensorSquare, QG.Geometry.gradientSquare,
      QG.Geometry.partialD_zero, integral_div]
  let R (a : ℝ) := E a - (a^2 * m + a^4 * -(d * c.G))
  have hrem := momentum_ray_remainder C p
  dsimp only at hrem
  change (fun a => E a - (a^2 * QG.Geometry.freeEnergy (momentumPulse p) +
    a^4 * QG.Geometry.rayCoeff 4 E)) =O[𝓝 0] (fun a => a^6) at hrem
  rw [h2, h4] at hrem
  obtain ⟨K, hK, hR⟩ := Asymptotics.isBigO_iff'.mp hrem
  refine ⟨K/d + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlim, hR.filter_mono nhdsWithin_le_nhds] with a ha hl hr
  have hap : 0 < a := ha
  have ha4 : 0 < a^4 := pow_pos hap _
  let v := (a^2 * m - E a) / (d * a^4)
  have hv : Tendsto (fun L : ℝ => weighed w p a L) atTop (𝓝 v) := by
    have he (L : ℝ) : weighed w p a L =
        (a^2 * m - rawMean x.D.energy (launch w (a • momentumPulse p) L) / L) /
          (d * a^4) := by
      unfold weighed
      dsimp only [m, d]
      ring
    simp only [he]
    exact (hl.const_sub (a^2 * m)).div_const (d * a^4)
  have hv' : |v - c.G| ≤ (K/d) * a^2 := by
    have he : v - c.G = -R a / (d * a^4) := by
      dsimp only [v, R]
      field_simp [hd.ne', hap.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos (mul_pos hd ha4), div_le_iff₀ (mul_pos hd ha4)]
    have hR' : |R a| ≤ K * a^6 := by
      have hn : 0 ≤ a^6 := by positivity
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hr
    convert hR' using 1
    field_simp [hd.ne']
  filter_upwards [eventually_error_of_tendsto hv hv' (sq_pos_of_pos hap)] with L hL
  linarith

/-- The relative-energy comparison gives the certified weighing rate for every
admissible radial inner probe, with the physical scale removed at fixed load. -/
theorem newton_weighed_of_relativeEnergy (w : Field x) (H : RelativeEnergy w)
    {p q f : Test} {e : TT} (h : calibrationData p q f e) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ L : ℝ in atTop, |weighed w p a L - c.G| ≤ B * a^2 := by
  apply newton_weighed_of_energy_limit w (calibration_links_pos h).1
  have hs := QG.Geometry.smallData_plane (QG.Geometry.rayLabel (momentumPulse p))
    x.Q.cutoff.chart.radii.1
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with a ha hsmall
  have hap : 0 < a := ha
  have hne : momentumPulse p ≠ 0 := fun he => h.1.2.1 (congrArg (fun z : Label => z.2.2) he)
  exact fixed_energy_limit_of_relativeEnergy w H (smul_ne_zero hap.ne' hne) hsmall

/-- The protected tensor force jet for the calibration test has the
signed coefficient used by the negative TT probe. -/
theorem tensorNewton_force_leading (C : Chart c) (b : Series) {d : ℕ} (hd : 4 ≤ d)
    (f : Test) (e : TT) :
    QG.Geometry.Leading 2
      (QG.Geometry.forceRay (fun y => b.germ C d (QG.Geometry.forcePlane e f y))
        (1, 0) (0, 1)) (c.kappa / 2 * forcePair f e) := by
  simpa only [QG.Geometry.scalarForce_inner, forcePair] using
    QG.Geometry.scalar_force C b hd (QG.Geometry.forcePlane e f) (1, 0) (0, 1) e f
      (by simp [QG.Geometry.forcePlane]) (by simp [QG.Geometry.forcePlane])

/-- The disjoint scalar phase expansion for the four signed settings implies
the normalized classical Newton error. -/
theorem scalarNewtonCenter_bound (c : Constants) (p q : Test) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hlink : 0 < linkEnergy q p) (θ : Label → Label → ℝ)
    {K free : ℝ}
    (h : ∀ i j : Bool,
      let z := (a * fairSign i) • momentumPulse p
      let y := (a * fairSign j) • momentumPulse q
      let d := 14 * Real.pi * a^3 * t * linkEnergy q p
      |c.hbar * θ (z+y) (momentumPulse q) - c.hbar * θ y (momentumPulse q) -
        (fairSign i * free - fairSign j * (d * c.G))| ≤ d * (K * (a^2 + t^2))) :
    |scalarNewtonCenter c p q a t θ - c.G| ≤ K * (a^2 + t^2) := by
  let d := 14 * Real.pi * a^3 * t * linkEnergy q p
  have hd : 0 < d := by dsimp only [d]; positivity
  have hs := scalarSignAverage_bound p q a (fun z h => c.hbar * θ z h) h
  change |(-scalarSignAverage p q a (fun z h => c.hbar * θ z h)) / d - c.G| ≤ _
  have hg : c.G = d * c.G / d := by rw [mul_comm, mul_div_cancel_right₀ _ hd.ne']
  rw [hg, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  rw [sub_eq_add_neg, ← neg_add, abs_neg]
  change |scalarSignAverage p q a (fun z h => c.hbar * θ z h) + d * c.G| ≤
    d * (K * (a^2 + t^2)) at hs
  simpa only [mul_comm c.G d, mul_comm (K * (a^2 + t^2)) d] using hs

/-- Assemble the actual certified readings for every admissible calibration.
The preparation charge bound and the matched phase and charge limits
are hypotheses on the actual physical field. -/
theorem newton_calibration_of_limits (w : Field x)
    (hTiming : ∀ p q f e, calibrationData p q f e →
      ∃ (θ : ℝ × ℝ → Label → Label → ℝ) (K : ℝ), 0 < K ∧
      ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        NewtonTimingLimits w p q f e y.1 y.2 (θ y) ∧
        |scalarNewtonCenter c p q y.1 y.2 (θ y) - c.G| ≤ K * (y.1^2 + y.2^2) ∧
        |tensorNewtonCenter c f e y.1 y.2 (θ y) - c.kappa| ≤ K * (y.1^2 + y.2^2))
    (hEnergy : ∀ p q f e, calibrationData p q f e →
      ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        Tendsto (fun L : ℝ => rawMean x.D.energy (launch w (a • momentumPulse p) L) / L)
          atTop (𝓝 (x.Q.cutoff.chart.energy (a • momentumPulse p))))
    (hCharge : ∀ p q f e, calibrationData p q f e →
      ∃ B > (0 : ℝ), ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)), ∀ᶠ L : ℝ in atTop,
        ∀ i j, ∀ z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
            fairSign i • momentumPulse p + fairSign j • momentumPulse q],
          let v := launch w (y.1 • z) L
          v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ B * L * y.1^2) :
    MeasuredG w (measuredNewton c) ∧ QG.Canonical.signedTensor w := by
  have ht (p q f : Test) (e : TT) (h : calibrationData p q f e) :
      ∃ B > (0 : ℝ), ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        ∀ᶠ L : ℝ in atTop, NewtonTimingBounds w p q f e y.1 y.2 L B := by
    obtain ⟨θ, K, hK, H⟩ := hTiming p q f e h
    exact newton_timing_rates w h.2.2.2.2.2 θ (H.mono fun _ h => h.1) hK
      (H.mono fun _ h => h.2)
  refine ⟨⟨rfl, exists_calibrationData, ?_⟩, ?_⟩
  · intro p q f e h
    obtain ⟨Bt, hBt, hT⟩ := ht p q f e h
    obtain ⟨Bw, hBw, hW⟩ :=
      newton_weighed_of_energy_limit w (calibration_links_pos h).1 (hEnergy p q f e h)
    obtain ⟨Bc, hBc, hC⟩ := hCharge p q f e h
    let B := Bt + Bw + Bc
    refine ⟨B, by dsimp only [B]; positivity, ?_⟩
    have hAny : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), True := Eventually.of_forall fun _ => trivial
    have hWP := hW.prod_mk hAny
    filter_upwards [hWP, hT, hC] with y hWy hTy hCy
    filter_upwards [hWy.1, hTy, hCy, eventually_ge_atTop (0 : ℝ)] with L hWL hTL hCL hL
    have hsmall : 0 ≤ y.1^2 + y.2^2 := by positivity
    rcases hTL with ⟨⟨hM, hMt⟩, _, _, hErr⟩
    refine ⟨hM, hMt, hWL.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith)
      (sq_nonneg _)), hErr.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hsmall), ?_⟩
    intro i j z hz
    obtain ⟨hd, hcost⟩ := hCL i j z hz
    exact ⟨hd, hcost.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hL) (sq_nonneg _))⟩
  · intro p q f e h
    obtain ⟨B, hB, hT⟩ := ht p q f e h
    exact ⟨B, hB, hT.mono fun _ h => h.mono fun _ hL => ⟨hL.2.1, hL.2.2.1⟩⟩

end QG.Scalar.Laboratory
