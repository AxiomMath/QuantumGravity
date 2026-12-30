import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch
import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Geometry.Flow.WordNorm

/-! Joint continuity and compactness for the actual canonical history segments. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields.ReadingOrbit
open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} {C : Chart c}

/-- Stability is required at the radius and for the gradient of this evolution. -/
def OrbitStability (e : Canonical.Evolution C) : Prop :=
  ∃ A > 0, ∀ {T M : ℝ} {y z : Amp} {u v : ℝ → Amp},
    solves e.radius e.grad y u T → solves e.radius e.grad z v T →
    (∀ t, |t| ≤ T → xNorm 3 (v t) ≤ M) → ∀ t, |t| ≤ T →
      normAmp (u t - v t) ≤ 2 * normAmp (y - z) * Real.exp (A * M * |t|)

theorem OrbitStability.ofHamiltonian (e : Canonical.Evolution C) (H : HamiltonianBranch c)
    (hr : e.radius ≤ H.radius) (hg : e.grad = H.gradient.grad) : OrbitStability e := by
  obtain ⟨A, hA, h⟩ := H.stable
  refine ⟨A, hA, ?_⟩
  intro T M y z u v hu hv
  rw [hg] at hu hv
  exact h hr hu hv

private theorem x_zero_iff {y : Amp} : X 0 y ↔ Amplitude y := by
  have h : xWeight 0 y = y := by
    funext k
    simp [xWeight, weightedAmp]
  simp [X, h]

private theorem coordinates_dist_le {m : ℕ} {y z : Amp} (hy : X m y) (hz : X m z) :
    dist (coordinates m y) (coordinates m z) ≤ xNorm m (y - z) := by
  rw [dist_eq_norm, ← coordinates_sub hy hz]
  exact coordinates_norm_le_xNorm (x_sub hy hz)

private theorem normAmp_sub_le_dist {y z : Amp} (hy : X 0 y) (hz : X 0 z) :
    normAmp (y - z) ≤ Real.sqrt (Fintype.card Component) *
      dist (coordinates 0 y) (coordinates 0 z) := by
  rw [dist_eq_norm, ← coordinates_sub hy hz, ← xNorm_zero_eq_normAmp]
  exact xNorm_le_coordinates (x_sub hy hz)

private theorem xNorm_sub_le {m : ℕ} {y z : Amp} (hy : X m y) (hz : X m z) :
    xNorm m (y - z) ≤ xNorm m y + xNorm m z := by
  have he : xWeight m (y - z) = xWeight m y - xWeight m z := by
    funext k
    simp [xWeight, weightedAmp, smul_sub]
  rw [xNorm, ← Boson.ampLp_norm (x_sub hy hz), he, Boson.ampLp_sub hy hz, xNorm, xNorm,
    ← Boson.ampLp_norm hy, ← Boson.ampLp_norm hz]
  exact norm_sub_le _ _

private theorem xNorm_two_le {y : Amp} (hy : X 3 y) {R : ℝ} (hR : 0 < R) :
    xNorm 2 y ≤ R ^ 2 * normAmp y + R⁻¹ * xNorm 3 y := by
  let low : Space3 → ℝ := fun k => if bracket k ≤ R then bracket k ^ 2 else 0
  let high : Space3 → ℝ := fun k => if bracket k ≤ R then 0 else bracket k ^ 2
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hset : MeasurableSet {k | bracket k ≤ R} :=
    measurableSet_le hb.measurable measurable_const
  have hlo : Measurable low := Measurable.ite hset (hb.measurable.pow_const _) measurable_const
  have hhi : Measurable high := Measurable.ite hset measurable_const (hb.measurable.pow_const _)
  have hp (k : Space3) : 0 ≤ bracket k := Real.sqrt_nonneg _
  obtain ⟨hl, hlb⟩ := weighted_amplitude_of_X (lower_X (n := 0) (by decide) hy).1
    hlo (B := R ^ 2) (by
      intro k
      by_cases hk : bracket k ≤ R
      · simpa [low, hk, abs_of_nonneg (pow_nonneg (hp k) _)] using
          pow_le_pow_left₀ (hp k) hk 2
      · simpa [low, hk] using sq_nonneg R)
  obtain ⟨hh, hhb⟩ := weighted_amplitude_of_X hy hhi (B := R⁻¹) (by
    intro k
    by_cases hk : bracket k ≤ R
    · simp [high, hk, mul_nonneg (inv_nonneg.mpr hR.le) (pow_nonneg (hp k) _)]
    · dsimp only [high]
      rw [ite_eq_right hk, abs_of_nonneg (pow_nonneg (hp k) _), ← div_eq_inv_mul,
        le_div_iff₀ hR, show bracket k ^ 3 = bracket k * bracket k ^ 2 by ring, mul_comm _ R]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hk) (pow_nonneg (hp k) _))
  have he : xWeight 2 y = weightedAmp y low + weightedAmp y high := by
    funext k
    by_cases hk : bracket k ≤ R <;> simp [xWeight, weightedAmp, low, high, hk]
  calc
    xNorm 2 y = ‖Boson.ampLp (weightedAmp y low) + Boson.ampLp (weightedAmp y high)‖ := by
      rw [xNorm, ← Boson.ampLp_norm (lower_X (n := 2) (by decide) hy).1, he,
        Boson.ampLp_add hl hh]
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [Boson.ampLp_norm hl, Boson.ampLp_norm hh, ← xNorm_zero_eq_normAmp y]
      exact add_le_add hlb hhb)

private theorem energyData_sub (c : Constants) (z w : Label) :
    energyData c (z - w) = energyData c z - energyData c w := by
  funext k
  simp only [energyData, Boson.amplitude_sub_label, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]

private theorem energyData_coordinates_continuous (c : Constants) :
    Continuous (fun z : Label => coordinates 0 (energyData c z)) := by
  let w := Boson.labelWeight 1
  let f := fun z : Label => Boson.weightAmp w (amplitude c.hbar z)
  let v := fun k : Space3 => Real.sqrt (c.hbar * ‖k‖) / w k
  have hw (k : Space3) : 0 < w k := by
    unfold w Boson.labelWeight
    positivity
  have hv : Measurable v :=
    (by fun_prop : Measurable (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖))).div
      (Boson.LabelBounds.measurable_labelWeight _)
  have hb (k : Space3) : |v k| ≤ Real.sqrt c.hbar * bracket k ^ 0 := by
    dsimp only [v]
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hw k).le), pow_zero, mul_one,
      div_le_iff₀ (hw k)]
    simpa [w] using Canonical.CarrierLabels.phaseBound c 0 k
  have he (z : Label) : energyData c z = weightedAmp (f z) v := by
    funext k
    simp only [f, Boson.weightAmp, weightedAmp, v, energyData, toEnergy]
    rw [Complex.coe_smul, smul_smul, div_mul_cancel₀ _ (hw k).ne']
  have hf (z : Label) : Amplitude (f z) := Boson.weighted_amplitude_valid 1 c.quantum z
  have hn (z : Label) : normAmp (energyData c z) ≤ Real.sqrt c.hbar * normAmp (f z) := by
    rw [he, ← xNorm_zero_eq_normAmp (f z)]
    exact (weighted_amplitude_of_X (x_zero_iff.mpr (hf z)) hv hb).2
  have hc : Continuous (fun z : Label => Boson.ampLp (f z)) :=
    Boson.weighted_amplitude_continuous 1 c.quantum
  have hdiff (z a : Label) : f (z - a) = f z - f a := by
    simp only [f, Boson.amplitude_sub_label, Boson.weightAmp_sub]
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun z => Real.sqrt c.hbar * dist (Boson.ampLp (f z)) (Boson.ampLp (f a)))
      (𝓝 a) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt c.hbar)).mul
      (tendsto_iff_dist_tendsto_zero.mp (hc.continuousAt (x := a)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => dist_nonneg) ?_
  · apply Eventually.of_forall
    intro z
    have h := coordinates_dist_le (Canonical.CarrierLabels.smoothLabels c z 0)
      (Canonical.CarrierLabels.smoothLabels c a 0)
    rw [xNorm_zero_eq_normAmp, ← energyData_sub] at h
    refine h.trans ((hn (z - a)).trans_eq ?_)
    rw [hdiff, ← Boson.ampLp_norm (Boson.amplitude_sub (hf z) (hf a)),
      Boson.ampLp_sub (hf z) (hf a), dist_eq_norm]

abbrev HistoryParameters (n : ℕ) := Fin n → Label × ℝ

/-- Histories and dates in their actual closed, signed stored waits. -/
def signedStrip {n : ℕ} (K : Set (HistoryParameters n)) (i : ℕ) :
    Set (HistoryParameters n × ℝ) :=
  {q | q.1 ∈ K ∧ q.2 ∈ uIcc 0 (waitTime (List.ofFn q.1) i)}

variable {n i : ℕ} {e : Canonical.Evolution C} {K : Set (HistoryParameters n)} {η : ℝ}

private theorem wait_eq (p : HistoryParameters n) (hi : i < n) :
    waitTime (List.ofFn p) i = (p ⟨i, hi⟩).2 := by
  simp [waitTime, List.getElem?_eq_getElem (by simpa using hi : i < (List.ofFn p).length)]

private theorem abs_le_of_mem_signed {t w : ℝ} (ht : t ∈ uIcc 0 w) :
    |t| ≤ |w| :=
  abs_le.mpr (uIcc_subset_Icc (abs_le.mp (by simpa only [abs_zero] using abs_nonneg w : |(0 : ℝ)| ≤ |w|))
    (abs_le.mp (le_refl |w|)) ht)

private theorem segment_local (hη : 0 < η) (hi : i < n) {p : HistoryParameters n}
    (hp : validStarts e (List.ofFn p) η) :
    ∃ T, |waitTime (List.ofFn p) i| < T ∧
      solves e.radius e.grad (Canonical.restart e (List.ofFn p) i)
        (Canonical.segment e (List.ofFn p) i) T ∧
      ∀ t, |t| ≤ T → xNorm 3 (Canonical.segment e (List.ofFn p) i t) ≤ e.bound * e.small := by
  have hi' : i < (List.ofFn p).length := by simpa using hi
  obtain ⟨hsm, δ, hδ, hsize, hsmall, hwait⟩ := hp ⟨i, hi'⟩
  have hδ' : δ ∈ Ioc 0 e.small := ⟨hδ, by linarith⟩
  have hw : |waitTime (List.ofFn p) i| < e.time / δ := by
    apply (lt_div_iff₀ hδ).mpr
    rw [wait_eq p hi]
    have he : |(p ⟨i, hi⟩).2| * δ + η ≤ e.time := by simpa using hwait
    linarith
  obtain ⟨hsol, _, hb⟩ := e.evolution _ δ hsm hsize hδ'
  refine ⟨e.time / δ, hw, hsol, fun t ht => ?_⟩
  have hX := (hsol.2 t (abs_le.mp ht)).2.1 6
  exact ((lower_X (n := 3) (by decide) hX).2.trans (hb t ht).1).trans
    (mul_le_mul_of_nonneg_left hδ'.2 (zero_le_one.trans e.positive.2.2.2.1))

private theorem solves_restrict {y : Amp} {u : ℝ → Amp} {s t : ℝ} (hst : s ≤ t)
    (h : solves e.radius e.grad y u t) : solves e.radius e.grad y u s :=
  ⟨h.1, fun r hr => h.2 r (Icc_subset_Icc (neg_le_neg hst) hst hr)⟩

private theorem segment_zero_continuous (he : OrbitStability e) (hη : 0 < η) (hi : i < n)
    (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η)
    (hy : ContinuousOn (fun p => coordinates 0 (Canonical.restart e (List.ofFn p) i)) K) :
    ContinuousOn (fun q => coordinates 0 (Canonical.segment e (List.ofFn q.1) i q.2))
      (signedStrip K i) := by
  obtain ⟨A, hA, hstab⟩ := he
  let y := fun p : HistoryParameters n => Canonical.restart e (List.ofFn p) i
  let u := fun p : HistoryParameters n => Canonical.segment e (List.ofFn p) i
  let M := e.bound * e.small
  intro a ha
  obtain ⟨T, hT, hsol, hM⟩ := segment_local hη hi (hK a.1 ha.1)
  have haT := (abs_le_of_mem_signed ha.2).trans_lt hT
  let l := 𝓝[signedStrip K i] a
  have ht : Tendsto (fun q : HistoryParameters n × ℝ => q.2) l (𝓝 a.2) :=
    continuous_snd.continuousAt.continuousWithinAt
  have hdate : ∀ᶠ q in l, |q.2| < T := (tendsto_order.mp
    (continuous_abs.continuousAt.tendsto.comp ht)).2 T haT
  have hyc : Tendsto (fun q : HistoryParameters n × ℝ => coordinates 0 (y q.1))
      l (𝓝 (coordinates 0 (y a.1))) :=
    (hy a.1 ha.1).tendsto.comp
      ((continuous_fst.continuousAt (x := a)).continuousWithinAt.tendsto_nhdsWithin
        (fun _ hq => hq.1))
  have htime : Tendsto (fun q : HistoryParameters n × ℝ => coordinates 0 (u a.1 q.2))
      l (𝓝 (coordinates 0 (u a.1 a.2))) :=
    (solves_coordinates_hasDerivAt hsol 0 a.2 (abs_le.mp haT.le)).continuousAt.tendsto.comp ht
  have hB (p : HistoryParameters n) (hp : p ∈ K) : X 0 (y p) := by
    exact (hK p hp ⟨i, by simpa using hi⟩).1 0
  let E := Real.exp (A * M * T)
  have hM₀ : 0 ≤ M := mul_nonneg (zero_le_one.trans e.positive.2.2.2.1) e.positive.2.1.le
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun q : HistoryParameters n × ℝ =>
      2 * (Real.sqrt (Fintype.card Component) *
        dist (coordinates 0 (y q.1)) (coordinates 0 (y a.1))) * E +
      dist (coordinates 0 (u a.1 q.2)) (coordinates 0 (u a.1 a.2))) l (𝓝 0) := by
    have h₁ := tendsto_iff_dist_tendsto_zero.mp hyc
    have h₂ := tendsto_iff_dist_tendsto_zero.mp htime
    simpa only [mul_zero, zero_mul, zero_add] using
      (((tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := Real.sqrt (Fintype.card Component))).mul h₁)).mul
        (tendsto_const_nhds (x := E))).add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => dist_nonneg) ?_
  · filter_upwards [self_mem_nhdsWithin (s := signedStrip K i) (a := a), hdate] with q hq hqT
    obtain ⟨S, hS, hsolve, _⟩ := segment_local hη hi (hK q.1 hq.1)
    have hqS := (abs_le_of_mem_signed hq.2).trans_lt hS
    have hmin : |q.2| ≤ min S T := le_min hqS.le hqT.le
    have hminbound : ∀ t, |t| ≤ min S T → xNorm 3 (u a.1 t) ≤ M :=
      fun t hs => hM t (hs.trans (min_le_right _ _))
    have hs := hstab (solves_restrict (min_le_left S T) hsolve)
      (solves_restrict (min_le_right S T) hsol) hminbound q.2 hmin
    have hX := (hsolve.2 q.2 (abs_le.mp hqS.le)).2.1 0
    have hX' := (hsol.2 q.2 (abs_le.mp hqT.le)).2.1 0
    have hinit := normAmp_sub_le_dist (hB q.1 hq.1) (hB a.1 ha.1)
    have hE : Real.exp (A * M * |q.2|) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqT.le (mul_nonneg hA.le hM₀))
    calc
      _ ≤ dist (coordinates 0 (u q.1 q.2)) (coordinates 0 (u a.1 q.2)) +
          dist (coordinates 0 (u a.1 q.2)) (coordinates 0 (u a.1 a.2)) := dist_triangle _ _ _
      _ ≤ _ := add_le_add
        ((coordinates_dist_le hX hX').trans ((xNorm_zero_eq_normAmp _).le.trans
          (hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hinit (by norm_num))
            hE (Real.exp_nonneg _) (by positivity))))) le_rfl

private theorem wait_continuous (hi : i < n) :
    Continuous (fun p : HistoryParameters n => waitTime (List.ofFn p) i) := by
  simp_rw [wait_eq _ hi]
  exact continuous_snd.comp (continuous_apply (⟨i, hi⟩ : Fin n))

private theorem restart_zero_continuous (he : OrbitStability e) (hη : 0 < η)
    (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η) (hi : i < n) :
    ContinuousOn (fun p => coordinates 0 (Canonical.restart e (List.ofFn p) i)) K := by
  induction i with
  | zero =>
    apply (energyData_coordinates_continuous c |>.comp
      (continuous_fst.comp (continuous_apply (⟨0, hi⟩ : Fin n)))).continuousOn.congr
    intro p _
    simp [Canonical.restart, Canonical.follow, List.getElem?_eq_getElem
      (by simpa using hi : 0 < (List.ofFn p).length)]
  | succ i ih =>
    have hi' : i < n := Nat.lt_of_succ_lt hi
    let close := fun p : HistoryParameters n => (p, waitTime (List.ofFn p) i)
    have hc : Continuous close := continuous_id.prodMk (wait_continuous hi')
    have hm : MapsTo close K (signedStrip K i) :=
      fun p hp => ⟨hp, right_mem_uIcc⟩
    have hu := (segment_zero_continuous he hη hi' hK (ih hi')).comp hc.continuousOn hm
    have hk : Continuous (fun p : HistoryParameters n =>
        coordinates 0 (energyData c (p ⟨i+1, hi⟩).1)) :=
      (energyData_coordinates_continuous c).comp
        (continuous_fst.comp (continuous_apply (⟨i+1, hi⟩ : Fin n)))
    apply (hu.add hk.continuousOn).congr
    intro p hp
    obtain ⟨T, ht, hs, _⟩ := segment_local hη hi' (hK p hp)
    have hX := (hs.2 _ (abs_le.mp ht.le)).2.1 0
    have hlen : i + 1 < (List.ofFn p).length := by simpa using hi
    simp only [Function.comp_apply, Pi.add_apply, close]
    rw [Geometry.restartSucc e hlen]
    simpa only [List.getElem_ofFn] using
      coordinates_add hX (Canonical.CarrierLabels.smoothLabels c (p ⟨i+1, hi⟩).1 0)

/-- Joint order-two continuity in the history parameters and actual dates,
including both signed endpoints and the zero-wait case. -/
theorem segment_continuousOn_signedStrip (he : OrbitStability e) (hη : 0 < η)
    (hi : i < n) (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η) :
    ContinuousOn (fun q => coordinates 2 (Canonical.segment e (List.ofFn q.1) i q.2))
      (signedStrip K i) := by
  let u := fun q : HistoryParameters n × ℝ => Canonical.segment e (List.ofFn q.1) i q.2
  let M := e.bound * e.small
  have hbound (q : HistoryParameters n × ℝ) (hq : q ∈ signedStrip K i) :
      SmoothEnergy (u q) ∧ xNorm 3 (u q) ≤ M := by
    obtain ⟨T, ht, hsol, hb⟩ := segment_local hη hi (hK q.1 hq.1)
    have hqT := (abs_le_of_mem_signed hq.2).trans ht.le
    exact ⟨(hsol.2 _ (abs_le.mp hqT)).2.1, hb _ hqT⟩
  have hc := segment_zero_continuous he hη hi hK (restart_zero_continuous he hη hK hi)
  intro a ha
  let l := 𝓝[signedStrip K i] a
  have h₀ := tendsto_iff_dist_tendsto_zero.mp (hc a ha).tendsto
  have hphys : Tendsto (fun q => normAmp (u q - u a)) l (𝓝 0) := by
    have hupper : Tendsto (fun q => Real.sqrt (Fintype.card Component) *
        dist (coordinates 0 (u q)) (coordinates 0 (u a))) l (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := Real.sqrt (Fintype.card Component))).mul h₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall fun _ => Real.sqrt_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin (s := signedStrip K i) (a := a)] with q hq
    exact normAmp_sub_le_dist ((hbound q hq).1 0) ((hbound a ha).1 0)
  change Tendsto (fun q => coordinates 2 (u q)) l (𝓝 (coordinates 2 (u a)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 1 + 4*M/ε
  have hM : 0 ≤ M := mul_nonneg (zero_le_one.trans e.positive.2.2.2.1) e.positive.2.1.le
  have hR : 0 < R := by dsimp [R]; positivity
  have htail : R⁻¹ * (M + M) < ε/2 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hR]
    dsimp [R]
    field_simp
    nlinarith
  have hlim : Tendsto (fun q => R ^ 2 * normAmp (u q - u a)) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := R ^ 2)).mul hphys
  have hlow := (tendsto_order.mp hlim).2 _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin (s := signedStrip K i) (a := a), hlow] with q hq hqlo
  obtain ⟨hXq, hBq⟩ := hbound q hq
  obtain ⟨hXa, hBa⟩ := hbound a ha
  have hb := xNorm_two_le (x_sub (hXq 3) (hXa 3)) hR
  have hs := (xNorm_sub_le (hXq 3) (hXa 3)).trans (add_le_add hBq hBa)
  exact ((coordinates_dist_le (hXq 2) (hXa 2)).trans (hb.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hR.le))))).trans_lt
      (by linarith)

/-- The same continuity holds when a reached state is read via its marked prefix. -/
theorem followAtDate_continuousOn_signedStrip (he : OrbitStability e) (hη : 0 < η)
    (hi : i < n) (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η) :
    ContinuousOn (fun q => coordinates 2
      (Canonical.follow e (atDate (List.ofFn q.1) i q.2))) (signedStrip K i) := by
  apply (segment_continuousOn_signedStrip he hη hi hK).congr
  intro q hq
  exact congrArg (coordinates 2) (Geometry.followAtDate e (by simpa using hi) hq.2)

/-- Time continuity for a single regular history, including both stored endpoints. -/
theorem segment_continuousOn_regular {d : History} (hd : Regular e d) (hi : i < d.length) :
    ContinuousOn (fun t => coordinates 2 (Canonical.segment e d i t))
      (uIcc 0 (waitTime d i)) := by
  obtain ⟨_, _, _, hsub, hs, _, _⟩ := regularWaitSolved e hd hi
  exact fun t ht =>
    (solves_coordinates_hasDerivAt hs 2 t (hsub ht)).continuousAt.continuousWithinAt

/-- The whole strip is compact, even for histories with varying signs and zero waits. -/
theorem isCompact_signedStrip (hK : IsCompact K) (hi : i < n) :
    IsCompact (signedStrip K i) := by
  let F := fun q : HistoryParameters n × ℝ => (q.1, q.2 * waitTime (List.ofFn q.1) i)
  have hF : Continuous F := continuous_fst.prodMk
    (continuous_snd.mul ((wait_continuous hi).comp continuous_fst))
  have hstrip : F '' (K ×ˢ Icc (0 : ℝ) 1) = signedStrip K i := by
    ext q
    have he (p : HistoryParameters n) :
        uIcc 0 (waitTime (List.ofFn p) i) =
          (fun s : ℝ => s * waitTime (List.ofFn p) i) '' Icc 0 1 := by
      rw [← segment_eq_uIcc, segment_eq_image']
      simp only [sub_zero, zero_add, smul_eq_mul]
    constructor
    · rintro ⟨⟨p, s⟩, hp, rfl⟩
      exact ⟨hp.1, he p ▸ ⟨s, hp.2, rfl⟩⟩
    · intro hq
      obtain ⟨s, hs, heq⟩ := (he q.1) ▸ hq.2
      exact ⟨(q.1, s), ⟨hq.1, hs⟩, Prod.ext rfl heq⟩
  rw [← hstrip]
  exact (hK.prod isCompact_Icc).image hF

/-- The reached order-two phase coordinates of a good family at signed
dates restricted to any closed date set. -/
theorem isCompact_reached_on_closed_dates (he : OrbitStability e) {D : Set History}
    (hD : GoodFamily e D) (hi : ∀ d ∈ D, i < d.length) {J : Set ℝ} (hJ : IsClosed J) :
    IsCompact {v : Phase | ∃ d ∈ D, ∃ t ∈ uIcc 0 (waitTime d i) ∩ J,
      coordinates 2 (Canonical.segment e d i t) = v} := by
  rcases hD with ⟨⟨n, K, hK, rfl⟩, ⟨η, hη, hvalid⟩, _⟩ | ⟨d, hd, rfl⟩
  · by_cases hempty : K = ∅
    · simp [hempty]
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hin : i < n := by
      simpa using hi (List.ofFn p) (mem_image_of_mem List.ofFn hp)
    have hv : ∀ q ∈ K, validStarts e (List.ofFn q) η :=
      fun q hq => hvalid _ (mem_image_of_mem List.ofFn hq)
    let F := fun q : HistoryParameters n × ℝ =>
      coordinates 2 (Canonical.segment e (List.ofFn q.1) i q.2)
    let S := signedStrip K i ∩ Prod.snd ⁻¹' J
    have heq : F '' S =
        {v : Phase | ∃ d ∈ List.ofFn '' K, ∃ t ∈ uIcc 0 (waitTime d i) ∩ J,
          coordinates 2 (Canonical.segment e d i t) = v} := by
      ext v
      constructor
      · rintro ⟨⟨q, t⟩, hq, rfl⟩
        exact ⟨List.ofFn q, mem_image_of_mem List.ofFn hq.1.1, t, ⟨hq.1.2, hq.2⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, t, ht, rfl⟩
        exact ⟨(q, t), ⟨⟨hq, ht.1⟩, ht.2⟩, rfl⟩
    rw [← heq]
    exact ((isCompact_signedStrip hK hin).inter_right (hJ.preimage continuous_snd))
      |>.image_of_continuousOn
        ((segment_continuousOn_signedStrip he hη hin hv).mono inter_subset_left)
  · have hc := segment_continuousOn_regular hd (hi d (mem_singleton d))
    have hcompact := (isCompact_uIcc.inter_right hJ).image_of_continuousOn
      (hc.mono inter_subset_left)
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.image] using hcompact

/-- The reached phase coordinates on the full signed waits of a good family
form a compact set in the order-two phase space. -/
theorem isCompact_reached_signed (he : OrbitStability e) {D : Set History}
    (hD : GoodFamily e D) (hi : ∀ d ∈ D, i < d.length) :
    IsCompact {v : Phase | ∃ d ∈ D, ∃ t ∈ uIcc 0 (waitTime d i),
      coordinates 2 (Canonical.segment e d i t) = v} := by
  simpa only [Set.inter_univ] using isCompact_reached_on_closed_dates he hD hi isClosed_univ

/-- Joint continuity applies to the common observation region, by restricting
the full signed strip. -/
theorem segment_continuousOn_common_dates (he : OrbitStability e) (hη : 0 < η)
    (hi : i < n) (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η) {J : Set ℝ}
    (hJ : ∀ p ∈ K, J ⊆ ScalarModel.interior (List.ofFn p) i) :
    ContinuousOn (fun q => coordinates 2 (Canonical.segment e (List.ofFn q.1) i q.2))
      (K ×ˢ J) :=
  (segment_continuousOn_signedStrip he hη hi hK).mono
    (fun q hq => ⟨hq.1, uIoo_subset_uIcc_self (hJ q.1 hq.1 hq.2)⟩)

/-- Compact common sets of observation dates give compact reached phase data. -/
theorem isCompact_reached_common (he : OrbitStability e) {D : Set History}
    (hD : GoodFamily e D) (hi : ∀ d ∈ D, i < d.length) {J : Set ℝ} (hJ : IsCompact J)
    (hcommon : ∀ d ∈ D, J ⊆ ScalarModel.interior d i) :
    IsCompact {v : Phase | ∃ d ∈ D, ∃ t ∈ J,
      coordinates 2 (Canonical.segment e d i t) = v} := by
  convert isCompact_reached_on_closed_dates he hD hi hJ.isClosed using 1
  ext v
  constructor
  · rintro ⟨d, hd, t, ht, rfl⟩
    exact ⟨d, hd, t, ⟨uIoo_subset_uIcc_self (hcommon d hd ht), ht⟩, rfl⟩
  · rintro ⟨d, hd, t, ht, rfl⟩
    exact ⟨d, hd, t, ht.2, rfl⟩

/-- The observation date projection in the canonical `Inside` contract. -/
theorem isCompact_reached_inside (he : OrbitStability e) {D : Set History} {J : Set Four}
    (hD : GoodFamily e D) (hJ : Inside D i J) :
    IsCompact {v : Phase | ∃ d ∈ D, ∃ t ∈ Prod.fst '' J,
      coordinates 2 (Canonical.segment e d i t) = v} :=
  isCompact_reached_common he hD (fun d hd => (hJ.2 d hd).1)
    (hJ.1.image continuous_fst) (fun d hd => (hJ.2 d hd).2)

end QG.Scalar.Fields.ReadingOrbit
