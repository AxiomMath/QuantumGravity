import QG.Scalar.Fields.Reconstruction.ReadingOrbit
import QG.Scalar.Geometry.Flow.ScaleSmooth
import QG.Scalar.Geometry.Flow.SolvedSmooth
import QG.Scalar.Geometry.Dirichlet.AuxOrbit
import QG.Scalar.Fields.Reconstruction.ReadingFields

/-! Joint continuity of actual weighted phase and metric jets at stored wait dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields.WaitJets
open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet ReadingOrbit

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

variable {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
variable {n i : ℕ} {K : Set (HistoryParameters n)} {η : ℝ}

private theorem xNorm_sub_le {m : ℕ} {y z : Amp} (hy : X m y) (hz : X m z) :
    xNorm m (y - z) ≤ xNorm m y + xNorm m z := by
  have he : xWeight m (y - z) = xWeight m y - xWeight m z := by
    funext k
    simp [xWeight, weightedAmp, smul_sub]
  rw [xNorm, ← Boson.ampLp_norm (x_sub hy hz), he, Boson.ampLp_sub hy hz, xNorm, xNorm,
    ← Boson.ampLp_norm hy, ← Boson.ampLp_norm hz]
  exact norm_sub_le _ _

private theorem xNorm_le_split {m : ℕ} {y : Amp} (hy : X (m+1) y) {R : ℝ} (hR : 0 < R) :
    xNorm m y ≤ R ^ m * xNorm 0 y + R⁻¹ * xNorm (m+1) y := by
  let low : Space3 → ℝ := fun k => if bracket k ≤ R then bracket k ^ m else 0
  let high : Space3 → ℝ := fun k => if bracket k ≤ R then 0 else bracket k ^ m
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hset : MeasurableSet {k | bracket k ≤ R} :=
    measurableSet_le hb.measurable measurable_const
  have hlo : Measurable low := Measurable.ite hset (hb.measurable.pow_const _) measurable_const
  have hhi : Measurable high := Measurable.ite hset measurable_const (hb.measurable.pow_const _)
  have hp (k : Space3) : 0 ≤ bracket k := Real.sqrt_nonneg _
  obtain ⟨hl, hlb⟩ := weighted_amplitude_of_X (lower_X (n := 0) (Nat.zero_le _) hy).1
    hlo (B := R ^ m) (by
      intro k
      by_cases hk : bracket k ≤ R
      · simpa [low, hk, abs_of_nonneg (pow_nonneg (hp k) _)] using
          pow_le_pow_left₀ (hp k) hk m
      · simpa [low, hk] using pow_nonneg hR.le m)
  obtain ⟨hh, hhb⟩ := weighted_amplitude_of_X hy hhi (B := R⁻¹) (by
    intro k
    by_cases hk : bracket k ≤ R
    · simp [high, hk, mul_nonneg (inv_nonneg.mpr hR.le) (pow_nonneg (hp k) _)]
    · dsimp only [high]
      rw [ite_eq_right hk, abs_of_nonneg (pow_nonneg (hp k) _), ← div_eq_inv_mul,
        le_div_iff₀ hR, pow_succ', mul_comm _ R]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hk) (pow_nonneg (hp k) _))
  have he : xWeight m y = weightedAmp y low + weightedAmp y high := by
    funext k
    by_cases hk : bracket k ≤ R <;> simp [xWeight, weightedAmp, low, high, hk]
  calc
    xNorm m y = ‖Boson.ampLp (weightedAmp y low) + Boson.ampLp (weightedAmp y high)‖ := by
      rw [xNorm, ← Boson.ampLp_norm (lower_X (Nat.le_succ _) hy).1, he,
        Boson.ampLp_add hl hh]
    _ ≤ _ := (norm_add_le _ _).trans
      (by rw [Boson.ampLp_norm hl, Boson.ampLp_norm hh]; exact add_le_add hlb hhb)

private theorem coordinates_continuousOn_of_bound {P : Type*} [TopologicalSpace P]
    {U : Set P} {y : P → Amp} {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ p ∈ U, SmoothEnergy (y p)) (hB : ∀ p ∈ U, xNorm (m+1) (y p) ≤ M)
    (h₂ : ContinuousOn (fun p => coordinates 2 (y p)) U) :
    ContinuousOn (fun p => coordinates m (y p)) U := by
  intro a ha
  let l := 𝓝[U] a
  have h₀ := tendsto_iff_dist_tendsto_zero.mp (h₂ a ha).tendsto
  have hphys : Tendsto (fun p => xNorm 0 (y p - y a)) l (𝓝 0) := by
    have hu : Tendsto (fun p => Real.sqrt (Fintype.card Component) *
        dist (coordinates 2 (y p)) (coordinates 2 (y a))) l (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := Real.sqrt (Fintype.card Component))).mul h₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => xNorm_nonneg _ _) ?_
    filter_upwards [self_mem_nhdsWithin (s := U) (a := a)] with p hp
    have h := x_sub (hX p hp 2) (hX a ha 2)
    rw [dist_eq_norm, ← coordinates_sub (hX p hp 2) (hX a ha 2)]
    exact (lower_X (n := 0) (by decide) h).2.trans (xNorm_le_coordinates h)
  change Tendsto (fun p => coordinates m (y p)) l (𝓝 (coordinates m (y a)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 1 + 4*M/ε
  have hR : 0 < R := by dsimp [R]; positivity
  have htail : R⁻¹ * (M + M) < ε/2 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hR]
    dsimp [R]
    field_simp
    nlinarith
  have hlim : Tendsto (fun p => R ^ m * xNorm 0 (y p - y a)) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := R ^ m)).mul hphys
  have hlow := (tendsto_order.mp hlim).2 _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin (s := U) (a := a), hlow] with p hp hlo
  have h := x_sub (hX p hp m) (hX a ha m)
  have hh := xNorm_le_split (x_sub (hX p hp (m+1)) (hX a ha (m+1))) hR
  have hs := (xNorm_sub_le (hX p hp (m+1)) (hX a ha (m+1))).trans (add_le_add (hB p hp) (hB a ha))
  rw [dist_eq_norm, ← coordinates_sub (hX p hp m) (hX a ha m)]
  exact (coordinates_norm_le_xNorm h).trans_lt (hh.trans_lt
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hR.le))).trans_lt
      (by linarith)))

private theorem wait_local (hη : 0 < η) (hi : i < n) {p : HistoryParameters n}
    (hp : validStarts e (List.ofFn p) η) :
    ∃ T, |waitTime (List.ofFn p) i| < T ∧
      solves e.radius e.grad (Canonical.restart e (List.ofFn p) i)
        (Canonical.segment e (List.ofFn p) i) T ∧
      RegularSlices.Reconstructs c e.lift (Canonical.segment e (List.ofFn p) i) T := by
  have hi' : i < (List.ofFn p).length := by simpa using hi
  obtain ⟨hsm, δ, hδ, hsize, hsmall, hwait⟩ := hp ⟨i, hi'⟩
  have hδ' : δ ∈ Ioc 0 e.small := ⟨hδ, by linarith⟩
  have hw : |waitTime (List.ofFn p) i| < e.time / δ := by
    apply (lt_div_iff₀ hδ).mpr
    rw [waitTime, List.getElem?_eq_getElem hi', Option.getD_some]
    exact (lt_add_of_pos_right _ hη).trans_le hwait
  exact ⟨e.time / δ, hw, (e.evolution _ δ hsm hsize hδ').1, e.regularSlices _ δ hsm hsize hδ'⟩

private theorem signed_subset_open {w T : ℝ} (hw : |w| < T) : uIcc 0 w ⊆ Ioo (-T) T := by
  have hT := (abs_nonneg w).trans_lt hw
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hw
  intro t ht
  exact ⟨(lt_min (neg_lt_zero.mpr hT) h₁).trans_le ht.1,
    ht.2.trans_lt (max_lt hT h₂)⟩

private theorem at_signed_has_solve (hη : 0 < η) (hi : i < n)
    (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η) {q : HistoryParameters n × ℝ}
    (hq : q ∈ signedStrip K i) :
    ∃ T, q.2 ∈ Ioo (-T) T ∧
      solves e.radius e.grad (Canonical.restart e (List.ofFn q.1) i)
        (Canonical.segment e (List.ofFn q.1) i) T ∧
      RegularSlices.Reconstructs c e.lift (Canonical.segment e (List.ofFn q.1) i) T := by
  obtain ⟨T, hw, hs, hr⟩ := wait_local hη hi (hK q.1 hq.1)
  exact ⟨T, signed_subset_open hw hq.2, hs, hr⟩

private theorem at_signed_inBall (hη : 0 < η) (hi : i < n)
    (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η) {q : HistoryParameters n × ℝ}
    (hq : q ∈ signedStrip K i) :
    inBall e.radius (Canonical.segment e (List.ofFn q.1) i q.2) ∧
      SmoothEnergy (Canonical.segment e (List.ofFn q.1) i q.2) := by
  obtain ⟨_, ht, hs, _⟩ := at_signed_has_solve hη hi hK hq
  exact ⟨(hs.2 _ (Ioo_subset_Icc_self ht)).1, (hs.2 _ (Ioo_subset_Icc_self ht)).2.1⟩

private theorem signed_eq_affine (w : ℝ) :
    uIcc 0 w = (fun s : ℝ => s * w) '' Icc 0 1 := by
  rw [← segment_eq_uIcc, segment_eq_image']
  simp only [sub_zero, zero_add, smul_eq_mul]

/-- Uniform data on actual marked prefixes supplies every higher weighted norm
for the reached phases on the full signed strip. -/
theorem segment_coordinates_continuousOn (he : OrbitStability e) (hη : 0 < η)
    (hi : i < n) (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η)
    (hm : ∀ m, ∃ B, ∀ p ∈ K, ∀ h, Mark (List.ofFn p) h → uniformData m B (Canonical.follow e h))
    (m : ℕ) :
    ContinuousOn (fun q => coordinates m (Canonical.segment e (List.ofFn q.1) i q.2))
      (signedStrip K i) := by
  obtain ⟨B, hB⟩ := hm (m+1)
  apply coordinates_continuousOn_of_bound (M := max B 0) (le_max_right _ _)
    (fun _ hq => (at_signed_inBall hη hi hK hq).2) _
    (segment_continuousOn_signedStrip he hη hi hK)
  intro q hq
  obtain ⟨s, hs, hdate⟩ := (signed_eq_affine (waitTime (List.ofFn q.1) i)) ▸ hq.2
  have hi' : i < (List.ofFn q.1).length := by simpa using hi
  rw [← hdate, ← followPrefixAt e hi']
  exact ((hB q.1 hq.1 _ (Or.inr ⟨i, hi', s, hs, rfl⟩)).1).trans (le_max_left _ _)

private theorem word_coordinates_continuousOn {P : Type*} [TopologicalSpace P]
    {U : Set P} {y : P → Amp} (hS : ∀ x ∈ U, SmoothEnergy (y x))
    (hC : ∀ m, ContinuousOn (fun x => coordinates m (y x)) U)
    (m : ℕ) {l : ℕ} (a : Fin l → Axis) :
    ContinuousOn (fun x => coordinates m (spatialWord a (y x))) U := by
  induction l generalizing m with
  | zero => simpa only [spatialWord_zero] using hC m
  | succ l ih =>
    apply ((scaleAxis (a 0)).continuous.comp_continuousOn (ih (m + 1) (Fin.tail a))).congr
    intro x hx
    exact coordinates_spatialAxis (spatialWord_bound (m + 1) _ (hS x hx (m + 1 + l))).1 (a 0)

/-- The physical gradient preserves continuity in the weighted scale, even when
the parameter topology is not given by a single norm. -/
theorem grad_coordinates_continuousOn {P : Type*} [TopologicalSpace P]
    {B : StationaryEnergy c} (G : PhaseGradient B) {U : Set P} {y : P → Amp}
    (hS : ∀ x ∈ U, inBall G.radius (y x) ∧ SmoothEnergy (y x))
    (hC : ∀ m, ContinuousOn (fun x => coordinates m (y x)) U)
    (m : ℕ) : ContinuousOn (fun x => coordinates m (G.grad (y x))) U := by
  classical
  let F := physicalRiesz ∘ G.load
  have hF : AnalyticOnNhd ℝ F (Metric.ball 0 G.radius) :=
    fun x hx => (physicalRiesz.analyticAt _).comp (G.analytic x hx)
  have hball : MapsTo (fun x => coordinates 2 (y x)) U (Metric.ball 0 G.radius) :=
    fun x hx => G.coordinates_mem (hS x hx).1
  have hs (x : P) (hx : x ∈ U) := G.grad_smoothEnergy (hS x hx).1 (hS x hx).2
  have hW (l : ℕ) (a : Fin l → Axis) :
      ContinuousOn (fun x => coordinates 2 (spatialWord a (G.grad (y x)))) U := by
    have hterm (p : OrderedFinpartition l) :
        ContinuousOn (fun x => coordinates 2 (G.jet (y x) (blockWords a (y x) p))) U := by
      have hd := ((hF.iteratedFDeriv p.length).continuousOn).comp (hC 2) hball
      have hw : ContinuousOn (fun x j => coordinates 2 (blockWords a (y x) p j)) U :=
        continuousOn_pi.mpr (fun j => word_coordinates_continuousOn
          (fun x hx => (hS x hx).2) hC 2 (a ∘ p.emb j))
      apply (continuous_eval.comp_continuousOn (hd.prodMk hw)).congr
      intro x hx
      exact G.coordinates_jet (hS x hx).1 _
    exact (continuousOn_finsetSum _ (fun p _ => hterm p)).congr
      (fun x hx => G.spatial_chain (hS x hx).1 (hS x hx).2 a)
  have hAll (m : ℕ) : ∀ l (a : Fin l → Axis),
      ContinuousOn (fun x => coordinates m (spatialWord a (G.grad (y x)))) U := by
    induction m with
    | zero =>
      intro l a
      apply (scaleBase.continuous.comp_continuousOn
        (scaleBase.continuous.comp_continuousOn (hW l a))).congr
      intro x hx
      have h₁ := (spatialWord_bound 1 a (hs x hx (1 + l))).1
      have h₂ := (spatialWord_bound 2 a (hs x hx (2 + l))).1
      exact (coordinates_lower (m := 0) h₁).trans (congrArg scaleBase (coordinates_lower (m := 1) h₂))
    | succ m ih =>
      intro l a
      have h₀ := scaleBase.continuous.comp_continuousOn (ih l a)
      have hAxis (j : Axis) : ContinuousOn
          (fun x => scaleAxisLift j (coordinates m (spatialAxis j (spatialWord a (G.grad (y x)))))) U := by
        simpa only [Function.comp_def, spatialWord_cons] using
          (scaleAxisLift j).continuous.comp_continuousOn (ih (l + 1) (Fin.cons j a))
      apply (h₀.add (continuousOn_finsetSum _ (fun j _ => hAxis j))).congr
      intro x hx
      exact coordinates_succ (spatialWord_bound (m + 1) a (hs x hx (m + 1 + l))).1
  simpa only [spatialWord_zero] using hAll m 0 Fin.elim0

private def translationCLM (r : Space3) : Phase →L[ℝ] Phase :=
  mulPhase (w := fun k => cis ⟪k,r⟫_ℝ) (by unfold cis; fun_prop)
    (R := 1) (fun _ => (Complex.norm_exp_I_mul_ofReal _).le)

private theorem translate_coordinate {m : ℕ} {y : Amp} (hy : X m y) (r : Space3) :
    coordinates m (DS.translate (-r) y) = translationCLM r (coordinates m y) := by
  have hx := X_translate hy (-r)
  funext i
  apply Lp.ext
  have hcoe (v : Amp) (hv : X m v) : ⇑(coordinates m v i) =ᵐ[volume] fun k => xWeight m v k i := by
    rw [coordinates, dite_eq_left (hv.1 i)]
    exact (hv.1 i).coeFn_toLp
  have hmul : ⇑(translationCLM r (coordinates m y) i) =ᵐ[volume]
      fun k => cis ⟪k,r⟫_ℝ * coordinates m y i k :=
    mulPhase_ae _ _ _ _
  filter_upwards [hcoe _ hx, hcoe _ hy, hmul] with k hk hyk hkmul
  rw [hk, hkmul, hyk]
  simp only [xWeight, weightedAmp, DS.translate, inner_neg_right, neg_neg, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul]
  ring

/-- Weighted translation coordinates are jointly continuous in the underlying
parameter and in the actual spatial argument. -/
theorem translate_coordinates_continuousOn {P : Type*} [TopologicalSpace P]
    {U : Set P} {y : P → Amp} (hS : ∀ x ∈ U, SmoothEnergy (y x)) (m : ℕ)
    (hC : ContinuousOn (fun x => coordinates m (y x)) U) :
    ContinuousOn (fun q : P × Space3 => coordinates m (DS.translate (-q.2) (y q.1)))
      (U ×ˢ univ) := by
  intro a ha
  let l := 𝓝[U ×ˢ (univ : Set Space3)] a
  have h₁ : Tendsto (fun q : P × Space3 => coordinates m (y q.1)) l
      (𝓝 (coordinates m (y a.1))) :=
    ((hC.comp continuous_fst.continuousOn (fun _ hq => hq.1)) a ha).tendsto
  have hfixed : Continuous (fun q : P × Space3 => coordinates m (DS.translate (-q.2) (y a.1))) :=
    (contDiff_coordinates_translate_neg (hS a.1 ha.1) m 0).continuous.comp continuous_snd
  have h₂ : Tendsto (fun q : P × Space3 => coordinates m (DS.translate (-q.2) (y a.1))) l
      (𝓝 (coordinates m (DS.translate (-a.2) (y a.1)))) :=
    hfixed.continuousAt.continuousWithinAt
  have hu : Tendsto (fun q : P × Space3 =>
      dist (coordinates m (y q.1)) (coordinates m (y a.1)) +
      dist (coordinates m (DS.translate (-q.2) (y a.1)))
        (coordinates m (DS.translate (-a.2) (y a.1)))) l (𝓝 0) := by
    simpa only [zero_add] using
      (tendsto_iff_dist_tendsto_zero.mp h₁).add (tendsto_iff_dist_tendsto_zero.mp h₂)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin (s := U ×ˢ (univ : Set Space3)) (a := a)] with q hq
  have hx := hS q.1 hq.1 m
  have haX := hS a.1 ha.1 m
  have hb : ‖translationCLM q.2‖ ≤ 1 := mulPhase_opNorm _ _
  refine (dist_triangle _ (coordinates m (DS.translate (-q.2) (y a.1))) _).trans
    (add_le_add ?_ le_rfl)
  rw [translate_coordinate hx, translate_coordinate haX, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((translationCLM q.2).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _))

/-- Stationary translation covariance expresses the actual metric at any
spatial point by evaluation at the origin on the translated physical phase. -/
theorem metric_at_translated_origin (B : StationaryEnergy c) {y : Amp}
    (hy : inBall B.radius y) (hs : SmoothEnergy y) (r : Space3) :
    Fields.strongReadingMetric B (coordinates 2 (DS.translate (-r) y)) 0 =
      liftMetric c y (B.lift y) r := by
  rw [Fields.strongReadingMetric_eq B (smoothEnergy_translate hs _)]
  have hLift : B.lift (DS.translate (-r) y) = shiftAuxFields r (B.lift y) := by
    simp only [StationaryEnergy.lift, B.graph_translate hy r, realizeAux_shift]
  rw [hLift]
  unfold liftMetric
  have hmetric : spatialMetric c (DS.translate (-r) y) (shiftAuxFields r (B.lift y)) 0 =
      spatialMetric c y (B.lift y) r := by
    ext a b
    simp only [spatialMetric, Matrix.of_apply, shiftAuxFields, position_translate_neg, zero_add]
  rw [hmetric]
  simp only [shiftAuxFields, zero_add]

private theorem inBall_translate {R : ℝ} {y : Amp} (hy : inBall R y) (r : Space3) :
    inBall R (DS.translate (-r) y) :=
  ⟨X_translate hy.1 _, (xNorm_translate 2 (-r) y).trans_lt hy.2⟩

private theorem smoothEnergy_vectorField {y : Amp} (hy : SmoothEnergy y) :
    SmoothEnergy (vectorField y) :=
  fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_smooth m j hy).1)).1

private def translatedPhase (f : ℝ → Amp) (m : ℕ) (p : Four) : Phase :=
  coordinates m (DS.translate (-p.2) (f p.1))

private def phaseDir {B : StationaryEnergy c} (G : PhaseGradient B) (m : ℕ)
    (j : Index) (y : Amp) : Phase :=
  Fin.cases (coordinates m (vectorField (G.grad y))) (fun j => -coordinates m (spatialAxis j y)) j

private theorem vectorField_translate (r : Space3) (y : Amp) :
    vectorField (DS.translate (-r) y) = DS.translate (-r) (vectorField y) := by
  funext k a
  simp only [vectorField, DS.translate, Pi.smul_apply, smul_eq_mul]
  ring

private theorem phase_ray_hasDerivAt {B : StationaryEnergy c} (G : PhaseGradient B)
    {s T : ℝ} (hR : s ≤ G.radius) {y : Amp} {f : ℝ → Amp}
    (hsol : solves s G.grad y f T) {p : Four} (hp : p.1 ∈ Ioo (-T) T)
    (m : ℕ) (j : Index) :
    HasDerivAt (fun t : ℝ => translatedPhase f m (p + t • unit4 j))
      (phaseDir G m j (DS.translate (-p.2) (f p.1))) 0 := by
  have hpc := Ioo_subset_Icc_self hp
  have hy₀ := (hsol.2 _ hpc).1
  have hy : inBall G.radius (f p.1) := ⟨hy₀.1, hy₀.2.trans_le hR⟩
  have hS := (hsol.2 _ hpc).2.1
  refine Fin.cases ?_ (fun j => ?_) j
  · have h := (translationCLM p.2).hasFDerivAt.comp_hasDerivAt p.1
      (solves_coordinates_hasDerivAt hsol m p.1 hpc)
    have hs := h.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add p.1) (by simp)
    have hV : X m (vectorField (G.grad (f p.1))) :=
      smoothEnergy_vectorField (G.grad_smoothEnergy hy hS) m
    have hY : X m (vectorField (G.grad (DS.translate (-p.2) (f p.1)))) :=
      smoothEnergy_vectorField
        (G.grad_smoothEnergy (inBall_translate hy p.2) (smoothEnergy_translate hS _)) m
    have hvel : translationCLM p.2 (coordinates m (vectorField (G.grad (f p.1)))) =
        coordinates m (vectorField (G.grad (DS.translate (-p.2) (f p.1)))) := by
      rw [← translate_coordinate hV, ← vectorField_translate]
      apply SmallBranch.coordinates_congr (by rw [vectorField_translate]; exact X_translate hV _) hY
      exact (G.grad_translate hy p.2).symm.mono (fun k hk => by
        funext a
        simp only [vectorField, hk])
    have hDate : ∀ᶠ t : ℝ in 𝓝 0, p.1 + t ∈ Icc (-T) T := by
      have hcont : ContinuousAt (fun t : ℝ => p.1 + t) 0 :=
        continuous_const.add continuous_id |>.continuousAt
      exact (hcont.eventually (isOpen_Ioo.mem_nhds (by simpa only [add_zero] using hp))).mono
        (fun _ ht => Ioo_subset_Icc_self ht)
    rw [one_smul, hvel] at hs
    apply hs.congr_of_eventuallyEq
    filter_upwards [hDate] with t ht
    change translatedPhase f m (p + t • unit4 0) =
      translationCLM p.2 (coordinates m (f (p.1 + t)))
    simp only [translatedPhase, unit4, Fin.cases_zero, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, smul_zero, add_zero]
    exact translate_coordinate ((hsol.2 _ ht).2.1 m) _
  · let z := DS.translate (-p.2) (f p.1)
    have h := (spatialAxis_smooth m j (smoothEnergy_translate hS (-p.2))).2
    have h' := h.scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
    change HasDerivAt _ (-coordinates m (spatialAxis j z)) 0
    simp only [neg_one_smul] at h'
    apply h'.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro t
    change translatedPhase f m (p + t • unit4 j.succ) =
      coordinates m (DS.translate ((-t) • axis j) z)
    simp only [translatedPhase, unit4, Fin.cases_succ, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, neg_smul, z,
      QG.Canonical.BH.FractionSymbol.translate_add, neg_add_rev]

private def firstDirection {B : StationaryEnergy c} (G : PhaseGradient B)
    (j : Index) (z : Phase × Phase) : Phase :=
  let F := physicalRiesz ∘ G.load
  Fin.cases (scaleHamiltonian (scaleBase (F z.1) +
    ∑ k : Axis, scaleAxisLift k (fderiv ℝ F z.1 (scaleAxis k z.2))))
    (fun k => -scaleAxis k z.2) j

private theorem firstDirection_eq {B : StationaryEnergy c} (G : PhaseGradient B) {y : Amp}
    (hy : inBall G.radius y) (hs : SmoothEnergy y) (j : Index) :
    firstDirection G j (coordinates 2 y, coordinates 3 y) = phaseDir G 2 j y := by
  refine Fin.cases ?_ (fun j => ?_) j
  · change scaleHamiltonian (scaleBase (physicalRiesz (G.load (coordinates 2 y))) +
      ∑ k : Axis, scaleAxisLift k (fderiv ℝ (physicalRiesz ∘ G.load)
        (coordinates 2 y) (scaleAxis k (coordinates 3 y)))) = coordinates 2 (vectorField (G.grad y))
    have hgrad : coordinates 2 (G.grad y) = physicalRiesz (G.load (coordinates 2 y)) :=
      coordinates_loadAmplitude _
    rw [coordinates_vectorField (G.grad_smoothEnergy hy hs 3),
      coordinates_succ (G.grad_smoothEnergy hy hs 3), hgrad]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [← coordinates_spatialAxis (hs 3) j, (G.grad_spatialAxis hy hs j).2,
      G.coordinates_linearization hy]
  · change -scaleAxis j (coordinates 3 y) = -coordinates 2 (spatialAxis j y)
    rw [coordinates_spatialAxis (hs 3)]

private theorem firstDirection_smooth {B : StationaryEnergy c} (G : PhaseGradient B)
    {z : Phase × Phase} (hz : z.1 ∈ Metric.ball 0 G.radius) (j : Index) :
    ContDiffAt ℝ ∞ (firstDirection G j) z := by
  let F := physicalRiesz ∘ G.load
  have hF : AnalyticAt ℝ F z.1 := (physicalRiesz.analyticAt _).comp (G.analytic _ hz)
  have h₁ : ContDiffAt ℝ ∞ (fun z : Phase × Phase => F z.1) z :=
    hF.contDiffAt.comp z contDiffAt_fst
  have h₂ : ContDiffAt ℝ ∞ (fun z : Phase × Phase => fderiv ℝ F z.1) z :=
    hF.fderiv.contDiffAt.comp z contDiffAt_fst
  have hAxis (k : Axis) : ContDiffAt ℝ ∞ (fun z : Phase × Phase => scaleAxis k z.2) z :=
    (scaleAxis k).contDiff.contDiffAt.comp z contDiffAt_snd
  refine Fin.cases ?_ (fun k => (hAxis k).neg) j
  change ContDiffAt ℝ ∞ (fun z : Phase × Phase =>
    scaleHamiltonian (scaleBase (F z.1) +
      ∑ k : Axis, scaleAxisLift k (fderiv ℝ F z.1 (scaleAxis k z.2)))) z
  have hterm (k : Axis) : ContDiffAt ℝ ∞ (fun z : Phase × Phase =>
      scaleAxisLift k (fderiv ℝ F z.1 (scaleAxis k z.2))) z :=
    (scaleAxisLift k).contDiff.contDiffAt.comp z (h₂.clm_apply (hAxis k))
  exact scaleHamiltonian.contDiff.contDiffAt.comp z
    ((scaleBase.contDiff.contDiffAt.comp z h₁).add
      (ContDiffAt.sum (s := Finset.univ) (fun k _ => hterm k)))

private def metricOrigin (B : StationaryEnergy c) (a b : Index) (z : Phase) : ℝ :=
  Fields.strongReadingMetric B z 0 a b

private def firstMetric {B : StationaryEnergy c} (G : PhaseGradient B)
    (a b j : Index) (z : Phase × Phase) : ℝ :=
  fderiv ℝ (metricOrigin B a b) z.1 (firstDirection G j z)

private theorem firstMetric_smooth {B : StationaryEnergy c} (G : PhaseGradient B)
    {z : Phase × Phase} (hz : z.1 ∈ Metric.ball 0 G.radius) (a b j : Index) :
    ContDiffAt ℝ ∞ (firstMetric G a b j) z := by
  have h : ContDiffAt ℝ ∞ (metricOrigin B a b) z.1 :=
    Fields.strongReadingMetric_contDiffAt B (Metric.ball_subset_ball G.subset hz) 0 a b
  have hd : ContDiffAt ℝ ∞ (fun z : Phase × Phase => fderiv ℝ (metricOrigin B a b) z.1) z :=
    (h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp z contDiffAt_fst
  exact hd.clm_apply (firstDirection_smooth G hz j)

private theorem line_hasDerivAt (p v : Four) :
    HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p

private theorem line_eventually_mem {U : Set ℝ} (hU : IsOpen U) {p : Four}
    (hp : p.1 ∈ U) (j : Index) :
    ∀ᶠ t : ℝ in 𝓝 0, (p + t • unit4 j).1 ∈ U := by
  have hc : Continuous (fun t : ℝ => (p + t • unit4 j).1) := by fun_prop
  exact hc.continuousAt.eventually (hU.mem_nhds (by simpa only [zero_smul, add_zero] using hp))

private theorem metric_ray_eq {B : StationaryEnergy c} (G : PhaseGradient B)
    {s T : ℝ} (hr : s ≤ G.radius) {y : Amp} {f : ℝ → Amp}
    (hs : solves s G.grad y f T) {p : Four} (hp : p.1 ∈ Ioo (-T) T) (a b j : Index) :
    (fun t : ℝ => metricOrigin B a b (translatedPhase f 2 (p + t • unit4 j))) =ᶠ[𝓝 0]
      (fun t : ℝ => metricPath c B.lift f (p + t • unit4 j) a b) := by
  filter_upwards [line_eventually_mem isOpen_Ioo hp j] with t ht
  have h := hs.2 _ (Ioo_subset_Icc_self ht)
  exact congrFun (congrFun (metric_at_translated_origin B
    ⟨h.1.1, h.1.2.trans_le (hr.trans G.subset)⟩ h.2.1 _) a) b

private theorem metric_d4_eq {B : StationaryEnergy c} (G : PhaseGradient B)
    {s T : ℝ} (hr : s ≤ G.radius) {y : Amp} {f : ℝ → Amp}
    (hs : solves s G.grad y f T) {I : Set ℝ} (hI : IsOpen I)
    (hTI : Icc (-T) T ⊆ I) (hsm : RegularSlices.SmoothFields B.lift f I)
    {p : Four} (hp : p.1 ∈ Ioo (-T) T) (a b j : Index) :
    d4 (fun w => metricPath c B.lift f w a b) j p =
      firstMetric G a b j (translatedPhase f 2 p, translatedPhase f 3 p) := by
  let g := fun w => metricPath c B.lift f w a b
  have hMain : ContDiffAt ℝ ∞ g p := (hsm.metric c a b).contDiffAt
    ((hI.prod isOpen_univ).mem_nhds ⟨hTI (Ioo_subset_Icc_self hp), mem_univ _⟩)
  have hGp := hMain.differentiableAt (by simp)
  have hd := hGp.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_hasDerivAt p (unit4 j)) (by simp)
  have h := hs.2 _ (Ioo_subset_Icc_self hp)
  have hy : inBall G.radius (f p.1) := ⟨h.1.1, h.1.2.trans_le hr⟩
  have hyt := inBall_translate hy p.2
  have ht := smoothEnergy_translate h.2.1 (-p.2)
  have hF : DifferentiableAt ℝ (metricOrigin B a b) (translatedPhase f 2 p) :=
    (Fields.strongReadingMetric_contDiffAt B
      (Metric.ball_subset_ball G.subset (G.coordinates_mem hyt)) 0 a b).differentiableAt (by simp)
  have he := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 (phase_ray_hasDerivAt G hr hs hp 2 j) (by simp)
  have hval := hd.unique (he.congr_of_eventuallyEq (metric_ray_eq G hr hs hp a b j).symm)
  change fderiv ℝ g p (unit4 j) = _
  rw [hval]
  change fderiv ℝ (metricOrigin B a b) (translatedPhase f 2 p)
      (phaseDir G 2 j (DS.translate (-p.2) (f p.1))) =
    fderiv ℝ (metricOrigin B a b) (translatedPhase f 2 p)
      (firstDirection G j (coordinates 2 (DS.translate (-p.2) (f p.1)),
        coordinates 3 (DS.translate (-p.2) (f p.1))))
  rw [firstDirection_eq G hyt ht]

private theorem metric_d4_d4_eq {B : StationaryEnergy c} (G : PhaseGradient B)
    {s T : ℝ} (hr : s ≤ G.radius) {y : Amp} {f : ℝ → Amp}
    (hs : solves s G.grad y f T) {I : Set ℝ} (hI : IsOpen I)
    (hTI : Icc (-T) T ⊆ I) (hsm : RegularSlices.SmoothFields B.lift f I)
    {p : Four} (hp : p.1 ∈ Ioo (-T) T) (a b j k : Index) :
    d4 (fun w => d4 (fun w => metricPath c B.lift f w a b) k w) j p =
      fderiv ℝ (firstMetric G a b k) (translatedPhase f 2 p, translatedPhase f 3 p)
        (phaseDir G 2 j (DS.translate (-p.2) (f p.1)),
          phaseDir G 3 j (DS.translate (-p.2) (f p.1))) := by
  let g := fun w => metricPath c B.lift f w a b
  have hGp : ContDiffAt ℝ ∞ g p := (hsm.metric c a b).contDiffAt
    ((hI.prod isOpen_univ).mem_nhds ⟨hTI (Ioo_subset_Icc_self hp), mem_univ _⟩)
  have hdg : ContDiffAt ℝ ∞ (fun w => d4 g k w) p :=
    (hGp.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have hd := (hdg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_hasDerivAt p (unit4 j)) (by simp)
  have h := hs.2 _ (Ioo_subset_Icc_self hp)
  have hy : inBall G.radius (f p.1) := ⟨h.1.1, h.1.2.trans_le hr⟩
  let z : Phase × Phase := (translatedPhase f 2 p, translatedPhase f 3 p)
  have hF : ContDiffAt ℝ ∞ (firstMetric G a b k) z :=
    firstMetric_smooth G (z := z) (G.coordinates_mem (inBall_translate hy p.2)) a b k
  let Q := fun u : ℝ => p + u • unit4 j
  let Z := fun q : Four => (translatedPhase f 2 q, translatedPhase f 3 q)
  have hlin : HasDerivAt (Z ∘ Q)
      (phaseDir G 2 j (DS.translate (-p.2) (f p.1)),
        phaseDir G 3 j (DS.translate (-p.2) (f p.1))) 0 :=
    (phase_ray_hasDerivAt G hr hs hp 2 j).prodMk (phase_ray_hasDerivAt G hr hs hp 3 j)
  have he := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin
    (show z = (Z ∘ Q) 0 by simp only [z, Z, Q, Function.comp_apply, zero_smul, add_zero])
  have hEq : ((fun w => d4 g k w) ∘ Q) =ᶠ[𝓝 0] firstMetric G a b k ∘ (Z ∘ Q) := by
    filter_upwards [line_eventually_mem isOpen_Ioo hp j] with u hu
    exact metric_d4_eq G hr hs hI hTI hsm (p := Q u) hu a b k
  exact hd.unique (he.congr_of_eventuallyEq hEq)

private theorem phaseDir_continuousOn {P : Type*} [TopologicalSpace P]
    {B : StationaryEnergy c} (G : PhaseGradient B) {U : Set P} {y : P → Amp}
    (hS : ∀ x ∈ U, inBall G.radius (y x) ∧ SmoothEnergy (y x))
    (hC : ∀ m, ContinuousOn (fun x => coordinates m (y x)) U) (m : ℕ) (j : Index) :
    ContinuousOn (fun x => phaseDir G m j (y x)) U := by
  refine Fin.cases ?_ (fun k => ?_) j
  · apply (scaleHamiltonian.continuous.comp_continuousOn
      (grad_coordinates_continuousOn G hS hC (m + 1))).congr
    intro x hx
    exact coordinates_vectorField (G.grad_smoothEnergy (hS x hx).1 (hS x hx).2 (m+1))
  · apply ((scaleAxis k).continuous.comp_continuousOn (hC (m+1))).neg.congr
    intro x hx
    exact congrArg Neg.neg (coordinates_spatialAxis ((hS x hx).2 (m+1)) k)

/-- History parameters and spacetime points with time in the actual stored wait. -/
def storedSpacetime {n : ℕ} (K : Set (HistoryParameters n)) (i : ℕ) :
    Set (HistoryParameters n × Four) :=
  {q | (q.1, q.2.1) ∈ signedStrip K i}

/-- On the actual stationary Hamiltonian branch, every metric entry and every
ordered spacetime jet through order two is jointly continuous on the stored waits.
The positive restart margin places the stored endpoints strictly inside solves. -/
theorem waitMetric_jet_continuousOn {B : StationaryEnergy c} (G : PhaseGradient B)
    (hr : e.radius ≤ G.radius) (hg : e.grad = G.grad) (hl : e.lift = B.lift)
    (he : OrbitStability e) (hη : 0 < η) (hi : i < n)
    (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η)
    (hm : ∀ m, ∃ B', ∀ p ∈ K, ∀ h, Mark (List.ofFn p) h →
      uniformData m B' (Canonical.follow e h))
    (a b : Index) (indices : List Index) (hindices : indices.length ≤ 2) :
    ContinuousOn (fun q => jet4 (fun w => Canonical.waitMetric e (List.ofFn q.1) i w a b)
      indices q.2) (storedSpacetime K i) := by
  let y (q : HistoryParameters n × Four) :=
    DS.translate (-q.2.2) (Canonical.segment e (List.ofFn q.1) i q.2.1)
  let U := storedSpacetime K i
  let z (q : HistoryParameters n × Four) := (coordinates 2 (y q), coordinates 3 (y q))
  have hS (q : HistoryParameters n × Four) (hq : q ∈ U) :
      inBall G.radius (y q) ∧ SmoothEnergy (y q) := by
    have h := at_signed_inBall hη hi hK (q := (q.1,q.2.1)) hq
    exact ⟨inBall_translate ⟨h.1.1, h.1.2.trans_le hr⟩ _, smoothEnergy_translate h.2 _⟩
  have hC (m : ℕ) : ContinuousOn (fun q => coordinates m (y q)) U := by
    let u := fun q : HistoryParameters n × ℝ => Canonical.segment e (List.ofFn q.1) i q.2
    have hSmooth (q : HistoryParameters n × ℝ) (hq : q ∈ signedStrip K i) :
        SmoothEnergy (u q) := (at_signed_inBall hη hi hK hq).2
    have hc := translate_coordinates_continuousOn (y := u) hSmooth m
      (segment_coordinates_continuousOn he hη hi hK hm m)
    let F : HistoryParameters n × Four → (HistoryParameters n × ℝ) × Space3 :=
      fun q => ((q.1, q.2.1), q.2.2)
    have hF : Continuous F := by fun_prop
    have hMap : MapsTo F U (signedStrip K i ×ˢ univ) :=
      fun _ hq => ⟨hq, mem_univ _⟩
    simpa only [F, u, y, Function.comp_def] using hc.comp hF.continuousOn hMap
  have hz : ContinuousOn z U := (hC 2).prodMk (hC 3)
  have hsol (q : HistoryParameters n × Four) (hq : q ∈ U) :
      ∃ T I, q.2.1 ∈ Ioo (-T) T ∧ IsOpen I ∧ Icc (-T) T ⊆ I ∧
        solves e.radius G.grad (Canonical.restart e (List.ofFn q.1) i)
          (Canonical.segment e (List.ofFn q.1) i) T ∧
        RegularSlices.SmoothFields B.lift (Canonical.segment e (List.ofFn q.1) i) I := by
    obtain ⟨T, ht, hs, hrec⟩ := at_signed_has_solve hη hi hK (q := (q.1,q.2.1)) hq
    obtain ⟨I, hI, hsub, hsm⟩ := hrec.smooth
    rw [hg] at hs
    rw [hl] at hsm
    exact ⟨T, I, ht, hI, hsub, hs, hsm⟩
  cases indices with
  | nil =>
    have h0 : ContinuousOn (fun q => metricOrigin B a b (coordinates 2 (y q))) U := by
      intro q hq
      have hF : ContinuousAt (metricOrigin B a b) (coordinates 2 (y q)) :=
        (Fields.strongReadingMetric_contDiffAt B
          (Metric.ball_subset_ball G.subset (G.coordinates_mem (hS q hq).1)) 0 a b).continuousAt
      exact hF.comp_continuousWithinAt
        (f := fun q : HistoryParameters n × Four => coordinates 2 (y q)) (hC 2 q hq)
    apply h0.congr
    intro q hq
    have h := at_signed_inBall hη hi hK (q := (q.1,q.2.1)) hq
    simpa only [jet4, List.foldr_nil, Canonical.waitMetric, metricPath, hl, metricOrigin, y] using
      (congrFun (congrFun (metric_at_translated_origin B
        ⟨h.1.1, h.1.2.trans_le (hr.trans G.subset)⟩ h.2 q.2.2) a) b).symm
  | cons j indices =>
    cases indices with
    | nil =>
      have h1 : ContinuousOn (fun q => firstMetric G a b j (z q)) U := by
        intro q hq
        have hF : ContinuousAt (firstMetric G a b j) (z q) :=
          (firstMetric_smooth G (z := z q) (G.coordinates_mem (hS q hq).1) a b j).continuousAt
        exact hF.comp_continuousWithinAt (hz q hq)
      apply h1.congr
      intro q hq
      obtain ⟨T, I, ht, hI, hTI, hs, hsm⟩ := hsol q hq
      simpa only [jet4, List.foldr_cons, List.foldr_nil, Canonical.waitMetric, hl, translatedPhase,
        z, y] using metric_d4_eq G hr hs hI hTI hsm ht a b j
    | cons k indices =>
      have hnil : indices = [] := List.length_eq_zero_iff.mp (by simpa using hindices)
      subst indices
      have h₂ : ContinuousOn (fun q => fderiv ℝ (firstMetric G a b k) (z q)) U := by
        intro q hq
        have hf := firstMetric_smooth G (z := z q) (G.coordinates_mem (hS q hq).1) a b k
        have hF : ContinuousAt (fderiv ℝ (firstMetric G a b k)) (z q) :=
          (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousAt
        exact hF.comp_continuousWithinAt (hz q hq)
      apply (h₂.clm_apply ((phaseDir_continuousOn G hS hC 2 j).prodMk
        (phaseDir_continuousOn G hS hC 3 j))).congr
      intro q hq
      obtain ⟨T, I, ht, hI, hTI, hs, hsm⟩ := hsol q hq
      simpa only [jet4, List.foldr_cons, List.foldr_nil, Canonical.waitMetric, hl,
        translatedPhase, z, y] using metric_d4_d4_eq G hr hs hI hTI hsm ht a b j k

end QG.Scalar.Fields.WaitJets
