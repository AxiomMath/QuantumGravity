import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Boson.Primitive

/-! The cut shear's finite covariance contraction has a smooth-energy representative. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical.BH.Calibration

private theorem negative_whiteAxis (f : Amp) : -Body.whiteAxis f = shiftAmp f := by
  have hr : rotateScalar f = fun k i => if i = sc then Complex.I * f k i else f k i := by
    funext k i
    by_cases hi : i = sc <;> simp [rotateScalar, signAmp, undoScalar, hi]
  funext k i
  simp [Body.whiteAxis, shiftAmp, hr]

private theorem cubic_eq_trilinear {c : Constants} (x : Realized c) (a : Shear c)
    (ha : a.cut = x.θ.boundary.cut.cut) {R : ℝ} (hL : 0 < length c R)
    {f : Amp} (hf : Amplitude f) :
    cubic x R f = a.A (shift (dilate (length c R) f))
      (shift (dilate (length c R) f)) (shift (dilate (length c R) f)) := by
  unfold cubic
  rw [← ha, negative_whiteAxis]
  exact a.diag_of_ae (white_congr c.hbar (shift_rep (dilate_valid hL hf)))

private theorem dilate_add (L : ℝ) (f v : Amp) :
    dilate L (f + v) = dilate L f + dilate L v := by
  funext k i
  simp [dilate, mul_add]

private theorem dilated_shift_add {L : ℝ} (hL : 0 < L) {f v : Amp}
    (hf : Amplitude f) (hv : Amplitude v) :
    shift (dilate L (f + v)) = shift (dilate L f) + shift (dilate L v) := by
  rw [dilate_add, shift_add (dilate_valid hL hf) (dilate_valid hL hv)]

private theorem dilated_shift_sub {L : ℝ} (hL : 0 < L) {f v : Amp}
    (hf : Amplitude f) (hv : Amplitude v) :
    shift (dilate L (f - v)) = shift (dilate L f) - shift (dilate L v) := by
  have h := dilated_shift_add hL (amplitude_sub hf hv) hv
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem shear_even_half {c : Constants} (a : Shear c) (d u : realFrameSpace) :
    (a.A (d + u) (d + u) (d + u) + a.A (d - u) (d - u) (d - u) - 2 * a.A d d d) / 2 =
      3 * a.A u u d := by
  calc
    _ = (6 * a.A d u u) / 2 := congrArg (fun z : ℝ => z / 2) (a.even d u)
    _ = 3 * a.A d u u := by ring
    _ = _ := congrArg (fun z : ℝ => 3 * z) ((a.swap₁ d u u).trans (a.swap₂ u d u))

set_option maxHeartbeats 400000 in
theorem shearPair_eq_trilinear {c : Constants} (x : Realized c) (a : Shear c)
    (ha : a.cut = x.θ.boundary.cut.cut) {R : ℝ} (hL : 0 < length c R)
    {v f : Amp} (hv : Amplitude v) (hf : Amplitude f) :
    shearPair x R v f = 3 * a.A (shift (dilate (length c R) v))
      (shift (dilate (length c R) v)) (shift (dilate (length c R) f)) := by
  let L := length c R
  let d := shift (dilate L f)
  let u := shift (dilate L v)
  let diag (z : realFrameSpace) := a.A z z z
  have hplus : cubic x R (f + v) = diag (d + u) :=
    (cubic_eq_trilinear x a ha hL (amplitude_add hf hv)).trans
      (congrArg diag (dilated_shift_add hL hf hv))
  have hminus : cubic x R (f - v) = diag (d - u) :=
    (cubic_eq_trilinear x a ha hL (amplitude_sub hf hv)).trans
      (congrArg diag (dilated_shift_sub hL hf hv))
  have hbase : cubic x R f = diag d := cubic_eq_trilinear x a ha hL hf
  calc
    shearPair x R v f = (diag (d + u) + diag (d - u) - 2 * diag d) / 2 :=
      congrArg₂ (fun s t : ℝ => (s - 2 * t) / 2) (congrArg₂ (· + ·) hplus hminus) hbase
    _ = 3 * a.A u u d := shear_even_half a d u

private def outsideBall (M : ℝ) : Set Space3 := {k | M < ‖k‖}

private theorem tail_real (M : ℝ) (w : realFrameSpace) :
    RealSection ((outsideBall M).indicator (frameRep w)) := by
  let T := outsideBall M
  have hT : MeasurableSet T := measurableSet_lt measurable_const measurable_norm
  have h := frameRep_real w
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · convert (h.1.1 i).indicator hT.nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ T <;> simp [T, Set.indicator, hk]
  · filter_upwards [h.1.2] with k hk
    change Screen k (T.indicator (frameRep w) k)
    by_cases hk' : k ∈ T
    · simpa only [Set.indicator_of_mem hk'] using hk
    · simp only [Set.indicator_of_notMem hk']
      exact screen_zero _
  · filter_upwards [h.2] with k hk
    have hneg : -k ∈ T ↔ k ∈ T := by simp [T, outsideBall]
    change realMate (T.indicator (frameRep w)) k = T.indicator (frameRep w) k
    by_cases hk' : k ∈ T
    · funext i
      simpa only [realMate, Set.indicator_of_mem hk', Set.indicator_of_mem (hneg.mpr hk')]
        using congrFun hk i
    · funext i
      simp [realMate, Set.indicator_of_notMem hk', Set.indicator_of_notMem (mt hneg.mp hk')]

private theorem shear_tail_zero {c : Constants} (a : Shear c) (t u v : realFrameSpace)
    {w : Amp} (ht : frameRep t =ᵐ[volume]
      (outsideBall (2 / (2 : ℝ) ^ a.cut.first)).indicator w) : a.A t u v = 0 := by
  rw [a.eval]
  have hz (i : Spins 3) :
      (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => a.K k i)
        (frameRep t) (frameRep u) (frameRep v) p) = 0 := by
    rw [integral_congr_ae (spinTriple_congr_ae (i 0) (i 1) (i 2) (fun k => a.K k i)
      ht EventuallyEq.rfl EventuallyEq.rfl), ← integral_zero (α := Space3 × Space3) (G := ℂ)]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p.1 ∈ outsideBall (2 / (2 : ℝ) ^ a.cut.first)
    · have hK : a.K (planeTriple p) i = 0 := by
        apply norm_le_zero_iff.mp
        have hk := a.bound (planeTriple p) i 0
        change ‖a.K (planeTriple p) i‖ ≤ a.C * shellMajorant a.cut.first p.1 at hk
        exact hk.trans_eq (by simp [shellMajorant, not_le.mpr (show 2 / (2 : ℝ) ^ a.cut.first < ‖p.1‖ from hp)])
      simp [spinTriple, hK]
    · simp [spinTriple, Set.indicator_of_notMem hp]
  simp [hz]

private theorem tail_inner (M : ℝ) (w t : realFrameSpace)
    (ht : frameRep t =ᵐ[volume] (outsideBall M).indicator (frameRep w)) :
    ⟪w, t⟫_ℝ = ⟪t, t⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep, realFrame_pair_congr EventuallyEq.rfl ht,
    realFrame_pair_congr ht ht]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  by_cases hk : k ∈ outsideBall M
  · simp [Set.indicator_of_mem hk]
  · simp [Set.indicator_of_notMem hk]

private theorem representative_support {c : Constants} (a : Shear c)
    {ι : Type*} [Fintype ι] (weight : ι → ℝ) (U : ι → realFrameSpace)
    (w : realFrameSpace)
    (hw : ∀ d : realFrameSpace, ⟪w, d⟫_ℝ = ∑ i, weight i * a.A (U i) (U i) d) :
    ∀ᵐ k ∂volume, 2 / (2 : ℝ) ^ a.cut.first < ‖k‖ → frameRep w k = 0 := by
  let M := 2 / (2 : ℝ) ^ a.cut.first
  let f := (outsideBall M).indicator (frameRep w)
  let t := realFrameOfAmp f (tail_real M w)
  have ht : frameRep t =ᵐ[volume] f := realFrameOfAmp_rep _ _
  have hz (i : ι) : a.A (U i) (U i) t = 0 := by
    rw [a.swap₂, a.swap₁]
    exact shear_tail_zero a t (U i) (U i) ht
  have hwt : ⟪w, t⟫_ℝ = 0 := by simp [hw, hz]
  have he : t = 0 := by
    rw [tail_inner M w t ht, real_inner_self_eq_norm_sq] at hwt
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwt)
  have hzero : f =ᵐ[volume] 0 := by
    refine ht.symm.trans ?_
    rw [he]
    exact realFrame_rep_zero
  filter_upwards [hzero] with k hk hk'
  change f k = 0 at hk
  simpa only [f, Set.indicator_of_mem (show k ∈ outsideBall M from hk')] using hk

private theorem dilated_configuration_support {L M : ℝ} (hL : 0 < L) (w : realFrameSpace)
    (hw : ∀ᵐ k ∂volume, M < ‖k‖ → frameRep w k = 0) :
    ∀ᵐ k ∂volume, L * M < ‖k‖ → dilate L⁻¹ (configuration w) k = 0 := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero hL.ne')).ae hw] with k hk hk'
  have hr : M < ‖L⁻¹ • k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← div_eq_inv_mul]
    exact (lt_div_iff₀ hL).mpr (by simpa only [mul_comm M L] using hk')
  funext i
  simp [dilate, configuration, undoScalar, hk hr]

private theorem smoothEnergy_of_bounded_support {f : Amp} (hf : Amplitude f)
    {M : ℝ} (hs : ∀ᵐ k ∂volume, M < ‖k‖ → f k = 0) :
    SmoothEnergy (toEnergy units f) := by
  intro m
  let W (k : Space3) := bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)
  let C := Real.sqrt (1 + M ^ 2) ^ m * Real.sqrt (units.hbar * M)
  have hh := units.quantum
  have he (k : Space3) : xWeight m (toEnergy units f) k = (W k : ℂ) • f k := by
    funext i
    simp [xWeight, toEnergy, weightedAmp, W, Complex.real_smul, mul_assoc]
  refine ⟨fun i => ?_, ?_⟩
  · have hm : Measurable fun k => (W k : ℂ) := by unfold W bracket; fun_prop
    have hm' : AEStronglyMeasurable (fun k => xWeight m (toEnergy units f) k i) volume := by
      simpa only [he, Pi.smul_apply, smul_eq_mul] using (show AEStronglyMeasurable (fun k => (W k : ℂ) * f k i) volume from
        hm.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable)
    apply (hf.1 i).of_le_mul (c := C) hm'
    filter_upwards [hs] with k hk
    by_cases h : ‖k‖ ≤ M
    · rw [he, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by
        unfold W bracket; positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hb : bracket k ≤ Real.sqrt (1 + M ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _)
      exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb m)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hh.le)) (Real.sqrt_nonneg _) (by positivity)
    · simp [he, hk (lt_of_not_ge h)]
  · filter_upwards [hf.2] with k hk
    rw [he]
    exact screen_smul _ hk

private def represent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm F

private theorem represent_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) (d : E) : ⟪represent F, d⟫_ℝ = F d :=
  InnerProductSpace.toDual_symm_apply

private theorem represent_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) : ‖represent F‖ = ‖F‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map F

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxSynthPendingDepth 4 in
/-- At each positive physical dilation the actual cut shear gives a smooth
recentering amplitude for the supplied finite signed covariance difference. -/
private theorem recentered_exists_with_configuration_norm {c : Constants} (x : Realized c) :
    ∃ C > 0, ∀ {p : Prior} {n : ℕ} {S : Tangent}
      (B : Difference p n S) (R : ℝ), 0 < length c R →
      ∃ s, recentered B x R s ∧ shift (dilate (length c R) s) = 0 ∧
        normAmp s ≤ C * ∑ i, |B.weight i| * normAmp (B.dir i) ^ 2 := by
  obtain ⟨_, _, hs⟩ := shear_exists c
  obtain ⟨a, ha, _⟩ := hs x.θ.boundary.cut.cut
  have hG : 0 < c.hbar := c.quantum
  let C := 1 + 12 * ‖a.A‖ / c.hbar
  refine ⟨C, by dsimp [C]; positivity, fun {p n S} B R hL => ?_⟩
  let L := length c R
  let U (i : Fin B.size) := shift (dilate L (B.dir i))
  let F : WhiteLinear := ∑ i : Fin B.size, (B.weight i * 3 / c.hbar) • a.A (U i) (U i)
  let w : realFrameSpace := represent (E := ↥realFrameSpace) F
  have hw (d : realFrameSpace) :
      ⟪w, d⟫_ℝ = ∑ i : Fin B.size, (B.weight i * 3 / c.hbar) * a.A (U i) (U i) d := by
    rw [show ⟪w, d⟫_ℝ = F d from represent_inner (E := ↥realFrameSpace) F d]
    simp [F, sum_apply]
  let s := dilate L⁻¹ (configuration w)
  have hvalid : Amplitude s := dilate_valid (inv_pos.mpr hL) (config_valid w)
  have hsupport := representative_support a _ U w hw
  refine ⟨s, ⟨hvalid, smoothEnergy_of_bounded_support hvalid
    (dilated_configuration_support hL w hsupport), ?_⟩, ?_, ?_⟩
  · intro f hf
    have hpair : pairAmp s f = pairAmp (configuration w) (dilate L f) := by
      rw [← dilate_pair hL s f, show dilate L s = configuration w from dilate_inverse hL _]
    unfold signal
    rw [hpair, ← shift_inner w (dilate_valid hL hf.1), hw, Difference.contract, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shearPair_eq_trilinear x a ha hL (B.regular i).1 hf.1]
    change B.weight i * 3 / c.hbar * a.A (U i) (U i) (shift (dilate L f)) =
      B.weight i * (3 * a.A (U i) (U i) (shift (dilate L f))) / c.hbar
    ring
  · rw [show dilate (length c R) s = configuration w from dilate_inverse hL _, shift_config]
  · have hnorm : normAmp s = ‖F‖ := by
      have hconfig : normAmp (configuration w) = ‖w‖ := by
        rw [normAmp, config_pair, Complex.ofReal_re, real_inner_self_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _)]
      rw [show normAmp s = normAmp (configuration w) from by
        unfold normAmp s
        rw [dilate_pair (inv_pos.mpr hL)], hconfig]
      exact represent_norm F
    have hterm (i : Fin B.size) : ‖(B.weight i * 3 / c.hbar) • a.A (U i) (U i)‖ ≤
        (12 * ‖a.A‖ / c.hbar) * (|B.weight i| * normAmp (B.dir i) ^ 2) := by
      have hU : ‖U i‖ ≤ 2 * normAmp (B.dir i) := by
        have hd : normAmp (dilate L (B.dir i)) = normAmp (B.dir i) := by
          unfold normAmp
          rw [dilate_pair hL]
        exact (shift_bound (dilate_valid hL (B.regular i).1)).trans_eq (congrArg (2 * ·) hd)
      have hdiag : ‖a.A (U i) (U i)‖ ≤ ‖a.A‖ * (2 * normAmp (B.dir i)) ^ 2 := by
        calc
          _ ≤ ‖a.A (U i)‖ * ‖U i‖ := (a.A (U i)).le_opNorm _
          _ ≤ (‖a.A‖ * ‖U i‖) * ‖U i‖ := mul_le_mul_of_nonneg_right (a.A.le_opNorm _) (norm_nonneg _)
          _ = ‖a.A‖ * ‖U i‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hU 2) (norm_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_pos hG]
      refine (mul_le_mul_of_nonneg_left hdiag (by positivity)).trans_eq ?_
      ring
    rw [hnorm]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Finset.sum_nonneg fun _ _ => by positivity)

/-- The norm bound holds for the smooth recentering on the specified cut. -/
theorem recentered_exists_with_norm {c : Constants} (x : Realized c) :
    ∃ C > 0, ∀ {p : Prior} {n : ℕ} {S : Tangent}
      (B : Difference p n S) (R : ℝ), 0 < length c R →
      ∃ s, recentered B x R s ∧ normAmp s ≤ C * ∑ i, |B.weight i| * normAmp (B.dir i) ^ 2 := by
  obtain ⟨C, hC, hs⟩ := recentered_exists_with_configuration_norm x
  refine ⟨C, hC, fun {p n S} B R hL => ?_⟩
  obtain ⟨s, hs, _, hn⟩ := hs B R hL
  exact ⟨s, hs, hn⟩

/-- The recentering acts on the white configuration subspace after
dilation, so the actual cut Weyl has zero commuting shift there. -/
theorem recentered_configuration_exists {c : Constants} {p : Prior} {n : ℕ} {S : Tangent}
    (B : Difference p n S) (x : Realized c) (R : ℝ) (hL : 0 < length c R) :
    ∃ s, recentered B x R s ∧ shift (dilate (length c R) s) = 0 := by
  obtain ⟨_, _, h⟩ := recentered_exists_with_configuration_norm x
  obtain ⟨s, hs, hz, _⟩ := h B R hL
  exact ⟨s, hs, hz⟩

/-- At each positive physical dilation the actual cut shear gives a smooth
recentering amplitude for the supplied finite signed covariance difference. -/
theorem recentered_exists {c : Constants} {p : Prior} {n : ℕ} {S : Tangent}
    (B : Difference p n S) (x : Realized c) (R : ℝ) (hL : 0 < length c R) :
    ∃ s, recentered B x R s := by
  obtain ⟨_, _, h⟩ := recentered_exists_with_norm x
  obtain ⟨s, hs, _⟩ := h B R hL
  exact ⟨s, hs⟩

end QG.Scalar.Geometry
