import QG.Scalar.Laboratory.Paths.PathComparison
import QG.Scalar.Laboratory.Paths.PathOrthogonality
import QG.Boson.Functional
import QG.Witness.SpectralStock

/-! Exact unwaited extraction of the two loaded paths. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology ENNReal

namespace QG.Scalar.Laboratory.PathExport
open QG.ScalarModel QG.ScalarModel.Paths QG.Boson QG.Recognition QG.Witness

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L}

private theorem left_mul (s : Canonical.Paths.Stored w R L) (A B : Op x.H) :
    s.J.left.pull (A * B) = s.J.left.pull A * s.J.left.pull B := by
  apply ContinuousLinearMap.ext_on s.J.full
  rintro _ ⟨u, v, rfl⟩
  simp only [mul_apply_eq_comp, s.J.first]

private theorem left_inverse (s : Canonical.Paths.Stored w R L) (U : Unitary x.H x.H) (u : s.H.E) :
    s.J.left.pull (unitaryOp U.symm) (s.J.left.pull (unitaryOp U) u) = u := by
  have he : unitaryOp U.symm * unitaryOp U = (1 : Op x.H) :=
    ContinuousLinearMap.ext U.symm_apply_apply
  change (s.J.left.pull (unitaryOp U.symm) * s.J.left.pull (unitaryOp U)) u = u
  rw [← left_mul, he, s.J.left.total, one_apply_eq_self]

private def leg (w : Field x) (L : ℝ) (k : Paths.Slot) : Op x.H :=
  unitaryOp (pathOp (l := l) (r := r) w L 1 k)

private def scaled (c : Constants) (L : ℝ) (z : Label) : Amp :=
  dilate L (amplitude c.hbar z)

private theorem scaled_add (u v : Label) : scaled c L (u + v) = scaled c L u + scaled c L v := by
  funext k i
  simp only [scaled, amplitude_add_label, dilate, Pi.add_apply, mul_add]

private theorem scaled_smul (t : ℝ) (z : Label) : scaled c L (t • z) = t • scaled c L z := by
  funext k i
  simp only [scaled, amplitude_smul_label, dilate, Pi.smul_apply, Complex.real_smul]
  ring

private theorem scaled_valid (hL : 0 < L) (u : Label) : Amplitude (scaled c L u) :=
  dilate_valid hL (amplitude_valid c.quantum u)

private theorem scaled_mul (hL : 0 < L) (u v : Label) :
    unitaryOp (w.W (scaled c L u)) * unitaryOp (w.W (scaled c L v)) =
      QG.phase c.hbar (sigma u v) • unitaryOp (w.W (scaled c L (u + v))) := by
  have hp : ordinaryPhase (scaled c L u) (scaled c L v) = QG.phase c.hbar (sigma u v) := by
    rw [ordinaryPhase, scaled, scaled, dilate_pair hL, ← ordinaryPhase, phase_label c.quantum]
  rw [scaled_add, ← hp]
  exact ContinuousLinearMap.ext (fixed_mark_weyl w (scaled_valid hL u) (scaled_valid hL v))

private theorem leg_eq (k : Paths.Slot) :
    leg (l := l) (r := r) w L k = unitaryOp (w.W (scaled c L (L • legLoad l r k))) := by
  rw [scaled_smul]
  simp [leg, pathOp, scaled]

private theorem leg_pair_zero (i j : Paths.Slot) :
    sigma (L • legLoad l r i) (L • legLoad l r j) = 0 := by
  simp [legLoad, momentumPulse, sigma, flat]

private theorem load_product (hL : 0 < L) (i : Path) :
    unitaryOp (load w l r L 0 i) = leg (l := l) (r := r) w L (true, i.2) *
      leg (l := l) (r := r) w L (false, i.1) := by
  rw [leg_eq, leg_eq, scaled_mul hL, leg_pair_zero]
  have hlegs : jointLoad l r i = legLoad l r (true, i.2) + legLoad l r (false, i.1) := by
    simp [jointLoad, legLoad, momentumPulse, smul_add, add_comm]
  have hz : momentumPulse 0 = (0 : Label) := rfl
  simp [load, scaled, hlegs, smul_add, hz, QG.phase]

/-- Physical meter strip of radius one around the translated packet center. -/
def strip (L : ℝ) (j : Fin 2) : Set ℝ := {z | |z - L * (j.val : ℝ)| < 1}

private theorem strip_measurable (L : ℝ) (j : Fin 2) : MeasurableSet (strip L j) :=
  measurableSet_lt (by fun_prop : Measurable fun z : ℝ => |z - L * (j.val : ℝ)|) measurable_const

private theorem strip_near (hL : 8 < L) {i : Fin 2} {z : ℝ} (hz : z ∈ strip L i) :
    |z / L - (i.val : ℝ)| ≤ 1 / 8 := by
  have hp : 0 < L := by linarith
  have he : z / L - (i.val : ℝ) = (z - L * (i.val : ℝ)) / L := by
    field_simp
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  change |z - L * (i.val : ℝ)| < 1 at hz
  linarith

private theorem strip_far (hL : 8 < L) {i j : Fin 2} (hij : j ≠ i) {z : ℝ}
    (hz : z ∈ strip L i) : 1 / 4 ≤ |z / L - (j.val : ℝ)| := by
  have hn := abs_le.mp (strip_near hL hz)
  fin_cases i <;> fin_cases j <;> simp_all
  · exact (neg_le_abs _).trans' (by linarith)
  · exact (le_abs_self _).trans' (by linarith)

private theorem bounded_constant_on_strip (s : Canonical.Paths.Stored w R L) (M : Spectrum x.H)
    {A : Set ℝ} (hA : MeasurableSet A) {f : ℝ → ℂ} (hf : IsBoundedBorel f) {d : ℂ}
    (hval : ∀ z ∈ A, f z = d) {u : s.H.E} (hu : s.J.left.pull (M.P A) u = u) :
    s.J.left.pull (M.bounded f) u = d • u := by
  have he : f * ind A = d • ind A := by
    funext z
    by_cases hz : z ∈ A <;> simp [ind, hz, hval]
  have hm : M.bounded f * M.P A = d • M.P A := by
    rw [← boundedInd M hA]
    apply ContinuousLinearMap.ext
    intro v
    exact ((boundedMul M hf (indBB hA) v).trans
      ((congrArg (fun g => M.bounded g v) he).trans (bounded_smul M (indBB hA) d v)))
  calc
    _ = s.J.left.pull (M.bounded f * M.P A) u := by
      rw [left_mul, mul_apply_eq_comp, hu]
    _ = _ := by rw [hm, map_smul, smul_apply, hu]

private theorem sin_borel (R : Paths.Reset l r c) (L : ℝ) (j : Fin 2) :
    IsBoundedBorel (fun z : ℝ => (↑(Real.sin (R.α (z/L-j.val))) : ℂ)) := by
  have hα : Continuous R.α := (R.collar.1 0).continuous
  exact ⟨by fun_prop, 1, fun z => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (R.α (z/L-j.val))⟩

private theorem cos_borel (R : Paths.Reset l r c) (L : ℝ) :
    IsBoundedBorel (fun z : ℝ => (↑(Real.cos (R.α (z/L)) * Real.cos (R.α (z/L-1))) : ℂ)) := by
  have hα : Continuous R.α := (R.collar.1 0).continuous
  refine ⟨by fun_prop, 1, fun z => ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_mul, one_mul] using
    mul_le_mul (Real.abs_cos_le_one (R.α (z/L)))
    (Real.abs_cos_le_one (R.α (z/L-1))) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

private theorem extract_on_strip (s : Canonical.Paths.Stored w R L) (hL : 8 < L) (side : Bool)
    (i : Fin 2) (a : Option (Fin 2)) {u : s.H.E}
    (hu : s.J.left.pull ((pathMeter w R L side).P (strip L i)) u = u) :
    s.J.left.pull (extract w R L 1 1 side a) u = if a = some i then
      s.J.left.pull (unitaryOp (pathOp (l := l) (r := r) w L 1 (side, i)).symm) u else 0 := by
  let M := pathMeter w R L side
  cases a with
  | none =>
    rw [ite_eq_right (by simp : (none : Option (Fin 2)) ≠ some i)]
    simp only [extract, one_mul]
    have he := bounded_constant_on_strip s M (strip_measurable L i) (cos_borel R L)
      (d := 0) (fun z hz => ?_) hu
    · simpa only [zero_smul] using he
    have hnear := (R.collar.2 _).2.1 (strip_near hL hz)
    fin_cases i <;> simp at hnear <;> simp [hnear]
  | some j =>
    simp only [Option.some.injEq, extract, one_mul, left_mul, mul_apply_eq_comp]
    by_cases hj : j = i
    · subst j
      have he := bounded_constant_on_strip s M (strip_measurable L i) (sin_borel R L i)
        (d := 1) (fun z hz => by rw [(R.collar.2 _).2.1 (strip_near hL hz), Real.sin_pi_div_two]; norm_num) hu
      rw [ite_eq_left rfl]
      rw [show s.J.left.pull (M.bounded (fun z => (↑(Real.sin (R.α (z/L-i.val))) : ℂ))) u = u
        from by simpa only [one_smul] using he]
    · have he := bounded_constant_on_strip s M (strip_measurable L i) (sin_borel R L j)
        (d := 0) (fun z hz => by rw [(R.collar.2 _).2.2 (strip_far hL hj hz), Real.sin_zero]; norm_num) hu
      rw [ite_eq_right hj]
      rw [show s.J.left.pull (M.bounded (fun z => (↑(Real.sin (R.α (z/L-j.val))) : ℂ))) u = 0
        from by simpa only [zero_smul] using he, map_zero]

/-- The two strips reached at their respective readout steps in the unwaited
export. The second read takes place after the first inverse translation. -/
def ReachedStrips (s : Canonical.Paths.Stored w R L) : Prop :=
  ∀ (i : Path) (n : ℕ),
    let v := s.J.left.pull (leg (l := l) (r := r) w L (false, i.1)) (s.blank.vec n)
    let u := s.J.left.pull (unitaryOp (load w l r L 0 i)) (s.blank.vec n)
    s.J.left.pull ((pathMeter w R L true).P (strip L i.2)) u = u ∧
      s.J.left.pull ((pathMeter w R L false).P (strip L i.1)) v = v

/-- The actual two local readouts select the corresponding flags and return
all density vectors of the reached blank unchanged. -/
theorem export_of_strips (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    (strips : ReachedStrips s) : PathComparison.ExportOnLoads s := by
  rintro i ⟨a, b⟩ n
  obtain ⟨ht, hf⟩ := strips i n
  simp only [exportOp, Pi.one_apply, left_mul, mul_apply_eq_comp, Prod.mk.injEq]
  rw [extract_on_strip s hL true i.2 b ht]
  by_cases hb : b = some i.2
  · rw [ite_eq_left hb, load_product (by linarith : 0 < L), left_mul, mul_apply_eq_comp]
    rw [show leg (l := l) (r := r) w L (true, i.2) = unitaryOp (pathOp (l := l) (r := r) w L 1 (true, i.2)) from rfl,
      left_inverse s, extract_on_strip s hL false i.1 a hf]
    by_cases ha : a = some i.1
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, hb⟩]
      exact left_inverse s _ _
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1)]
  · rw [ite_eq_right hb, map_zero, ite_eq_right (fun h => hb h.2)]

private theorem old_zero (s : Canonical.Paths.Stored w R L) : unitaryOp (s.old 0 0) = 1 := by
  have h := s.weyl 0 0 0 0
  simp [cis] at h
  apply ContinuousLinearMap.ext
  intro v
  apply (s.old 0 0).injective
  exact DFunLike.congr_fun h v

private theorem displacement_meter (side : Bool) (t : ℝ) :
    unitaryOp (displacement w R L (Pi.single (side, 1) t) 0) =
      unitaryOp (w.W (t • scaled c L (R.q (side, 1)))) := by
  have hs : (∑ i : Paths.Slot, ((Pi.single (side, 1) t : Paths.Slot → ℝ) i • R.q i +
      (0 : ℝ) • legLoad l r i)) = t • R.q (side, 1) := by
    simp only [zero_smul, add_zero]
    rw [Finset.sum_eq_single (side, 1)]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  unfold displacement
  simp only [Pi.zero_apply, hs]
  change unitaryOp (w.W (scaled c L (t • R.q (side, 1)))) = _
  rw [scaled_smul]

private theorem meter_wave (hL : 0 < L) (side : Bool) (t : ℝ) :
    (pathMeter w R L side).bounded (wave t) =
      unitaryOp (w.W (t • scaled c L (R.q (side, 1)))) := by
  apply ContinuousLinearMap.ext
  intro v
  exact ((w.physical _ (scaled_valid hL (R.q (side, 1)))).1 t v).symm

private theorem single_resetValue (R : Paths.Reset l r c) (k : Paths.Slot) (t : ℝ) :
    resetValue R (Pi.single k t) 0 = ∫ y, ((R.packet k y ^ 2 : ℝ) : ℂ) * wave t y := by
  unfold resetValue
  rw [Finset.prod_eq_single k]
  · simp only [Pi.single_eq_same, Pi.zero_apply, zero_div, sub_zero]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change (↑(R.packet k y) : ℂ) * cis (t*y) * ↑(R.packet k y) =
      ((R.packet k y ^ 2 : ℝ) : ℂ) * wave t y
    rw [show cis (t*y) = wave t y from rfl, Complex.ofReal_pow]
    ring
  · intro j _ hj
    simp only [Pi.single_eq_of_ne hj, Pi.zero_apply, zero_div, sub_zero, zero_mul, cis,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← pow_two, ← Complex.ofReal_pow,
      integral_complex_ofReal, (R.fresh j).2.2.2, Complex.ofReal_one]
  · simp

private theorem blank_meter_wave (s : Canonical.Paths.Stored w R L) (hL : 0 < L) (side : Bool) (t : ℝ) :
    s.blank.read (s.J.left.pull ((pathMeter w R L side).bounded (wave t))) =
      ∫ y, ((R.packet (side, 1) y ^ 2 : ℝ) : ℂ) * wave t y := by
  have h := s.swap (Pi.single (side, 1) t) 0 0 0 1 (fun _ _ => Commute.one_left _)
  rw [old_zero s, s.J.right.total, mul_one, mul_one, displacement_meter, ← meter_wave hL] at h
  have hzero : unitaryOp (displacement w R L 0 0) = 1 := by
    have hd : scaled c L (0 : Label) = amplitude c.hbar 0 := by
      funext k i
      simp [scaled, amplitude_zero_label, dilate]
    change unitaryOp (w.W (scaled c L (∑ i : Paths.Slot,
      ((0 : ℝ) • R.q i + (0 : ℝ) • legLoad l r i)))) = 1
    simp only [zero_smul, add_zero, Finset.sum_const_zero, hd, w.extend]
    exact ContinuousLinearMap.ext x.C.zeroLabel
  rw [hzero, one_mul, ev, one_apply_eq_self, show ⟪x.o, x.o⟫_ℂ = 1 from x.D.S.normalized,
    mul_one, single_resetValue] at h
  exact h

private theorem wave_shift (hL : 0 < L) (side : Bool) (t : ℝ) (z : Label) :
    (pathMeter w R L side).bounded (wave t) * unitaryOp (w.W (scaled c L z)) =
      wave t (PathOrthogonality.translation R z (side, 1)) •
        (unitaryOp (w.W (scaled c L z)) * (pathMeter w R L side).bounded (wave t)) := by
  let q := R.q (side, 1)
  have hneg : sigma (t • q) z = -(t * sigma z q) := by rw [sigmaScale, sigmaSkew z q, mul_neg]
  have hpos : sigma z (t • q) = t * sigma z q := by rw [sigmaSkew (t • q) z, hneg, neg_neg]
  rw [meter_wave hL, ← scaled_smul, scaled_mul hL, scaled_mul hL]
  change QG.phase c.hbar (sigma (t • q) z) • _ =
    wave t (sigma z q / c.hbar) • (QG.phase c.hbar (sigma z (t • q)) • _)
  rw [hneg, hpos, smul_smul, add_comm (t • q) z]
  congr 1
  simp only [QG.phase, wave, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']
  ring

private theorem left_unitary_inner (s : Canonical.Paths.Stored w R L) (U : Unitary x.H x.H)
    (u v : s.H.E) : ⟪s.J.left.pull (unitaryOp U) u, s.J.left.pull (unitaryOp U) v⟫_ℂ =
      ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← pullAdjoint s.J.left.toOperation,
    show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm, left_inverse s]

private def shiftedBlank (s : Canonical.Paths.Stored w R L) (z : Label) : State s.H where
  vec n := s.J.left.pull (unitaryOp (w.W (scaled c L z))) (s.blank.vec n)
  trace_one := s.blank.trace_one.congr_fun fun n => by
    have hh := left_unitary_inner s (w.W (scaled c L z)) (s.blank.vec n) (s.blank.vec n)
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_inj] using hh

private theorem shifted_wave_read (s : Canonical.Paths.Stored w R L) (hL : 0 < L) (side : Bool) (t : ℝ)
    (z : Label) :
    (shiftedBlank s z).read (s.J.left.pull ((pathMeter w R L side).bounded (wave t))) =
      wave t (PathOrthogonality.translation R z (side, 1)) *
        s.blank.read (s.J.left.pull ((pathMeter w R L side).bounded (wave t))) := by
  rw [Density.read, Density.read, ← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only [shiftedBlank]
  rw [← mul_apply_eq_comp, ← left_mul, wave_shift hL, map_smul, left_mul, smul_apply,
    inner_smul_right, mul_apply_eq_comp, left_unitary_inner]

private def packetLaw (R : Paths.Reset l r c) (k : Paths.Slot) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (R.packet k y ^ 2))

private theorem packet_sq_measurable (R : Paths.Reset l r c) (k : Paths.Slot) :
    Measurable (fun y => R.packet k y ^ 2) := ((R.fresh k).1 0).continuous.measurable.pow_const 2

private theorem packetLaw_finite (R : Paths.Reset l r c) (k : Paths.Slot) :
    IsFiniteMeasure (packetLaw R k) := by
  have hn := (R.fresh k).2.2.2
  have hi : Integrable (fun y => R.packet k y ^ 2) := by
    by_contra h
    rw [integral_undef h] at hn
    exact zero_ne_one hn
  constructor
  rw [packetLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _), hn,
    ENNReal.ofReal_one]
  exact ENNReal.one_lt_top

private theorem packetLaw_integral (R : Paths.Reset l r c) (k : Paths.Slot) (f : ℝ → ℂ) :
    (∫ y, f y ∂packetLaw R k) = ∫ y, ((R.packet k y ^ 2 : ℝ) : ℂ) * f y := by
  let p : ℝ → NNReal := fun y => Real.toNNReal (R.packet k y ^ 2)
  have hp : Measurable p := measurable_real_toNNReal.comp (packet_sq_measurable R k)
  change (∫ y, f y ∂volume.withDensity (fun y => (p y : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hp]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [p, NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul]

private theorem packetLaw_strip (R : Paths.Reset l r c) (k : Paths.Slot) (L : ℝ) (j : Fin 2) :
    (Measure.map (fun y : ℝ => y + L * (j.val : ℝ)) (packetLaw R k)) (strip L j)ᶜ = 0 := by
  rw [Measure.map_apply (by fun_prop) (strip_measurable L j).compl,
    packetLaw, withDensity_apply_eq_zero (packet_sq_measurable R k).ennreal_ofReal]
  have hempty : {x | ENNReal.ofReal (R.packet k x ^ 2) ≠ 0} ∩
      (fun y : ℝ => y + L * (j.val : ℝ)) ⁻¹' (strip L j)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hp : R.packet k y ≠ 0 := fun h => hy.1 (by simp [h])
    have ht := (R.fresh k).2.1 (subset_tsupport _ hp)
    exact hy.2 (show y + L * (j.val : ℝ) ∈ strip L j by
      change |y + L * (j.val : ℝ) - L * (j.val : ℝ)| < 1
      rw [add_sub_cancel_right]
      exact abs_lt.mpr ht)
  rw [hempty, measure_empty]

private theorem proj_compl_add (M : Spectrum x.H) {A : Set ℝ} (hA : MeasurableSet A) :
    M.P A + M.P Aᶜ = 1 := by
  have h : ind A + ind Aᶜ = (1 : ℝ → ℂ) := by
    funext z
    by_cases hz : z ∈ A <;> simp [ind, hz]
  rw [← boundedInd M hA, ← boundedInd M hA.compl]
  apply operatorDiag
  intro u
  let := M.finite u
  rw [add_apply, inner_add_right, boundedDiag M (indBB hA), boundedDiag M (indBB hA.compl),
    ← integral_add (bbInt _ (indBB hA)) (bbInt _ (indBB hA.compl)), ← Pi.add_def, h,
    ← boundedDiag M bbOne, boundedOne M u, one_apply_eq_self]

private theorem proj_fixed_of_zero (s : Canonical.Paths.Stored w R L) (M : Spectrum x.H)
    {A : Set ℝ} (hA : MeasurableSet A) (ρ : State s.H)
    (hr : ρ.read (s.J.left.pull (M.P Aᶜ)) = 0) (n : ℕ) :
    s.J.left.pull (M.P A) (ρ.vec n) = ρ.vec n := by
  let P := s.J.left.pull (M.P Aᶜ)
  have hp : P.adjoint * P = P := by
    have hP : P.adjoint = P := (pullAdjoint s.J.left.toOperation _).symm.trans
      (congrArg s.J.left.pull ((ContinuousLinearMap.isSelfAdjoint_iff').mp (M.symm _ hA.compl)))
    rw [hP]
    change s.J.left.pull (M.P Aᶜ) * s.J.left.pull (M.P Aᶜ) = s.J.left.pull (M.P Aᶜ)
    rw [← left_mul, ← M.inter _ _ hA.compl hA.compl, Set.inter_self]
  have hv (v : s.H.E) : ⟪v, P v⟫_ℂ = ((‖P v‖ ^ 2 : ℝ) : ℂ) := calc
    _ = ⟪v, (P.adjoint * P) v⟫_ℂ := congrArg (fun T : Op s.H => ⟪v, T v⟫_ℂ) hp.symm
    _ = _ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have hs : HasSum (fun n => ‖P (ρ.vec n)‖ ^ 2) 0 := by
    apply Complex.hasSum_ofReal.mp
    have he := readSum ρ P
    rw [show ρ.read P = 0 from hr] at he
    simpa only [← hv, Complex.ofReal_zero] using he
  have ht := hs.summable.le_tsum n fun j _ => sq_nonneg ‖P (ρ.vec j)‖
  rw [hs.tsum_eq] at ht
  have hz : P (ρ.vec n) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (P (ρ.vec n))])
  have htotal := congrArg (fun T : Op x.H => s.J.left.pull T (ρ.vec n)) (proj_compl_add M hA)
  simpa only [map_add, add_apply, s.J.left.total, one_apply_eq_self, P, show
    s.J.left.pull (M.P Aᶜ) (ρ.vec n) = 0 from hz, add_zero] using htotal

private theorem shifted_strip (s : Canonical.Paths.Stored w R L) (hL : 0 < L) (side : Bool)
    (z : Label) (j : Fin 2) (hshift : PathOrthogonality.translation R z (side, 1) = L * (j.val : ℝ))
    (n : ℕ) : s.J.left.pull ((pathMeter w R L side).P (strip L j)) ((shiftedBlank s z).vec n) =
      (shiftedBlank s z).vec n := by
  let M := pathMeter w R L side
  obtain ⟨ρ, hρ⟩ := channelState s.J.left (shiftedBlank s z)
  let := packetLaw_finite R (side, 1)
  let d : ℝ := L * (j.val : ℝ)
  have hlaw : stateLaw ρ M = Measure.map (fun y : ℝ => y + d) (packetLaw R (side, 1)) := by
    apply waveDetermines
    intro t
    rw [← readSpectral ρ M (waveBB t), ← hρ, shifted_wave_read s hL, hshift, blank_meter_wave s hL]
    rw [integral_map (by fun_prop : Measurable fun y : ℝ => y + d).aemeasurable
      (waveBB t).1.aestronglyMeasurable, packetLaw_integral]
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have hw : wave t (y + d) = wave t d * wave t y := by
      simp only [wave, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
    change wave t d * (_ * wave t y) = _ * wave t (y + d)
    rw [hw]
    ring
  apply proj_fixed_of_zero s M (strip_measurable L j)
  rw [hρ, readProjection ρ M (strip_measurable L j).compl, hlaw, measureReal_def, packetLaw_strip]
  simp

private theorem leg_shift (k : Paths.Slot) (side : Bool) :
    PathOrthogonality.translation R (L • legLoad l r k) (side, 1) =
      if k = (side, 1) then L else 0 := by
  rw [PathOrthogonality.translation, sigmaScale, PathOrthogonality.reset_leg_pair]
  split <;> simp [c.quantum.ne']

private theorem joint_shift (i : Path) :
    PathOrthogonality.translation R (L • jointLoad l r i) (true, 1) = L * (i.2.val : ℝ) := by
  rcases i with ⟨i, j⟩
  have hlegs : jointLoad l r (i, j) = legLoad l r (false, i) + legLoad l r (true, j) := by
    simp [jointLoad, legLoad, momentumPulse, smul_add]
  have hplus (u v q : Label) : sigma (u + v) q = sigma u q + sigma v q := by
    simp only [sigma, Prod.fst_add, Prod.snd_add, QG.Approximation.flat_eq_inner, map_add,
      inner_add_left]
    ring
  have hs : PathOrthogonality.translation R (L • jointLoad l r (i, j)) (true, 1) =
      PathOrthogonality.translation R (L • legLoad l r (false, i)) (true, 1) +
        PathOrthogonality.translation R (L • legLoad l r (true, j)) (true, 1) := by
    rw [hlegs, smul_add]
    simp only [PathOrthogonality.translation, hplus, add_div]
  rw [hs, leg_shift, leg_shift]
  fin_cases j <;> simp

/-- Reset packet support and the physical Weyl relations give both strips
on the original reached blank and its noiseless translates. -/
theorem strips_of_reset (s : Canonical.Paths.Stored w R L) (hL : 0 < L) : ReachedStrips s := by
  intro i n
  constructor
  · have h := shifted_strip s hL true (L • jointLoad l r i) i.2 (joint_shift (R := R) i) n
    have he : unitaryOp (load w l r L 0 i) = unitaryOp (w.W (scaled c L (L • jointLoad l r i))) := by
      simp [load, scaled, show momentumPulse 0 = (0 : Label) from rfl]
    simpa only [shiftedBlank, ← he] using h
  · have hs : PathOrthogonality.translation R (L • legLoad l r (false, i.1)) (false, 1) =
        L * (i.1.val : ℝ) := by
      rw [leg_shift]
      rcases i with ⟨i, j⟩
      fin_cases i <;> simp
    simpa only [shiftedBlank, ← leg_eq] using shifted_strip s hL false
      (L • legLoad l r (false, i.1)) i.1 hs n

/-- The noiseless loaded paths export exactly to their passing flags and
restore the original reached blank. -/
theorem export_on_loads (s : Canonical.Paths.Stored w R L) (hL : 8 < L) :
    PathComparison.ExportOnLoads s :=
  export_of_strips s hL (strips_of_reset s (by linarith))

end QG.Scalar.Laboratory.PathExport
