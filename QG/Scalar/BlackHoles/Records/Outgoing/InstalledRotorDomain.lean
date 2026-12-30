import QG.Scalar.BlackHoles.Records.Outgoing.PreparedRotorGraph
import QG.Recognition.Fourier

/-! The laboratory rotor spectrum after placement and the physical
translation derivative in the actual relative position chart. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

private theorem rotorForward_neg (t : ℝ) : forward 1 (-t) = wave t := by
  funext e
  simp only [forward, wave, neg_mul, div_one, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

private theorem placedRotorPositive_add (E : Base x d R) (s t : ℝ) (z : E.kit.H.E) :
    placedRotorWait E (-s) (placedRotorWait E (-t) z) = placedRotorWait E (-(s + t)) z := by
  have h : (placedRotorWait E (-t)).trans (placedRotorWait E (-s)) =
      placedRotorWait E (-(s + t)) := by
    apply unitaryOnTotal (splitTriple_total E.extras (swapLegs E.kit.split))
    rintro ⟨⟨u, y⟩, v⟩
    change placedRotorWait E (-s) (placedRotorWait E (-t)
      (E.kit.split.pair v (E.extras.pair u y))) =
      placedRotorWait E (-(s + t)) (E.kit.split.pair v (E.extras.pair u y))
    simp only [placedRotorWait_pair, rotorForward_neg]
    rw [boundedMul E.frame.price (waveBB s) (waveBB t), ← waveAdd]
  exact DFunLike.congr_fun h z

private def placedRotorSimpleLaw (E : Base x d R)
    (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) : Measure ℝ :=
  ENNReal.ofReal (‖v‖ ^ 2 * ‖u‖ ^ 2) • E.frame.price.law y

private theorem placedRotorSimpleLaw_finite (E : Base x d R)
    (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
    IsFiniteMeasure (placedRotorSimpleLaw E v u y) := by
  let := E.frame.price.finite y
  exact (E.frame.price.law y).smul_finite ENNReal.ofReal_ne_top

private theorem placedRotorSimpleLaw_diag (E : Base x d R) (t : ℝ)
    (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
    let z := E.kit.split.pair v (E.extras.pair u y)
    ⟪z, placedRotorWait E (-t) z⟫_ℂ = ∫ e, wave t e ∂placedRotorSimpleLaw E v u y := by
  dsimp only
  rw [placedRotorWait_pair, rotorForward_neg, E.kit.split.inner, E.extras.inner,
    boundedDiag E.frame.price (waveBB t), placedRotorSimpleLaw, integral_smul_measure,
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.coe_smul, smul_eq_mul, mul_assoc]

private theorem placedRotorSpectrum_exists (E : Base x d R) :
    ∃ S : Spectrum E.kit.H,
      (∀ v u y, S.law (E.kit.split.pair v (E.extras.pair u y)) =
        placedRotorSimpleLaw E v u y) ∧
      ∀ t z, S.bounded (forward 1 t) z = placedRotorWait E t z := by
  obtain ⟨S, hS, hw⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines (fun t => placedRotorWait E (-t)) (placedRotorPositive_add E)
    (μ := fun p => placedRotorSimpleLaw E p.2 p.1.1 p.1.2)
    (splitTriple_total E.extras (swapLegs E.kit.split))
    (fun p => placedRotorSimpleLaw_finite E p.2 p.1.1 p.1.2)
    (fun p t => placedRotorSimpleLaw_diag E t p.2 p.1.1 p.1.2)
  refine ⟨S, fun v u y => hS ((u, y), v), ?_⟩
  intro t z
  simpa only [neg_neg, forwardWave, div_one] using (hw (-t) z).symm

/-- The price spectrum on the physical rotor tensor leg, as determined by
its full bounded wait group. -/
def placedRotorSpectrum (E : Base x d R) : Spectrum E.kit.H :=
  (placedRotorSpectrum_exists E).choose

theorem placedRotorSpectrum_forward (E : Base x d R) (t : ℝ) (z : E.kit.H.E) :
    (placedRotorSpectrum E).bounded (forward 1 t) z = placedRotorWait E t z :=
  (placedRotorSpectrum_exists E).choose_spec.2 t z

theorem placedRotorSpectrum_simpleLaw (E : Base x d R)
    (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
    (placedRotorSpectrum E).law (E.kit.split.pair v (E.extras.pair u y)) =
      ENNReal.ofReal (‖v‖ ^ 2 * ‖u‖ ^ 2) • E.frame.price.law y :=
  (placedRotorSpectrum_exists E).choose_spec.1 v u y

/-- A strong derivative of the actual installed rotor wait is equivalent
to a finite second moment of its laboratory rotor price. -/
theorem placedRotorWait_hasDeriv_iff_secondMoment (E : Base x d R) (z : E.kit.H.E) :
    (∃ w, HasDerivAt (fun t => placedRotorWait E t z) (-Complex.I • w) 0) ↔
    Integrable (fun e : ℝ => e ^ 2) ((placedRotorSpectrum E).law z) := by
  simp_rw [← placedRotorSpectrum_forward, spectral_forward_hasDerivAt_zero_iff]
  rw [show (∃ w, Graph (placedRotorSpectrum E).operator z w) ↔
      z ∈ (placedRotorSpectrum E).operator.domain from
      ⟨fun h => h.choose_spec.choose, fun hz => ⟨_, hz, rfl⟩⟩]
  simpa only [Spectrum.operator, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (placedRotorSpectrum E).domain (fun e : ℝ => (e : ℂ)) freqMeas z

/-- Along any laboratory position axis the actual pose has the physical
translation derivative, with its uniform bound from the true field graph. -/
theorem pose_position_derivative (a : Pose) (g : Lorentz) (hg : isRotation g a.2)
    {v w : x.H.E} (h : Graph x.D.energy.operator v w) (i : Axis) :
    ∃ z, Graph (x.C.momentum i) (Canonical.AppliedControls.poseOp x a g v) z ∧
      ‖z‖ ≤ ‖w‖ ∧
      HasDerivAt (fun t : ℝ =>
        Canonical.AppliedControls.poseOp x (a.1 + t • axis i, a.2) g v)
        ((-Complex.I / c.hbar) • (c.length • z)) 0 := by
  obtain ⟨z, hz, hn⟩ := pose_momentum_graph a g hg h i
  refine ⟨z, hz, hn, ?_⟩
  have hd := (QG.Spectral.translations_space x.C.charge c.quantum i
    (Canonical.AppliedControls.poseOp x a g v) z).mpr hz
  have ht : HasDerivAt (fun t : ℝ => c.length * t) c.length 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c.length
  have hzero : c.length * (0 : ℝ) = 0 := mul_zero _
  have hd' : HasDerivAt (fun t : ℝ => QG.Spectral.translations x.C.charge c.hbar
      (0, t • axis i) (Canonical.AppliedControls.poseOp x a g v))
      ((-Complex.I / c.hbar) • z) (c.length * 0) := by
    simpa only [hzero] using hd
  have hc := hd'.scomp (0 : ℝ) ht
  have he (t : ℝ) :
      QG.Spectral.translations x.C.charge c.hbar (0, (c.length * t) • axis i)
        (Canonical.AppliedControls.poseOp x a g v) =
      Canonical.AppliedControls.poseOp x (a.1 + t • axis i, a.2) g v := by
    change QG.Spectral.translations x.C.charge c.hbar (0, (c.length * t) • axis i)
      (QG.Spectral.translations x.C.charge c.hbar (0, c.length • a.1) (x.Q.boosts g v)) =
      QG.Spectral.translations x.C.charge c.hbar (0, c.length • (a.1 + t • axis i))
        (x.Q.boosts g v)
    rw [QG.Spectral.translations_add, Prod.mk_add_mk, zero_add, smul_add, smul_smul, add_comm]
  simp only [Function.comp_def, he, smul_comm c.length (-Complex.I / c.hbar)] at hc
  exact hc


open private rotor_orientation_mem_degree rotor_degree_comp_memLp_top from
  QG.Scalar.BlackHoles.Records.Outgoing.PreparedRotorGraph

/-- The installed column is the actual inverse Fourier transform of the
prepared radial bump, multiplied by its orientation polynomial and by
the physical relative pose acting on the incoming column. -/
theorem installedRotor_position_formula (P : Canonical.AppliedControls.Frame E) (v : x.H.E) :
    ∃ f : Function3, (∀ n : ℕ, ContDiff ℝ n f) ∧
      tsupport f ⊆ Metric.ball 0 (E.frame.p / 8) ∧
      P.position (E.install v) =ᵐ[volume.prod E.frame.μ] fun a =>
        (((∫ k : Space3, cis ⟪k,a.1⟫_ℝ * (f k : ℂ)) / Real.sqrt ((2 * Real.pi) ^ 3)) *
          (((1 + (a.2.trace : ℂ)) / 4) ^ (⌈R * E.frame.p⌉₊ / 8))) •
            E.localFrame.pair (Canonical.AppliedControls.poseOp x a (P.rotation a.2) v) E.vacuum := by
  let := E.frame.uniform.1
  obtain ⟨f, hf, _, hsupp, hw⟩ := E.frame.prepared.2
  refine ⟨f, hf, hsupp, ?_⟩
  let Y (A : Mat3) : ℂ := ((1 + (A.trace : ℂ)) / 4) ^ (⌈R * E.frame.p⌉₊ / 8)
  let g (k : Space3) : ℂ := f k
  have hcompact : HasCompactSupport f :=
    (isCompact_closedBall 0 (E.frame.p / 8)).of_isClosed_subset (isClosed_tsupport f)
      (hsupp.trans Metric.ball_subset_closedBall)
  have hg : MemLp g 1 volume :=
    (Complex.continuous_ofReal.comp (hf 0).continuous).memLp_of_hasCompactSupport
      (hcompact.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  have hframe : ∀ᵐ a : Pose ∂(volume.prod E.frame.μ), spinFrame a.2 :=
    Measure.quasiMeasurePreserving_snd.ae E.frame.uniform.2.1
  have hY : MemLp (fun a : Pose => Y a.2) ∞ (volume.prod E.frame.μ) :=
    rotor_degree_comp_memLp_top measurable_snd hframe (rotor_orientation_mem_degree _)
  have hsep : E.frame.wave E.frame.initial =ᵐ[volume.prod E.frame.μ]
      fun a => g a.1 * Y a.2 := by
    filter_upwards [hw] with a ha
    simpa only [g, Y, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat] using ha
  have hinteg : Integrable (E.frame.wave E.frame.initial) (volume.prod E.frame.μ) :=
    (memLp_one_iff_integrable.mp ((hg.comp_fst E.frame.μ).fun_mul hY)).congr hsep.symm
  have hswap : ∀ᵐ b : Mat3 × Space3 ∂E.frame.μ.prod volume,
      E.frame.wave E.frame.initial (b.2, b.1) = g b.2 * Y b.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsep
  have hslice : ∀ᵐ A ∂E.frame.μ,
      (fun k : Space3 => E.frame.wave E.frame.initial (k, A)) =ᵐ[volume] fun k => g k * Y A :=
    Measure.ae_ae_of_ae_prod hswap
  have hfourier : P.rotorWave E.frame.initial =ᵐ[volume.prod E.frame.μ] fun a =>
      ((∫ k : Space3, cis ⟪k,a.1⟫_ℝ * g k) / Real.sqrt ((2 * Real.pi) ^ 3)) * Y a.2 := by
    filter_upwards [P.Fourier _ hinteg, Measure.quasiMeasurePreserving_snd.ae hslice] with a ha hb
    rw [ha, show (∫ k : Space3, cis ⟪k,a.1⟫_ℝ * E.frame.wave E.frame.initial (k, a.2)) =
        (∫ k : Space3, (cis ⟪k,a.1⟫_ℝ * g k) * Y a.2) from
      integral_congr_ae (hb.mono fun k hk => by dsimp only at hk ⊢; rw [hk, mul_assoc])]
    rw [integral_mul_const, mul_div_right_comm]
  rw [E.supply, ← P.simple]
  filter_upwards [P.placed (E.localFrame.pair v E.vacuum) E.frame.initial, hfourier] with a ha hb
  rw [ha, hb, E.localFrame.first]

/-- The scalar Fourier and angular prices of a separated rotor component. -/
def laboratoryRotorPrice (D : Rotor d R) (j : ℕ) (k : Space3) : ℝ :=
  let s := ⌈R * D.p⌉₊
  Real.sqrt (D.p ^ 6 + max (‖k‖ ^ 2) (D.p ^ 2)) +
    max ((j : ℝ) * (j + 1)) ((s : ℝ) * (s + 1)) / (2 * D.p ^ 3 * D.D ^ 2)

/-- The exact price needs at most one power of laboratory Fourier momentum
and the angular Casimir (j(j+1)), with coefficients for the actual rotor. -/
theorem laboratoryRotorPrice_le (D : Rotor d R) (j : ℕ) (k : Space3) :
    laboratoryRotorPrice D j k ≤
      rotorPlateauPrice D + ‖k‖ + (j : ℝ) * (j + 1) / (2 * D.p ^ 3 * D.D ^ 2) := by
  let s := ⌈R * D.p⌉₊
  let h := (2 * D.p ^ 3 * D.D ^ 2)
  have hp : 0 ≤ D.p := zero_le_one.trans D.support.1
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hr : Real.sqrt (D.p ^ 6 + max (‖k‖ ^ 2) (D.p ^ 2)) ≤
      Real.sqrt (D.p ^ 6 + D.p ^ 2) + ‖k‖ := by
    have hm : max (‖k‖ ^ 2) (D.p ^ 2) ≤ D.p ^ 2 + ‖k‖ ^ 2 := by
      exact max_le (le_add_of_nonneg_left (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
    have he : 0 ≤ D.p ^ 6 + D.p ^ 2 := by positivity
    have hsqrt := Real.sq_sqrt he
    have hnorm := norm_nonneg k
    have hc : 0 ≤ Real.sqrt (D.p ^ 6 + D.p ^ 2) * ‖k‖ := by positivity
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (D.p ^ 6 + D.p ^ 2) + ‖k‖ by positivity)]
    apply Real.sqrt_le_sqrt
    linarith [show (Real.sqrt (D.p ^ 6 + D.p ^ 2) + ‖k‖) ^ 2 =
      (Real.sqrt (D.p ^ 6 + D.p ^ 2)) ^ 2 + ‖k‖ ^ 2 +
        2 * (Real.sqrt (D.p ^ 6 + D.p ^ 2) * ‖k‖) by ring]
  have ha : max ((j : ℝ) * (j + 1)) ((s : ℝ) * (s + 1)) / h ≤
      ((s : ℝ) * (s + 1)) / h + ((j : ℝ) * (j + 1)) / h := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hh
    exact max_le (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  unfold laboratoryRotorPrice rotorPlateauPrice
  change _ + _ / h ≤ _ + _ / h + _ + _ / h
  linarith


/-- The first moment of the physical spatial momentum norm follows from
the true energy image, uniformly after each allowed spatial pose. -/
theorem posed_momentum_norm_secondMoment (a : Pose) (g : Lorentz) (hg : isRotation g a.2)
    {v w : x.H.E} (h : Graph x.D.energy.operator v w) :
    let law := x.C.charge.law (Canonical.AppliedControls.poseOp x a g v)
    Integrable (fun p : Four => ‖p.2‖ ^ 2) law ∧
      (∫ p : Four, ‖p.2‖ ^ 2 ∂law) ≤ ‖w‖ ^ 2 := by
  dsimp only
  let u := Canonical.AppliedControls.poseOp x a g v
  let z := Canonical.AppliedControls.poseOp x a g w
  let e (p : Four) : ℂ := p.1
  have he : Measurable e := by dsimp [e]; fun_prop
  have hz : Graph (x.C.charge.mult e) u z := by
    rw [← jointEnergy x.C]
    exact (pose_energy_graph a g hg v w).mp h
  have hb : ∀ᵐ p ∂x.C.charge.law u, ‖p.2‖ ^ 2 ≤ ‖e p‖ ^ 2 := by
    filter_upwards [coneAE x.C u] with p hp
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [show ‖e p‖ = |p.1| from Complex.norm_real _]
    exact (show ‖p.2‖ ≤ p.1 from hp).trans (le_abs_self _)
  have hw := (x.C.charge.domain e he u).mp hz.choose
  have hi : Integrable (fun p : Four => ‖p.2‖ ^ 2) (x.C.charge.law u) := by
    apply hw.mono' (by fun_prop)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb
  have hn : ‖z‖ = ‖w‖ := by
    change ‖QG.Spectral.translations x.C.charge c.hbar (0, c.length • a.1)
      (x.Q.boosts g w)‖ = ‖w‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine ⟨hi, ?_⟩
  rw [← hn, graphNorm _ he hz]
  exact integral_mono_ae hi hw hb

private theorem laboratoryRotorPrice_lower (D : Rotor d R) (j : ℕ) (k : Space3) :
    ‖k‖ ≤ laboratoryRotorPrice D j k ∧
      (j : ℝ) * (j + 1) / (2 * D.p ^ 3 * D.D ^ 2) ≤ laboratoryRotorPrice D j k := by
  let s := ⌈R * D.p⌉₊
  let h := (2 * D.p ^ 3 * D.D ^ 2)
  have hp : 0 ≤ D.p := zero_le_one.trans D.support.1
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have ha : (j : ℝ) * (j + 1) / h ≤
      max ((j : ℝ) * (j + 1)) ((s : ℝ) * (s + 1)) / h :=
    div_le_div_of_nonneg_right (le_max_left _ _) hh
  have ha₀ : 0 ≤ max ((j : ℝ) * (j + 1)) ((s : ℝ) * (s + 1)) / h := by positivity
  have hr : ‖k‖ ≤ Real.sqrt (D.p ^ 6 + max (‖k‖ ^ 2) (D.p ^ 2)) := by
    calc
      ‖k‖ = Real.sqrt (‖k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg k)).symm
      _ ≤ Real.sqrt (D.p ^ 6 + max (‖k‖ ^ 2) (D.p ^ 2)) :=
        Real.sqrt_le_sqrt ((le_max_left _ _).trans
          (le_add_of_nonneg_left (pow_nonneg hp 6)))
  exact ⟨hr.trans (le_add_of_nonneg_right ha₀), ha.trans (le_add_of_nonneg_left (by positivity))⟩

/-- Under a joint angular degree and laboratory Fourier momentum resolution
of an installed column, the exact rotor price domain requires precisely
the two separate finite moments. The pushforward equality is on the
actual wait spectrum. -/
theorem placedRotorWait_hasDeriv_iff_labMoments (E : Base x d R) (v : x.H.E)
    (ν : Measure (ℕ × Space3)) [IsFiniteMeasure ν]
    (hlaw : Measure.map (fun p => laboratoryRotorPrice E.frame p.1 p.2) ν =
      (placedRotorSpectrum E).law (E.install v)) :
    (∃ w, HasDerivAt (fun t => placedRotorWait E t (E.install v)) (-Complex.I • w) 0) ↔
      Integrable (fun p : ℕ × Space3 => ‖p.2‖ ^ 2) ν ∧
      Integrable (fun p : ℕ × Space3 =>
        ((p.1 : ℝ) * (p.1 + 1) / (2 * E.frame.p ^ 3 * E.frame.D ^ 2)) ^ 2) ν := by
  let D := E.frame
  let m (p : ℕ × Space3) := laboratoryRotorPrice D p.1 p.2
  let a (p : ℕ × Space3) := (p.1 : ℝ) * (p.1 + 1) / (2 * D.p ^ 3 * D.D ^ 2)
  let r (p : ℕ × Space3) := ‖p.2‖
  have hm : Measurable m := by dsimp [m, laboratoryRotorPrice]; fun_prop
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hp : 0 ≤ D.p := zero_le_one.trans D.support.1
  have hapos (p : ℕ × Space3) : 0 ≤ a p := by dsimp [a]; positivity
  have hrpos (p : ℕ × Space3) : 0 ≤ r p := by dsimp [r]; positivity
  have hprice : 0 ≤ rotorPlateauPrice D := by unfold rotorPlateauPrice; positivity
  change Measure.map m ν = _ at hlaw
  rw [placedRotorWait_hasDeriv_iff_secondMoment, ← hlaw,
    integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun e : ℝ => e ^ 2) (Measure.map m ν))
      hm.aemeasurable]
  change Integrable (fun p => m p ^ 2) ν ↔
    Integrable (fun p => r p ^ 2) ν ∧ Integrable (fun p => a p ^ 2) ν
  constructor
  · intro h
    refine ⟨h.mono' (hr.pow_const 2).aestronglyMeasurable ?_,
      h.mono' (ha.pow_const 2).aestronglyMeasurable ?_⟩
    · exact ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hrpos p) (laboratoryRotorPrice_lower D p.1 p.2).1 2
    · exact ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hapos p) (laboratoryRotorPrice_lower D p.1 p.2).2 2
  · rintro ⟨h₁, h₂⟩
    apply (((integrable_const ((rotorPlateauPrice D) ^ 2)).add h₁).add h₂).const_mul
      (3 : ℝ) |>.mono' (hm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h₃ : m p ^ 2 ≤ (rotorPlateauPrice D + r p + a p) ^ 2 :=
        pow_le_pow_left₀ ((hrpos p).trans (laboratoryRotorPrice_lower D p.1 p.2).1)
          (laboratoryRotorPrice_le D p.1 p.2) 2
      refine h₃.trans ?_
      change _ ≤ 3 * (rotorPlateauPrice D ^ 2 + r p ^ 2 + a p ^ 2)
      nlinarith [sq_nonneg (rotorPlateauPrice D - r p), sq_nonneg (r p - a p),
        sq_nonneg (a p - rotorPlateauPrice D)]


/-- The radial convolution shift from the physical relative phase has a
finite first (L^2) momentum moment. The bound holds for every orientation
allowed by the physical frame and for every finite radial input law with
a finite second moment. -/
theorem shiftedRotorMomentum_secondMoment (a : Pose) (g : Lorentz) (hg : isRotation g a.2)
    {v w : x.H.E} (h : Graph x.D.energy.operator v w) (ρ : Measure Space3) [IsFiniteMeasure ρ]
    (hρ : Integrable (fun k : Space3 => ‖k‖ ^ 2) ρ) :
    let scale := c.length / c.hbar
    let η := x.C.charge.law (Canonical.AppliedControls.poseOp x a g v)
    let weighted (q : Space3 × Four) := ‖q.1 - scale • q.2.2‖ ^ 2
    Integrable weighted (ρ.prod η) ∧
      (∫ q, weighted q ∂ρ.prod η) ≤
        2 * (η.real Set.univ * (∫ k : Space3, ‖k‖ ^ 2 ∂ρ) +
          scale ^ 2 * ρ.real Set.univ * ‖w‖ ^ 2) := by
  dsimp only
  let scale := c.length / c.hbar
  let η := x.C.charge.law (Canonical.AppliedControls.poseOp x a g v)
  let weighted (q : Space3 × Four) := ‖q.1 - scale • q.2.2‖ ^ 2
  let base (q : Space3 × Four) := ‖q.1‖ ^ 2 + scale ^ 2 * ‖q.2.2‖ ^ 2
  change Integrable weighted (ρ.prod η) ∧
    (∫ q, weighted q ∂ρ.prod η) ≤ _
  let := x.C.charge.finite (Canonical.AppliedControls.poseOp x a g v)
  obtain ⟨hη, hηb⟩ := posed_momentum_norm_secondMoment a g hg h
  have hb (q : Space3 × Four) : weighted q ≤ 2 * base q := by
    have hn : ‖scale • q.2.2‖ = |scale| * ‖q.2.2‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hle := norm_sub_le q.1 (scale • q.2.2)
    rw [hn] at hle
    calc
      weighted q ≤ (‖q.1‖ + |scale| * ‖q.2.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ 2 * (‖q.1‖ ^ 2 + (|scale| * ‖q.2.2‖) ^ 2) := by
        nlinarith [sq_nonneg (‖q.1‖ - |scale| * ‖q.2.2‖)]
      _ = 2 * base q := by simp only [base, mul_pow, sq_abs]
  have hb₁ := hρ.comp_fst (ν := η)
  have hb₂ := (hη.comp_snd (μ := ρ)).const_mul (scale ^ 2)
  have hbase : Integrable base (ρ.prod η) := hb₁.add hb₂
  have hi : Integrable weighted (ρ.prod η) := by
    apply (hbase.const_mul 2).mono' (by dsimp [weighted]; fun_prop)
    exact ae_of_all _ fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb q
  refine ⟨hi, (integral_mono hi (hbase.const_mul 2) hb).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  unfold base
  rw [integral_add hb₁ hb₂, integral_const_mul,
    integral_fun_fst (fun k : Space3 => ‖k‖ ^ 2),
    integral_fun_snd (fun p : Four => ‖p.2‖ ^ 2), smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hc : 0 ≤ scale ^ 2 * ρ.real Set.univ := by
    rw [measureReal_def]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  exact add_le_add_right (mul_le_mul_of_nonneg_left hηb hc)
    (η.real Set.univ * (∫ k : Space3, ‖k‖ ^ 2 ∂ρ))


section Run

open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : Field x}
  {J : ℝ} {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
  {i : Bool} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {O : Canonical.BH.Occupation B} {h : R ≥ O.first}
  {ε C δ : ℝ} {Q : Plan M O i h d ε C δ} {r : Q.Settings}

/-- The remaining rotor input on the original run can be supplied by
the laboratory Fourier and angular measures of the three installed columns. -/
theorem engineTransport_of_labRotorMoments (V : Run Q r)
    (hfield : ∀ j : Fin 3, ∃ a, Graph x.D.energy.operator (Q.incoming (ket j)) a)
    (hrotor : ∀ j : Fin 3, ∃ ν : Measure (ℕ × Space3), IsFiniteMeasure ν ∧
      Measure.map (fun p => laboratoryRotorPrice Q.base.frame p.1 p.2) ν =
        (placedRotorSpectrum Q.base).law (Q.base.install (Q.incoming (ket j))) ∧
      Integrable (fun p : ℕ × Space3 => ‖p.2‖ ^ 2) ν ∧
      Integrable (fun p : ℕ × Space3 =>
        ((p.1 : ℝ) * (p.1 + 1) / (2 * Q.base.frame.p ^ 3 * Q.base.frame.D ^ 2)) ^ 2) ν) :
    EngineTransport V := by
  apply engineTransport_of_loaded_entrance_factors V hfield
  intro j
  obtain ⟨ν, hν, hlaw, hr, ha⟩ := hrotor j
  exact (placedRotorWait_hasDeriv_iff_labMoments Q.base (Q.incoming (ket j)) ν hlaw).mpr ⟨hr, ha⟩

end Run

end QG.Scalar.Records
