import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Canonical.Native
import QG.Spectral.Translations

/-! The bare generator on the installed field, equipment and inactive dial. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

variable {A B C D F G H : Hilbert}

private def liftLeft (J : Split A B C) (U : Unitary A A) : Unitary C C where
  toFun := J.left.pull (unitaryOp U)
  invFun := J.left.pull (unitaryOp U.symm)
  left_inv := by
    have h : (J.left.pull (unitaryOp U.symm)).comp (J.left.pull (unitaryOp U)) = 1 := by
      apply onTotal (pairTotal J)
      rintro ⟨a, b⟩
      simp only [ContinuousLinearMap.comp_apply, J.first, one_apply_eq_self]
      exact congrArg (fun v => J.pair v b) (U.symm_apply_apply a)
    exact fun v => DFunLike.congr_fun h v
  right_inv := by
    have h : (J.left.pull (unitaryOp U)).comp (J.left.pull (unitaryOp U.symm)) = 1 := by
      apply onTotal (pairTotal J)
      rintro ⟨a, b⟩
      simp only [ContinuousLinearMap.comp_apply, J.first, one_apply_eq_self]
      exact congrArg (fun v => J.pair v b) (U.apply_symm_apply a)
    exact fun v => DFunLike.congr_fun h v
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr (by
    rw [← pullAdjoint J.left.toOperation,
      show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
    apply onTotal (pairTotal J)
    rintro ⟨a, b⟩
    simp only [ContinuousLinearMap.comp_apply, J.first, one_apply_eq_self]
    exact congrArg (fun v => J.pair v b) (U.symm_apply_apply a))

private theorem liftLeft_pair (J : Split A B C) (U : Unitary A A) (a : A.E) (b : B.E) :
    liftLeft J U (J.pair a b) = J.pair (U a) b :=
  J.first _ _ _

private def phaseGroup (S : Spectrum A) (k t : ℝ) : Unitary A A :=
  QG.Spectral.unitaryPhase S (waveBB (k * t)) (by
    rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

private theorem phaseGroup_add (S : Spectrum A) (k s t : ℝ) (v : A.E) :
    phaseGroup S k s (phaseGroup S k t v) = phaseGroup S k (s + t) v := by
  change S.bounded (wave (k * s)) (S.bounded (wave (k * t)) v) =
    S.bounded (wave (k * (s + t))) v
  rw [boundedMul S (waveBB _) (waveBB _), ← waveAdd, mul_add]

private def bareGroup (J : Split F B G) (K : Split G D H)
    (U : Unitary A F) (P : Spectrum A) (Q : Spectrum B) (k t : ℝ) : Unitary H H :=
  liftLeft K
    ((liftLeft (swapLegs J) (phaseGroup Q k t)).trans
      (liftLeft J ((U.symm.trans (phaseGroup P k t)).trans U)))

private theorem bareGroup_pair (J : Split F B G) (K : Split G D H)
    (U : Unitary A F) (P : Spectrum A) (Q : Spectrum B) (k t : ℝ)
    (v : F.E) (a : B.E) (z : D.E) :
    bareGroup J K U P Q k t (K.pair (J.pair v a) z) =
      K.pair (J.pair (U (phaseGroup P k t (U.symm v))) (phaseGroup Q k t a)) z := by
  simp only [bareGroup, liftLeft_pair, LinearIsometryEquiv.trans_apply]
  rw [show liftLeft (swapLegs J) (phaseGroup Q k t) (J.pair v a) =
      J.pair v (phaseGroup Q k t a) from liftLeft_pair (swapLegs J) _ a v,
    liftLeft_pair]
  rfl

theorem splitTriple_total (J : Split F B G) (K : Split G D H) :
    Total (fun p : (F.E × B.E) × D.E => K.pair (J.pair p.1.1 p.1.2) p.2) := by
  let M := Submodule.span ℂ
    (Set.range (fun p : (F.E × B.E) × D.E => K.pair (J.pair p.1.1 p.1.2) p.2))
  apply (totalSpan _).mpr
  apply Dense.of_closure
  apply K.full.mono
  change Submodule.span ℂ {w | ∃ u z, w = K.pair u z} ≤ M.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨u, z, rfl⟩
  let S := M.topologicalClosure.comap (pairWith K z).toLinearMap
  have hS : IsClosed (S : Set G.E) :=
    M.isClosed_topologicalClosure.preimage (pairWith K z).continuous
  have hspan : Submodule.span ℂ {w | ∃ v a, w = J.pair v a} ≤ S :=
    Submodule.span_le.mpr (by
      rintro _ ⟨v, a, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨((v,a),z),rfl⟩))
  exact closure_minimal hspan hS (J.full u)

private theorem bareGroup_add (J : Split F B G) (K : Split G D H)
    (U : Unitary A F) (P : Spectrum A) (Q : Spectrum B) (k s t : ℝ) (w : H.E) :
    bareGroup J K U P Q k s (bareGroup J K U P Q k t w) =
      bareGroup J K U P Q k (s + t) w := by
  have h : (bareGroup J K U P Q k t).trans (bareGroup J K U P Q k s) =
      bareGroup J K U P Q k (s + t) := by
    apply unitaryOnTotal (splitTriple_total J K)
    rintro ⟨⟨v,a⟩,z⟩
    simp only [LinearIsometryEquiv.trans_apply, bareGroup_pair,
      LinearIsometryEquiv.symm_apply_apply, phaseGroup_add]
  exact DFunLike.congr_fun h w


private def bareLaw (P : Spectrum A) (Q : Spectrum B) (k : ℝ)
    (v : A.E) (a : B.E) (z : D.E) : Measure ℝ :=
  ENNReal.ofReal (‖z‖ ^ 2) •
    Measure.map (fun e : ℝ × ℝ => k * (e.1 + e.2)) ((P.law v).prod (Q.law a))

private theorem bareLaw_finite (P : Spectrum A) (Q : Spectrum B) (k : ℝ)
    (v : A.E) (a : B.E) (z : D.E) : IsFiniteMeasure (bareLaw P Q k v a z) := by
  let := P.finite v
  let := Q.finite a
  let f (e : ℝ × ℝ) := k * (e.1 + e.2)
  let μ := (P.law v).prod (Q.law a)
  let : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
  exact (μ.map f).smul_finite ENNReal.ofReal_ne_top

private theorem bareGroup_character (J : Split F B G) (K : Split G D H)
    (U : Unitary A F) (P : Spectrum A) (Q : Spectrum B) (k t : ℝ)
    (v : F.E) (a : B.E) (z : D.E) :
    ⟪K.pair (J.pair v a) z, bareGroup J K U P Q k t (K.pair (J.pair v a) z)⟫_ℂ =
      ∫ e, wave t e ∂bareLaw P Q k (U.symm v) a z := by
  let := P.finite (U.symm v)
  let := Q.finite a
  have hm : Measurable (fun e : ℝ × ℝ => k * (e.1 + e.2)) := by fun_prop
  have hp (e : ℝ × ℝ) : wave t (k * (e.1 + e.2)) = wave (k * t) e.1 * wave (k * t) e.2 := by
    simp only [wave, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hi := U.inner_map_map (U.symm v) (phaseGroup P k t (U.symm v))
  rw [U.apply_symm_apply] at hi
  rw [bareGroup_pair, K.inner, J.inner, hi]
  change (⟪U.symm v, P.bounded (wave (k * t)) (U.symm v)⟫_ℂ *
      ⟪a, Q.bounded (wave (k * t)) a⟫_ℂ) * ⟪z,z⟫_ℂ =
    ∫ e, wave t e ∂bareLaw P Q k (U.symm v) a z
  rw [boundedDiag P (waveBB _), boundedDiag Q (waveBB _), bareLaw,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    integral_map_of_stronglyMeasurable hm (waveBB t).1.stronglyMeasurable]
  simp_rw [hp]
  rw [integral_prod_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.coe_smul, smul_eq_mul, mul_comm]

private theorem bareLaw_nonnegative (P : Spectrum A) (Q : Spectrum B) (k : ℝ)
    (hP : P.nonnegative) (hQ : Q.nonnegative) (hk : 0 ≤ k)
    (v : A.E) (a : B.E) (z : D.E) :
    bareLaw P Q k v a z (Set.Iio 0) = 0 := by
  let := P.finite v
  let := Q.finite a
  let f (e : ℝ × ℝ) := k * (e.1 + e.2)
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hs : MeasurableSet {e | 0 ≤ f e} := measurableSet_le measurable_const hm
  have hpos : ∀ᵐ e ∂(P.law v).prod (Q.law a), 0 ≤ f e := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards [positiveAE hP v] with p hp
    filter_upwards [positiveAE hQ a] with q hq
    exact mul_nonneg hk (add_nonneg hp hq)
  have hmap : ∀ᵐ e ∂Measure.map f ((P.law v).prod (Q.law a)), 0 ≤ e :=
    (ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr hpos
  have h := Measure.ae_smul_measure hmap (ENNReal.ofReal (‖z‖ ^ 2))
  change bareLaw P Q k v a z {e | e < 0} = 0
  simpa only [bareLaw, f, ae_iff, not_le] using h

/-- The free spectral generator is the scaled sum of the field and equipment
energies on the two installed splits. The dial remains fixed. Its scalar
law on any product vector is the scaled convolution times the dial mass. -/
theorem autonomousBare_exists (J : Split F B G) (K : Split G D H)
    (U : Unitary A F) (P : Spectrum A) (Q : Spectrum B) {k : ℝ}
    (hP : P.nonnegative) (hQ : Q.nonnegative) (hk : 0 ≤ k) :
    ∃ S : Spectrum H, S.nonnegative ∧
      (∀ v a z, S.law (K.pair (J.pair v a) z) = bareLaw P Q k (U.symm v) a z) ∧
      ∀ t v a z, S.bounded (forward 1 t) (K.pair (J.pair v a) z) =
        K.pair (J.pair (U (P.bounded (wave (k * (-t))) (U.symm v)))
          (Q.bounded (wave (k * (-t))) a)) z := by
  obtain ⟨S, hS, hw⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines (bareGroup J K U P Q k) (bareGroup_add J K U P Q k)
    (μ := fun p => bareLaw P Q k (U.symm p.1.1) p.1.2 p.2) (splitTriple_total J K)
    (fun p => bareLaw_finite P Q k (U.symm p.1.1) p.1.2 p.2)
    (fun p t => bareGroup_character J K U P Q k t p.1.1 p.1.2 p.2)
  refine ⟨S, ?_, fun v a z => hS ((v,a),z), ?_⟩
  · apply onTotal (splitTriple_total J K)
    rintro ⟨⟨v,a⟩,z⟩
    rw [zero_apply]
    apply (lawZero S measurableSet_Iio _).mp
    rw [hS ((v,a),z)]
    exact bareLaw_nonnegative P Q k hP hQ hk (U.symm v) a z
  · intro t v a z
    rw [forwardWave, div_one, ← hw, bareGroup_pair]
    rfl

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} (E : Base x d R)

private theorem barePhase (t : ℝ) :
    wave ((c.length / c.hbar) * (-t)) = forward c.hbar (c.length * t) := by
  rw [forwardWave]
  congr 1
  ring

/-- Supply the bare generator on the actual continuum carrier before
installing either the dial tick or the compressed control. -/
theorem continuumAutonomousBare_exists {D : Dial R} (parts : Split E.kit.H D.H H) :
    ∃ S : Spectrum H, S.nonnegative ∧
      ∀ t v a, S.bounded (forward 1 t) (parts.pair v a) =
        parts.pair (E.kit.free (c.length * t) v) a := by
  obtain ⟨S, hS, _, hw⟩ := autonomousBare_exists E.kit.split parts (k := c.length / c.hbar)
    (LinearIsometryEquiv.refl ℂ x.H.E) x.D.energy E.kit.A x.D.positive E.kit.nonnegative
    (div_nonneg (Real.sqrt_nonneg _) c.quantum.le)
  refine ⟨S, hS, fun t a z => ?_⟩
  have he : S.bounded (forward 1 t) = parts.left.pull (unitaryOp (E.kit.free (c.length * t))) := by
    apply onTotal (splitTriple_total E.kit.split parts)
    rintro ⟨⟨v,b⟩,a⟩
    rw [hw, parts.first]
    rw [barePhase]
    change parts.pair (E.kit.split.pair (x.D.energy.bounded (forward c.hbar (c.length * t)) v)
      (E.kit.A.bounded (forward c.hbar (c.length * t)) b)) a =
      parts.pair (E.kit.free (c.length * t) (E.kit.split.pair v b)) a
    rw [E.kit.action, Realized.wait, x.D.wait]
  rw [he, parts.first]
  rfl

/-- For a registered native field the same physical split carries the
site energy through its embedding. Equipment and dial keep their coordinates. -/
theorem nativeAutonomousBare_exists (Y : Engine E) (i : Canonical.Native.Index x) :
    ∃ S : Spectrum Y.H, S.nonnegative ∧
      ∀ t v a z,
        S.bounded (forward 1 t) (Y.parts.pair (E.kit.split.pair v a) z) =
          Y.parts.pair (E.kit.split.pair (i.wait (c.length * t) v)
            (E.kit.A.bounded (forward c.hbar (c.length * t)) a)) z := by
  let D := (x.Q.cutoff.law i.site i.level.level).dyn
  obtain ⟨S, hS, _, hw⟩ := autonomousBare_exists E.kit.split Y.parts (k := c.length / c.hbar)
    (x.Q.embed i.site) i.energy E.kit.A D.positive E.kit.nonnegative
    (div_nonneg (Real.sqrt_nonneg _) c.quantum.le)
  refine ⟨S, hS, fun t v a z => ?_⟩
  rw [hw, barePhase]
  change _ = Y.parts.pair (E.kit.split.pair
    (x.Q.embed i.site (D.S.act (.wait (c.length * t)) ((x.Q.embed i.site).symm v))) _) z
  rw [D.wait]
  rfl

end QG.Scalar.Records
