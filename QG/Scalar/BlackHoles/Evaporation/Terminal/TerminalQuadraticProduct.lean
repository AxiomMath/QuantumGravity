import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticDilation
import QG.Scalar.Laboratory.Resets.ResetSchwartzExchange

/-! Strong differentiation of the three-factor terminal lift on the finite Hermite core. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace SchwartzMap LineDeriv Topology

namespace QG.Scalar.Evaporation.TerminalQuadraticProduct

open ScalarModel Oscillator Recognition QG.Scalar.Laboratory QG.Scalar.Geometry.PriorGaussian
open TerminalOscillatorLift TerminalQuadraticGenerator TerminalQuadraticDilation
open private canonical_position_lineDeriv from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticDilation

variable {n : ℕ}

private abbrev Wave (n : ℕ) := 𝓢(Coord n, ℂ)
private abbrev PositionMap (n : ℕ) := Coord n →L[ℝ] Coord n
private abbrev Change (n : ℕ) := Coord n ≃L[ℝ] Coord n
private abbrev axis (i : Fin n) : Coord n := EuclideanSpace.single i 1

private theorem oscillator_positive : (0 : ℝ) < 1 / 2 := by norm_num
private theorem oscillator_nonzero : (1 / 2 : ℝ) ≠ 0 := oscillator_positive.ne'

private abbrev lp (f : Wave n) : Osc n := SchwartzMap.toLpCLM ℂ ℂ 2 volume f

private def field (q p : Coord n) : Wave n →L[ℂ] Wave n :=
  resetPosition q + (-Complex.I * (1 / 2 : ℂ)) • LineDeriv.lineDerivOpCLM ℂ (Wave n) p

private theorem field_def (q p : Coord n) (f : Wave n) :
    field q p f = resetPosition q f + (-Complex.I * (1 / 2 : ℂ)) • ∂_{p} f := rfl

private theorem field_apply (q p : Coord n) (f : Wave n) (x : Coord n) :
    field q p f x = (⟪x,q⟫_ℝ : ℂ) * f x +
      (-Complex.I * (1 / 2 : ℂ)) * fderiv ℝ (⇑f) x p := by
  rw [field_def]
  simp only [add_apply, smul_apply, smul_eq_mul, resetPosition_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]

private theorem position_field (q : Coord n) (f : Wave n) : field q 0 f = resetPosition q f := by
  ext x : 1
  rw [field_apply, resetPosition_apply, map_zero, mul_zero, add_zero]

private theorem momentum_field (p : Coord n) (f : Wave n) :
    field 0 p f = (-Complex.I * (1 / 2 : ℂ)) • ∂_{p} f := by
  ext x : 1
  simp only [field_apply, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_add,
    smul_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private theorem position_axis (i : Fin n) (f : Wave n) :
    field (axis i) 0 f = schwartzCanonical (1 / 2) (.inl i) f := by
  rw [position_field]
  ext x : 1
  simp [resetPosition_apply, schwartzCanonical_apply, canonical, axis,
    EuclideanSpace.inner_single_right]

private theorem momentum_axis (i : Fin n) (f : Wave n) :
    field 0 (axis i) f = schwartzCanonical (1 / 2) (.inr i) f := by
  rw [momentum_field]
  unfold schwartzCanonical
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private theorem coordinates_sum (q : Coord n) : ∑ i : Fin n, q i • axis i = q := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr q

private def coefficient (q p : Coord n) : Variable n → ℝ := Sum.elim (fun i => q i) (fun i => p i)

/-- The sum of absolute position or momentum coordinates in the original orthonormal basis. -/
def coordinateSum (q : Coord n) : ℝ := ∑ i : Fin n, |q i|

private theorem coefficient_sum (q p : Coord n) :
    ∑ v, |coefficient q p v| = coordinateSum q + coordinateSum p := by
  rw [Fintype.sum_sum_type]
  rfl

private theorem field_sum (q p : Coord n) (f : Wave n) :
    field q p f = ∑ v, (coefficient q p v : ℂ) • schwartzCanonical (1 / 2) v f := by
  ext x : 1
  rw [field_apply, Fintype.sum_sum_type]
  have hq : ⟪x,q⟫_ℝ = ∑ i : Fin n, q i * x i := by
    calc
      _ = ⟪x, ∑ i : Fin n, q i • axis i⟫_ℝ := by rw [coordinates_sum]
      _ = _ := by simp [inner_sum, real_inner_smul_right, axis, EuclideanSpace.inner_single_right]
  have hp : fderiv ℝ (⇑f) x p = ∑ i : Fin n, p i • fderiv ℝ (⇑f) x (axis i) := by
    conv_lhs => rw [← coordinates_sum p]
    simp only [map_sum, map_smul]
  rw [hq, hp, Complex.ofReal_sum]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, Complex.ofReal_mul,
    coefficient, Sum.elim_inl, Sum.elim_inr, ← position_axis, ← momentum_axis,
    position_field, momentum_field, resetPosition_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp only [axis, EuclideanSpace.inner_single_right, one_mul, conj_trivial, Finset.sum_mul,
    Finset.mul_sum, Complex.real_smul]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

private def fieldPoly (q p : Coord n) : Module.End ℂ (CorePoly n) :=
  ∑ v, (coefficient q p v : ℂ) • polyOp (1 / 2) v

private theorem fieldPoly_realize (q p : Coord n) (f : CorePoly n) :
    field q p (schwartzRealize oscillator_positive f) =
      schwartzRealize oscillator_positive (fieldPoly q p f) := by
  rw [field_sum]
  change _ = schwartzEmbedding oscillator_positive (fieldPoly q p f)
  simp only [fieldPoly, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  congr 1
  funext v
  rw [show schwartzEmbedding oscillator_positive (polyOp (1 / 2) v f) =
    schwartzRealize oscillator_positive (polyOp (1 / 2) v f) from rfl, schwartz_polyOp]

private theorem two_field_core_bound {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc n) (f : CorePoly n)
    (q p u v : Coord n) :
    ‖lp (field q p (field u v (schwartzRealize oscillator_positive f)))‖ ≤
      (2 * ((coordinateSum q + coordinateSum p) * (coordinateSum u + coordinateSum v))) *
        ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖ := by
  let C := ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖
  have hScale : scale (1 / 2) ^ 2 = 1 / 4 := by
    rw [scale, Real.sq_sqrt (by norm_num)]
    norm_num
  have hLetter (a b : Variable n) :
      ‖core oscillator_positive U (polyOp (1 / 2) a (polyOp (1 / 2) b f))‖ ≤ 2 * C := by
    simpa only [hScale, show (8 : ℝ) * (1 / 4) = 2 by norm_num, C] using
      two_letter_core_bound oscillator_positive U f a b
  rw [fieldPoly_realize, fieldPoly_realize]
  change ‖hermiteLp oscillator_positive (fieldPoly q p (fieldPoly u v f))‖ ≤ _
  rw [← core_coord oscillator_positive U, U.norm_map]
  simp only [fieldPoly, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  calc
    _ ≤ ∑ a : Variable n, ∑ b : Variable n,
        |coefficient u v a| * (|coefficient q p b| * (2 * C)) := by
      refine norm_sum_le_of_le _ fun a _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine norm_sum_le_of_le _ fun b _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hLetter b a) (abs_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, coefficient_sum, C]
      ring

private theorem field_shear (B : PositionMap n) (hB : B.adjoint = B)
    (q p : Coord n) (f : Wave n) :
    field q p (resetShearSchwartz (1 / 2) B f) =
      resetShearSchwartz (1 / 2) B (field (q + B p) p f) := by
  rw [field_def, field_def, resetShear_position,
    resetShear_derivative oscillator_nonzero B hB, ← map_smul, ← map_add]
  congr 1
  have hPos : resetPosition (q + B p) f = resetPosition q f + resetPosition (B p) f := by
    ext x : 1
    simp only [resetPosition_apply, inner_add_right, Complex.ofReal_add, add_apply, add_mul]
  rw [hPos, smul_add, smul_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hMul : (-Complex.I * (1 / 2 : ℂ)) * (Complex.I / (1 / 2 : ℂ)) = 1 := by
    field_simp
    linear_combination -Complex.I_mul_I
  rw [hMul, one_smul]
  abel

private theorem field_configuration (A : Change n) (v : Coord n) (f : Wave n) :
    field 0 v (resetConfigurationSchwartz A f) =
      resetConfigurationSchwartz A (field 0 (A v) f) := by
  rw [momentum_field, momentum_field, resetConfiguration_derivative, map_smul]

private theorem field_exchange (v : Coord n) (f : Wave n) :
    field v 0 (resetExchangeSchwartz oscillator_nonzero f) =
      -resetExchangeSchwartz oscillator_nonzero (field 0 v f) := by
  rw [position_field, momentum_field, resetExchange_position, map_smul, ← neg_smul]
  push_cast
  ring_nf


private theorem norm_lp_shear (B : PositionMap n) (f : Wave n) :
    ‖lp (resetShearSchwartz (1 / 2) B f)‖ = ‖lp f‖ := by
  simpa only [SchwartzMap.toLpCLM_apply, LinearIsometryEquiv.norm_map] using
    congrArg norm (resetShearSchwartz_toLp (1 / 2) B f)

private theorem norm_lp_configuration (A : Change n) (f : Wave n) :
    ‖lp (resetConfigurationSchwartz A f)‖ = ‖lp f‖ := by
  simpa only [SchwartzMap.toLpCLM_apply, LinearIsometryEquiv.norm_map] using
    congrArg norm (resetConfigurationSchwartz_toLp A f)

private theorem norm_lp_exchange (f : Wave n) :
    ‖lp (resetExchangeSchwartz oscillator_nonzero f)‖ = ‖lp f‖ := by
  simpa only [SchwartzMap.toLpCLM_apply, LinearIsometryEquiv.norm_map] using
    congrArg norm (resetExchangeSchwartz_toLp oscillator_nonzero f)

private theorem coordinateSum_axis (i : Fin n) : coordinateSum (axis i) = 1 := by
  simp [coordinateSum, axis, EuclideanSpace.single, PiLp.single_apply, apply_ite abs]

private theorem coordinateSum_zero : coordinateSum (0 : Coord n) = 0 := by
  simp [coordinateSum]

private theorem norm_core_le {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) :
    ‖lp (schwartzRealize oscillator_positive p)‖ ≤
      ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) p)‖ := by
  change ‖hermiteLp oscillator_positive p‖ ≤ _
  rw [← core_coord oscillator_positive U, U.norm_map]
  have h := halfWeight_mono_norm oscillator_positive U (Nat.zero_le (2 * 1)) p
  have hz : halfWeight (n := n) 0 = fun _ => 1 := by funext m; simp [halfWeight]
  rw [halfWeight_even, hz, weight_one, Module.End.one_apply] at h
  exact h

private def positionSquare (f : Wave n) : Wave n :=
  ∑ i : Fin n, field (axis i) 0 (field (axis i) 0 f)

private theorem positionSquare_apply (f : Wave n) (x : Coord n) :
    positionSquare f x = (‖x‖ ^ 2 : ℝ) * f x := by
  rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, Finset.sum_mul]
  simp only [positionSquare, sum_apply, position_field, resetPosition_apply, axis,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, pow_two, Complex.ofReal_mul,
    mul_assoc]

private theorem positionSquare_moment (f : Wave n) :
    MemLp (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * lp f q) 2 volume ∧
      sqRep volume (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * lp f q) = lp (positionSquare f) := by
  have he : (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * lp f q) =ᵐ[volume] positionSquare f := by
    filter_upwards [f.coeFn_toLp 2 volume] with x hx
    change (‖x‖ ^ 2 : ℝ) * f.toLp 2 volume x = _
    rw [hx, positionSquare_apply]
  have hMem := ((positionSquare f).memLp 2 volume).ae_eq he.symm
  exact ⟨hMem, Lp.ext ((sqCoe hMem).trans
    (he.trans ((positionSquare f).coeFn_toLp 2 volume).symm))⟩

/-- Entrywise mixed coefficient budget after transport through the lower chirp.
The map B is the lower chirp on the adjoint path. -/
def mixedBudget (B T : PositionMap n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |T (axis i) j| * (1 + coordinateSum (B (axis j)))

/-- Quadratic position budget of the actual normalized Fourier receiver,
after both prior factors. -/
def fourierBudget (A : Change n) (B : PositionMap n) : ℝ :=
  2 * ∑ i : Fin n, (coordinateSum (A (axis i)) + coordinateSum (B (A (axis i)))) ^ 2

/-- Strong-derivative cost for the literal three factors at one path parameter. -/
def generatorBudget (A : Change n) (K DK DA DM : PositionMap n) : ℝ :=
  let T := DA.comp A.symm.toContinuousLinearMap
  (2 * (n : ℝ)) * ‖DK‖ + (|halfTrace T| + 4 * mixedBudget (-K) T) +
    ‖DM‖ * fourierBudget A (-K)

private theorem chirped_mixed_bound (B : PositionMap n) (hB : B.adjoint = B) {H : Hilbert}
    (U : H.E ≃ₗᵢ[ℂ] Osc n) (f : CorePoly n) (i j : Fin n) :
    ‖lp (schwartzCanonical (1 / 2) (.inl i)
      (∂_{axis j} (resetShearSchwartz (1 / 2) B (schwartzRealize oscillator_positive f))))‖ ≤
      (4 * (1 + coordinateSum (B (axis j)))) *
        ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖ := by
  rw [canonical_position_lineDeriv, ← position_axis, ← momentum_axis]
  simp only [field_shear _ hB, map_zero, add_zero, zero_add, map_smul, norm_smul,
    norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_lp_shear]
  have hb := two_field_core_bound U f (axis i) 0 (B (axis j)) (axis j)
  rw [coordinateSum_axis, coordinateSum_axis, coordinateSum_zero, add_zero, one_mul] at hb
  calc
    _ ≤ 2 * ((2 * (coordinateSum (B (axis j)) + 1)) *
        ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

/-- The chirped input to the dilation keeps one original oscillator number weight.
The derivative of its quadratic phase contributes a second position letter. -/
theorem dilationGenerator_chirped_onCore (B T : PositionMap n) (hB : B.adjoint = B)
    (a : ℝ) {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc n) (f : CorePoly n) :
    ‖lp (dilationGenerator a T (resetShearSchwartz (1 / 2) B (schwartzRealize oscillator_positive f)))‖ ≤
      (|a| + 4 * mixedBudget B T) *
        ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖ := by
  let C := ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖
  simp only [dilationGenerator, map_add, map_sum, map_smul]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ |a| * C + ∑ i : Fin n, ∑ j : Fin n,
        |T (axis i) j| * ((4 * (1 + coordinateSum (B (axis j)))) * C) := by
      apply add_le_add
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_lp_shear]
        exact mul_le_mul_of_nonneg_left (norm_core_le U f) (abs_nonneg _)
      · refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (chirped_mixed_bound B hB U f i j) (abs_nonneg _)
    _ = _ := by
      rw [add_mul, mixedBudget]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem upper_moment_bound (A : Change n) (B : PositionMap n)
    (hB : B.adjoint = B) {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc n) (f : CorePoly n) :
    ‖lp (positionSquare (resetExchangeSchwartz oscillator_nonzero
      (resetConfigurationSchwartz A (resetShearSchwartz (1 / 2) B
        (schwartzRealize oscillator_positive f)))))‖ ≤
      fourierBudget A B *
        ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖ := by
  let g := schwartzRealize oscillator_positive f
  let C := ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖
  change ‖lp (positionSquare (resetExchangeSchwartz oscillator_nonzero
    (resetConfigurationSchwartz A (resetShearSchwartz (1 / 2) B g))))‖ ≤ fourierBudget A B * C
  simp only [positionSquare, field_exchange, map_neg, neg_neg, field_configuration,
    field_shear _ hB, zero_add, map_sum]
  calc
    _ ≤ ∑ i : Fin n, (2 * (coordinateSum (A (axis i)) + coordinateSum (B (A (axis i)))) ^ 2) * C := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_lp_exchange, norm_lp_configuration, norm_lp_shear]
      have hi := two_field_core_bound U f (B (A (axis i))) (A (axis i)) (B (A (axis i))) (A (axis i))
      simpa only [g, C, pow_two, add_comm (coordinateSum (A (axis i)))] using hi
    _ = _ := by
      simp only [fourierBudget, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The upper chirp sees the quadratic position moment of the actual Fourier
representative. Two normalized Fourier quadrature identities turn the
moment into squared momentum on the pulled-back chirped input. -/
theorem upper_position_moment_onCore (A : Change n) (B : PositionMap n)
    (hB : B.adjoint = B) {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc n) (f : CorePoly n) :
    let g := resetCoordinateExchange n oscillator_nonzero (linearChange A
      (quadraticPhase (1 / 2) B (hermiteLp oscillator_positive f)))
    MemLp (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * g q) 2 volume ∧
      ‖sqRep volume (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * g q)‖ ≤ fourierBudget A B *
        ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) f)‖ := by
  obtain ⟨h, he⟩ := positionSquare_moment (resetExchangeSchwartz oscillator_nonzero
    (resetConfigurationSchwartz A (resetShearSchwartz (1 / 2) B (schwartzRealize oscillator_positive f))))
  simp only [lp, SchwartzMap.toLpCLM_apply, resetExchangeSchwartz_toLp, resetConfigurationSchwartz_toLp,
    resetShearSchwartz_toLp] at h he
  exact ⟨h, (le_of_eq (congrArg norm he)).trans (upper_moment_bound A B hB U f)⟩


private theorem stronglyContinuous_of_Schwartz (V : ℝ → Osc n ≃ₗᵢ[ℂ] Osc n)
    {s : Set ℝ} {t : ℝ} (h : ∀ f : Wave n, ContinuousWithinAt (fun r => V r (lp f)) s t)
    (v : Osc n) : ContinuousWithinAt (fun r => V r v) s t := by
  have hdense : DenseRange (lp (n := n)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨f, rfl⟩, hfv⟩ := Metric.mem_closure_iff.mp (hdense v) (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp (h f) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun r hr hrt => ?_⟩
  calc
    _ ≤ dist (V r v) (V r (lp f)) + dist (V r (lp f)) (V t (lp f)) +
        dist (V t (lp f)) (V t v) := by
      calc
        _ ≤ dist (V r v) (V r (lp f)) + dist (V r (lp f)) (V t v) :=
          dist_triangle _ _ _
        _ ≤ dist (V r v) (V r (lp f)) +
            (dist (V r (lp f)) (V t (lp f)) + dist (V t (lp f)) (V t v)) :=
          add_le_add_right (dist_triangle _ _ _) _
        _ = _ := (add_assoc _ _ _).symm
    _ < _ := by
      rw [(V r).isometry.dist_eq, (V t).isometry.dist_eq, dist_comm (lp f) v]
      linarith [hc hr hrt]

private theorem upper_stronglyContinuous {M : ℝ → PositionMap n} {DM : PositionMap n}
    {s : Set ℝ} {t : ℝ} (hM : HasDerivWithinAt M DM s t) (v : Osc n) :
    ContinuousWithinAt (fun r => (upperShear oscillator_nonzero (M r)).symm v) s t := by
  apply stronglyContinuous_of_Schwartz _ _ v
  intro f
  have hPosition := (positionSquare_moment (resetExchangeSchwartz oscillator_nonzero f)).1
  simp only [SchwartzMap.toLpCLM_apply, resetExchangeSchwartz_toLp] at hPosition
  obtain ⟨_, h', _⟩ := adjoint_upperShear_hasDerivWithinAt hM (lp f) oscillator_nonzero hPosition
  exact h'.continuousWithinAt

private theorem dilation_stronglyContinuous {s : Set ℝ} (hs : Convex ℝ s)
    (A : ℝ → Change n) (DA : ℝ → PositionMap n)
    (hA : ∀ t ∈ s, HasDerivWithinAt (fun r => (A r).toContinuousLinearMap) (DA t) s t)
    {R : ℝ} (hR : 1 ≤ R)
    (hBound : ∀ t ∈ s, ‖(A t).symm.toContinuousLinearMap‖ ≤ R ∧
      |density (A t)| ≤ R ∧ ‖DA t‖ ≤ R)
    (t : ℝ) (ht : t ∈ s) (v : Osc n) :
    ContinuousWithinAt (fun r => (linearChange (A r).symm).symm v) s t := by
  apply stronglyContinuous_of_Schwartz _ _ v
  intro f
  exact (adjoint_dilation_of_matrix_path hs A DA hA hR hBound f t ht).continuousWithinAt

/-- The literal finite three-factor adjoint path has a strong derivative on
every initial Hermite column. Its bound uses one untransported number power.
The parameters are the position block and the two shear blocks on the same carrier. -/
theorem adjoint_lift_onCore {s : Set ℝ} (hs : Convex ℝ s)
    (A : ℝ → Change n) (DA K DK M DM : ℝ → PositionMap n)
    (hA : ∀ t ∈ s, HasDerivWithinAt (fun r => (A r).toContinuousLinearMap) (DA t) s t)
    {R : ℝ} (hR : 1 ≤ R)
    (hBound : ∀ t ∈ s, ‖(A t).symm.toContinuousLinearMap‖ ≤ R ∧
      |density (A t)| ≤ R ∧ ‖DA t‖ ≤ R)
    {t : ℝ} (ht : t ∈ s) (hK : HasDerivWithinAt K (DK t) s t)
    (hM : HasDerivWithinAt M (DM t) s t) (hSym : (K t).adjoint = K t)
    {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) :
    ∃ w : Osc n,
      HasDerivWithinAt (fun r =>
        (lift oscillator_nonzero (A r) (K r) (M r)).symm (hermiteLp oscillator_positive p)) w s t ∧
      ‖w‖ ≤ generatorBudget (A t) (K t) (DK t) (DA t) (DM t) *
        ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) p)‖ := by
  let v := hermiteLp oscillator_positive p
  let C := ‖core oscillator_positive U (weight oscillator_positive U (powerWeight 1) p)‖
  let P (r : ℝ) := (quadraticPhase (1 / 2) (K r)).symm
  let Q (r : ℝ) := (linearChange (A r).symm).symm
  let F (r : ℝ) := (upperShear oscillator_nonzero (M r)).symm
  let B := -K t
  let T := (DA t).comp (A t).symm.toContinuousLinearMap
  let f := resetShearSchwartz (1 / 2) B (schwartzRealize oscillator_positive p)
  let dA := linearChange (A t) (lp (dilationGenerator (halfTrace T) T f))
  have hB : B.adjoint = B := by simp only [B, map_neg, hSym]
  have hf : lp f = P t v := resetShearSchwartz_inverse_toLp (1 / 2) (K t) _
  obtain ⟨dK, hDerivK, hKnorm⟩ := adjoint_chirp_onCore hK U p
  have hScale : scale (1 / 2) ^ 2 = 1 / 4 := by
    rw [scale, Real.sq_sqrt (by norm_num)]
    norm_num
  have hKbound : ‖dK‖ ≤ ((2 * (n : ℝ)) * ‖DK t‖) * C := by
    simpa only [hScale, show (8 : ℝ) * (1 / 4) = 2 by norm_num, mul_left_comm, mul_comm, C]
      using hKnorm
  have hdA : HasDerivWithinAt (fun r => Q r (P t v)) dA s t := by
    rw [← hf]
    exact adjoint_dilation_of_matrix_path hs A DA hA hR hBound f t ht
  have hAbound : ‖dA‖ ≤ (|halfTrace T| + 4 * mixedBudget B T) * C := by
    change ‖linearChange (A t) (lp (dilationGenerator (halfTrace T) T f))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact dilationGenerator_chirped_onCore B T hB _ U p
  have hPQ : HasDerivWithinAt (fun r => Q r (P r v)) (dA + Q t dK) s t :=
    moving_unitary_hasDerivWithinAt (H := QG.Approximation.oscillatorSpace n)
      (dilation_stronglyContinuous hs A DA hA hR hBound t ht dK) hDerivK hdA
  have hArg : Q t (P t v) = linearChange (A t) (quadraticPhase (1 / 2) B v) := by
    rw [← hf]
    simp only [Q, linearChange_symm, ContinuousLinearEquiv.symm_symm]
    congr 1
    exact resetShearSchwartz_toLp (1 / 2) B _
  obtain ⟨hMom, hMb⟩ := upper_position_moment_onCore (A t) B hB U p
  rw [← hArg] at hMom hMb
  obtain ⟨dM, hDerivM, hMnorm⟩ :=
    adjoint_upperShear_hasDerivWithinAt hM (Q t (P t v)) oscillator_nonzero hMom
  have hMbound : ‖dM‖ ≤ (‖DM t‖ * fourierBudget (A t) B) * C :=
    hMnorm.trans ((mul_le_mul_of_nonneg_left hMb (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨dM + F t (dA + Q t dK), ?_, ?_⟩
  · have h := moving_unitary_hasDerivWithinAt (H := QG.Approximation.oscillatorSpace n)
      (upper_stronglyContinuous hM (dA + Q t dK)) hPQ hDerivM
    have hs' : HasDerivWithinAt (fun r => F r (Q r (P r v)))
        (dM + F t (dA + Q t dK)) s t := h
    simpa only [lift, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, v, P, Q, F] using hs'
  · refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    calc
      _ ≤ (‖DM t‖ * fourierBudget (A t) B) * C +
          ((|halfTrace T| + 4 * mixedBudget B T) * C + ((2 * (n : ℝ)) * ‖DK t‖) * C) := by
        apply add_le_add hMbound
        apply (norm_add_le _ _).trans
        rw [(Q t).norm_map dK]
        exact add_le_add hAbound hKbound
      _ = _ := by
        change _ = generatorBudget (A t) (K t) (DK t) (DA t) (DM t) * C
        simp only [generatorBudget, B, T]
        ring

end QG.Scalar.Evaporation.TerminalQuadraticProduct
