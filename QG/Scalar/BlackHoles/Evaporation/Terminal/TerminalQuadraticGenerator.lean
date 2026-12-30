import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOscillatorLift
import QG.Boson.Cylinder
import QG.Oscillator.Comparison
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Strong derivatives of the quadratic multipliers in the terminal oscillator lift. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Evaporation.TerminalQuadraticGenerator

open ScalarModel Oscillator Recognition QG.Scalar.Geometry.PriorGaussian

variable {n : ℕ}

private abbrev PositionMap (n : ℕ) := Coord n →L[ℝ] Coord n

private def symbol (K : PositionMap n) (q : Coord n) : ℝ := ⟪K q, q⟫_ℝ

private theorem symbol_bound (K : PositionMap n) (q : Coord n) :
    |symbol K q| ≤ ‖K‖ * ‖q‖ ^ 2 := by
  calc
    |symbol K q| ≤ ‖K q‖ * ‖q‖ := by
      simpa only [symbol, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (K q) q)
    _ ≤ (‖K‖ * ‖q‖) * ‖q‖ := mul_le_mul_of_nonneg_right (K.le_opNorm q) (norm_nonneg _)
    _ = ‖K‖ * ‖q‖ ^ 2 := by ring

private theorem symbol_sub (A B : PositionMap n) (q : Coord n) :
    symbol A q - symbol B q = symbol (A - B) q := by
  simp [symbol, inner_sub_left]

private theorem symbol_hasDerivWithinAt {K : ℝ → PositionMap n} {K' : PositionMap n}
    {s : Set ℝ} {t : ℝ} (hK : HasDerivWithinAt K K' s t) (q : Coord n) :
    HasDerivWithinAt (fun r => symbol (K r) q) (symbol K' q) s t := by
  simpa only [symbol, inner_zero_right, map_zero, zero_add, add_zero] using
    (hK.clm_apply (hasDerivWithinAt_const t s q)).inner ℝ (hasDerivWithinAt_const t s q)

private def positionWeight (v : Osc n) (q : Coord n) : ℂ := (‖q‖ ^ 2 : ℝ) * v q

private def waveColumn (K : PositionMap n) (v : Osc n) (q : Coord n) : ℂ :=
  Complex.exp (Complex.I * (symbol K q : ℂ)) * v q

private theorem wave_memLp (K : PositionMap n) (v : Osc n) : MemLp (waveColumn K v) 2 volume := by
  apply (Lp.memLp v).mono
  · exact (show Continuous (fun q => Complex.exp (Complex.I * (symbol K q : ℂ))) by
      unfold symbol
      fun_prop).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  · exact ae_of_all _ fun q => by simp [waveColumn, Complex.norm_exp_I_mul_ofReal]

private theorem wave_eq (K : PositionMap n) (v : Osc n) :
    sqRep volume (waveColumn K v) = quadraticPhase (1 / 2) K v := by
  apply Lp.ext
  filter_upwards [sqCoe (wave_memLp K v), modulation_apply
    (fun q => ⟪K q, q⟫_ℝ / (2 * (1 / 2 : ℝ))) (by fun_prop) v] with q h₁ h₂
  rw [h₁]
  change waveColumn K v q = modulation _ _ v q
  rw [h₂]
  norm_num [waveColumn, symbol]

private def generator (K D : PositionMap n) (v : Osc n) (q : Coord n) : ℂ :=
  (Complex.I * (symbol D q : ℂ)) * waveColumn K v q

private theorem generator_bound (K D : PositionMap n) (v : Osc n) (q : Coord n) :
    ‖generator K D v q‖ ≤ ‖D‖ * ‖positionWeight v q‖ := by
  simpa [generator, positionWeight, waveColumn, norm_mul, Complex.norm_exp_I_mul_ofReal,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖q‖), mul_assoc] using
    mul_le_mul_of_nonneg_right (symbol_bound D q) (norm_nonneg (v q))

private theorem generator_memLp (K D : PositionMap n) (v : Osc n)
    (hv : MemLp (positionWeight v) 2 volume) : MemLp (generator K D v) 2 volume := by
  apply hv.of_le_mul (c := ‖D‖)
  · exact (show Continuous (fun q => Complex.I * (symbol D q : ℂ)) by
      unfold symbol
      fun_prop).aestronglyMeasurable.mul (wave_memLp K v).aestronglyMeasurable
  · exact ae_of_all _ (generator_bound K D v)

private theorem waveColumn_sub_bound (A B : PositionMap n) (v : Osc n) (q : Coord n) :
    ‖waveColumn A v q - waveColumn B v q‖ ≤ ‖A - B‖ * ‖positionWeight v q‖ := by
  have h := QG.Boson.wave_sub_bound 1 (symbol A q) (symbol B q)
  have h' : ‖Complex.exp (Complex.I * (symbol A q : ℂ)) -
      Complex.exp (Complex.I * (symbol B q : ℂ))‖ ≤ |symbol A q - symbol B q| := by
    simpa [Recognition.wave] using h
  rw [symbol_sub] at h'
  simpa [waveColumn, positionWeight, ← sub_mul, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖q‖), mul_assoc] using
    mul_le_mul_of_nonneg_right (h'.trans (symbol_bound (A - B) q)) (norm_nonneg (v q))

/-- The literal quadratic chirp at the oscillator normalization of the
terminal lift is strongly differentiable on its quadratic position domain.
The derivative costs the matrix operator norm times the position moment. -/
theorem chirp_hasDerivWithinAt {K : ℝ → PositionMap n} {D : PositionMap n}
    {s : Set ℝ} {t : ℝ} (hK : HasDerivWithinAt K D s t) (v : Osc n)
    (hv : MemLp (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * v q) 2 volume) :
    ∃ w : Osc n,
      HasDerivWithinAt (fun r => quadraticPhase (1 / 2) (K r) v) w s t ∧
      ‖w‖ ≤ ‖D‖ * ‖sqRep volume (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * v q)‖ := by
  let G := generator (K t) D v
  have hG : MemLp G 2 volume := generator_memLp _ _ v hv
  refine ⟨sqRep volume G, ?_, sqBound hG hv le_rfl (norm_nonneg _) (generator_bound _ _ _)⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let F (r : ℝ) := (r - t)⁻¹ • (waveColumn (K r) v - waveColumn (K t) v)
  have hF (r : ℝ) : MemLp (F r) 2 volume :=
    ((wave_memLp (K r) v).sub (wave_memLp (K t) v)).const_smul (r - t)⁻¹
  have hRep (r : ℝ) : sqRep volume (F r) = slope (fun a => quadraticPhase (1 / 2) (K a) v) t r := by
    rw [slope_def_module]
    change sqRep volume (((r - t)⁻¹ : ℝ) • (waveColumn (K r) v - waveColumn (K t) v)) = _
    rw [← Complex.coe_smul, sqSmul _ ((wave_memLp (K r) v).sub (wave_memLp (K t) v)),
      sqSub (wave_memLp (K r) v) (wave_memLp (K t) v), wave_eq, wave_eq, Complex.coe_smul]
    rfl
  let l := 𝓝[s \ {t}] t
  change Tendsto (fun r => slope (fun a => quadraticPhase (1 / 2) (K a) v) t r) l _
  simp_rw [← hRep]
  have hSlope : Tendsto (slope K t) l (𝓝 D) := hasDerivWithinAt_iff_tendsto_slope.mp hK
  have hNear : ∀ᶠ r in l, ‖slope K t r‖ < ‖D‖ + 1 :=
    hSlope.norm.eventually_lt_const (lt_add_one ‖D‖)
  let C := ‖D‖ + 1 + ‖D‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply sqDominated hF hG (b := fun q => C ^ 2 * ‖positionWeight v q‖ ^ 2) ((sqInt hv).const_mul _)
  · filter_upwards [hNear] with r hr
    apply ae_of_all
    intro q
    have hFq : ‖F r q‖ ≤ (‖D‖ + 1) * ‖positionWeight v q‖ := by
      rw [slope_def_module, norm_smul] at hr
      change ‖(r - t)⁻¹ • (waveColumn (K r) v q - waveColumn (K t) v q)‖ ≤ _
      rw [norm_smul]
      exact ((mul_le_mul_of_nonneg_left (waveColumn_sub_bound _ _ _ _) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _))
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans ((add_le_add hFq (generator_bound _ _ _ _)).trans_eq
      (add_mul _ _ _).symm)
  · apply ae_of_all
    intro q
    have hPoint : HasDerivWithinAt (fun r => waveColumn (K r) v q) (G q) s t := by
      simpa only [G, generator, waveColumn, mul_assoc, mul_left_comm, mul_comm] using
        (((symbol_hasDerivWithinAt hK q).ofReal_comp.const_mul Complex.I).cexp.mul_const (v q))
    exact (hasDerivWithinAt_iff_tendsto_slope.mp hPoint).congr fun r => by
      rw [slope_def_module]
      rfl

private theorem chirp_symm (K : PositionMap n) :
    (quadraticPhase (1 / 2) K).symm = quadraticPhase (1 / 2) (-K) := by
  ext v : 1
  apply (quadraticPhase (1 / 2) K).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  rw [← wave_eq, ← wave_eq]
  filter_upwards [sqCoe (wave_memLp K (sqRep volume (waveColumn (-K) v))),
    sqCoe (wave_memLp (-K) v)] with q hK hNeg
  rw [hK, waveColumn, hNeg, waveColumn, ← mul_assoc, ← Complex.exp_add]
  simp [symbol, mul_neg]

/-- The adjoint derivative has the same bound, on the original input's
quadratic position moment. -/
theorem adjoint_chirp_hasDerivWithinAt {K : ℝ → PositionMap n} {D : PositionMap n}
    {s : Set ℝ} {t : ℝ} (hK : HasDerivWithinAt K D s t) (v : Osc n)
    (hv : MemLp (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * v q) 2 volume) :
    ∃ w : Osc n,
      HasDerivWithinAt (fun r => (quadraticPhase (1 / 2) (K r)).symm v) w s t ∧
      ‖w‖ ≤ ‖D‖ * ‖sqRep volume (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * v q)‖ := by
  have hNeg : HasDerivWithinAt (fun r => -K r) (-D) s t := hK.neg
  simpa only [chirp_symm, norm_neg] using chirp_hasDerivWithinAt hNeg v hv

open QG.Scalar.Laboratory QG.Scalar.Evaporation.TerminalOscillatorLift

/-- The prescribed Fourier-conjugate adjoint chirp uses the quadratic
position moment of the Fourier-transformed input. -/
theorem adjoint_upperShear_hasDerivWithinAt {M : ℝ → PositionMap n} {D : PositionMap n}
    {s : Set ℝ} {t : ℝ} (hM : HasDerivWithinAt M D s t) (v : Osc n)
    (hh : (1 / 2 : ℝ) ≠ 0)
    (hv : MemLp (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * resetCoordinateExchange n hh v q) 2 volume) :
    ∃ w : Osc n,
      HasDerivWithinAt (fun r => (upperShear hh (M r)).symm v) w s t ∧
      ‖w‖ ≤ ‖D‖ * ‖sqRep volume
        (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * resetCoordinateExchange n hh v q)‖ := by
  let F := resetCoordinateExchange n hh
  obtain ⟨w, hw, hNorm⟩ := chirp_hasDerivWithinAt hM (F v) hv
  refine ⟨F.symm w, ?_, by simpa only [LinearIsometryEquiv.norm_map] using hNorm⟩
  let T := F.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have h := T.hasFDerivAt.comp_hasDerivWithinAt t hw
  change HasDerivWithinAt (fun r => F.symm (quadraticPhase (1 / 2) (M r) (F v))) (F.symm w) s t at h
  simpa only [F, upperShear, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, chirp_symm, neg_neg] using h

/-- Two ordered canonical letters spend one number power on the finite
Hermite core, including both mixed position-momentum orders. -/
theorem two_letter_core_bound {hbar : ℝ} (hh : 0 < hbar) {H : Hilbert}
    (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) (a b : Variable n) :
    ‖core hh U (polyOp hbar a (polyOp hbar b p))‖ ≤
      (8 * scale hbar ^ 2) * ‖core hh U (weight hh U (powerWeight 1) p)‖ := by
  have h0 : halfWeight (n := n) 0 = fun _ => 1 := by
    funext m
    simp [halfWeight]
  have h2 : halfWeight (n := n) 2 = powerWeight 1 := halfWeight_even 1
  have hFirst := polyOp_bound hh U 0 a (polyOp hbar b p)
  rw [h0, weight_one, Module.End.one_apply, pow_zero, mul_one] at hFirst
  have hSecond := polyOp_bound hh U 1 b p
  rw [show 1 + 1 = 2 by decide, h2, pow_one] at hSecond
  have hscale : 0 ≤ 2 * scale hbar := mul_nonneg (by norm_num) (scale_pos hh).le
  refine hFirst.trans ((mul_le_mul_of_nonneg_left hSecond hscale).trans_eq ?_)
  ring

/-- The quadratic position moment spends one number power on the finite
Hermite core. The constant is linear in the number of active modes. -/
theorem position_moment_onCore {hbar : ℝ} (hh : 0 < hbar) {H : Hilbert}
    (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) :
    MemLp (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * hermiteLp hh p q) 2 volume ∧
    ‖sqRep volume (fun q : Coord n => (‖q‖ ^ 2 : ℝ) * hermiteLp hh p q)‖ ≤
      ((n : ℝ) * (8 * scale hbar ^ 2)) * ‖core hh U (weight hh U (powerWeight 1) p)‖ := by
  let Q (i : Fin n) := polyOp hbar (.inl i)
  let r := ∑ i, Q i (Q i p)
  have hRep : ⇑(hermiteLp hh r) =ᵐ[volume] positionWeight (hermiteLp hh p) := by
    filter_upwards [hermiteLp_ae hh r, hermiteLp_ae hh p] with q hr hp
    rw [hr, positionWeight, hp, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, Finset.sum_mul]
    simp only [r, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have h (u : CorePoly n) : realize hbar (Q i u) q = (q i : ℂ) * realize hbar u q := by
      exact congrFun (canonical_realize hh (.inl i) u).symm q
    rw [h, h, Complex.ofReal_pow, pow_two, mul_assoc]
  have hv : MemLp (positionWeight (hermiteLp hh p)) 2 volume := (Lp.memLp _).ae_eq hRep
  have he : sqRep volume (positionWeight (hermiteLp hh p)) = hermiteLp hh r :=
    Lp.ext ((sqCoe hv).trans hRep.symm)
  refine ⟨hv, ?_⟩
  change ‖sqRep volume (positionWeight (hermiteLp hh p))‖ ≤ _
  rw [he, ← core_coord hh U, U.norm_map, show r = ∑ i, Q i (Q i p) from rfl, map_sum]
  exact (norm_sum_le_of_le _ fun i _ => two_letter_core_bound hh U p (.inl i) (.inl i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- A single adjoint chirp has the required strong derivative on each core
column, with an explicit bound from the untransported number weight. -/
theorem adjoint_chirp_onCore {K : ℝ → PositionMap n} {D : PositionMap n}
    {s : Set ℝ} {t : ℝ} (hK : HasDerivWithinAt K D s t) {H : Hilbert}
    (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) :
    let hh : 0 < (1 / 2 : ℝ) := by norm_num
    ∃ w : Osc n,
      HasDerivWithinAt (fun r => (quadraticPhase (1 / 2) (K r)).symm (hermiteLp hh p)) w s t ∧
      ‖w‖ ≤ (‖D‖ * ((n : ℝ) * (8 * scale (1 / 2) ^ 2))) *
        ‖core hh U (weight hh U (powerWeight 1) p)‖ := by
  let hh : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨hp, hpos⟩ := position_moment_onCore hh U p
  obtain ⟨w, hw, hb⟩ := adjoint_chirp_hasDerivWithinAt hK (hermiteLp hh p) hp
  refine ⟨w, hw, hb.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpos (norm_nonneg _)

/-- The strong product rule needs continuity of the outer orbit on the
single derivative vector. It also holds at the endpoints of a path. -/
theorem moving_unitary_hasDerivWithinAt {H : Hilbert} {V : ℝ → Unitary H H}
    {f : ℝ → H.E} {s : Set ℝ} {t : ℝ} {d e : H.E}
    (hV : ContinuousWithinAt (fun r => V r e) s t)
    (hf : HasDerivWithinAt f e s t)
    (hd : HasDerivWithinAt (fun r => V r (f t)) d s t) :
    HasDerivWithinAt (fun r => V r (f r)) (d + V t e) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf hd ⊢
  let l := 𝓝[s \ {t}] t
  have hv : Tendsto (fun r => V r e) l (𝓝 (V t e)) :=
    hV.tendsto.mono_left (nhdsWithin_mono _ Set.sdiff_subset)
  have hMove : Tendsto (fun r => V r (slope f t r)) l (𝓝 (V t e)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun r => dist (slope f t r) e + dist (V r e) (V t e))
      (fun _ => dist_nonneg) (fun r => ?_) ?_
    · simpa only [(V r).isometry.dist_eq] using dist_triangle (V r (slope f t r)) (V r e) (V t e)
    · simpa only [dist_self, zero_add] using
        (hf.dist (tendsto_const_nhds (x := e))).add
          (hv.dist (tendsto_const_nhds (x := V t e)))
  refine (hd.add hMove).congr fun r => ?_
  simp only [slope_def_module]
  rw [map_real_smul (V r) (V r).continuous, map_sub, ← smul_add]
  abel_nf

end QG.Scalar.Evaporation.TerminalQuadraticGenerator
