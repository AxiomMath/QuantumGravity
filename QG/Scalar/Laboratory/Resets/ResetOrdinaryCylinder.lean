import QG.Scalar.Laboratory.Resets.ResetOrdinarySplit
import QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding

/-! The actual white cylinders act by multiplication on an entire ordinary
Schrödinger prefix with its original Fock spectator. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Laboratory

open ScalarModel Boson Oscillator Approximation Recognition Witness

open private whiteSqrt from QG.Scalar.Laboratory.Resets.ResetOrdinaryPlane
open private stdRead characterMomentum characterMomentum_weight
  from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private CylinderTests coordinateTest coordinateTest_ae coordinateTest_char
  coordinateChar_total coordinateTest_pair fockTest from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private coordinateVacuum_spec from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

variable {H K : Hilbert} {n : ℕ} (S : Sectors H) (b : WhiteBasis)
  (F : Split (oscillatorSpace n) K H)
  (hF : ∀ z : PhaseSpace n, F.left.pull
    (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
      unitaryOp (S.displacement (resetPlaneAmplitude b z)))

private theorem resetPlane_character (a : Fin n → ℝ) :
    resetPlaneAmplitude b (WithLp.toLp 2 (0,characterMomentum a)) =ᵐ[volume]
      configuration (Boson.assemble b a) := by
  let t := Real.sqrt 2
  let v := Boson.assemble b a
  have ht : t ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hread : (characterMomentum a).ofLp = (-t) • a := rfl
  change (-(whiteSqrt : ℂ)) • configuration (Boson.assemble b (characterMomentum a).ofLp) +
    (Complex.I * (whiteSqrt : ℂ)) • configuration (Boson.assemble b ((0 : Coord n).ofLp)) =ᵐ[volume] _
  rw [hread, show ((0 : Coord n).ofLp : Fin n → ℝ) = 0 from rfl]
  have h0 : Boson.assemble b (0 : Fin n → ℝ) = 0 := by simp [Boson.assemble]
  have he : Boson.assemble b ((-t) • a) = (-t) • v := by
    unfold v Boson.assemble
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_smul]
    rfl
  rw [h0,he]
  refine (((config_smul (-t) v).const_smul _).add (config_zero.const_smul _)).trans ?_
  have hs : (-(whiteSqrt : ℂ)) * ((-t : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_neg, neg_mul_neg]
    rw [← Complex.ofReal_mul, show whiteSqrt * t = 1 from inv_mul_cancel₀ ht, Complex.ofReal_one]
  rw [smul_smul, hs, one_smul, smul_zero, add_zero]

include hF in
set_option backward.isDefEq.respectTransparency false in
private theorem fieldPrefix_character (a : Fin n → ℝ) (u : (oscillatorSpace n).E) (y : K.E) :
    (S.joint b n).bounded (gaussChar a) (F.pair u y) =
      F.pair (weylCoord 1 0 (characterMomentum a) u) y := by
  let z : PhaseSpace n := WithLp.toLp 2 (0,characterMomentum a)
  rw [S.joint_M, Sectors.M, ← S.displacement_congr (resetPlaneAmplitude_valid b z)
    (config_valid _) (resetPlane_character b a)]
  have h := DFunLike.congr_fun (hF z) (F.pair u y)
  rw [F.first] at h
  exact h.symm

include hF in
set_option backward.isDefEq.respectTransparency false in
private theorem fieldPrefix_gaussianLaw (y : K.E) :
    (S.joint b n).law (F.pair (coordinateVacuum n) y) =
      ENNReal.ofReal (‖y‖ ^ 2) • gaussLaw 0 := by
  let g := coordinateVacuum n
  let := (S.joint b n).finite (F.pair g y)
  let : IsFiniteMeasure (ENNReal.ofReal (‖y‖ ^ 2) • (gaussLaw (0 : Fin n → ℝ))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply gaussDetermines n
  intro a
  rw [← boundedDiag _ (gaussBB a), fieldPrefix_character S b F hF, F.inner,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hc := (coordinateVacuum_spec n).1 (WithLp.toLp 2 (0, characterMomentum a))
  change ⟪g, weylCoord 1 0 (characterMomentum a) g⟫_ℂ = _ at hc
  rw [hc, characterMomentum_weight, gauss_integral, inner_self_eq_norm_sq_to_K]
  simp [Complex.real_smul, mul_comm, neg_div]

include hF in
set_option backward.isDefEq.respectTransparency false in
private theorem fieldPrefix_boundedVacuum (y : K.E) (p : CylinderTests n) :
    (S.joint b n).bounded p.val (F.pair (coordinateVacuum n) y) =
      F.pair (coordinateTest p) y := by
  let A := S.joint b n
  let u := F.pair (coordinateVacuum n) y
  let v := A.bounded p.val u
  let w := F.pair (coordinateTest p) y
  let T := pairWith F y
  have law (f : CylinderTests n) : ⟪u, A.bounded f.val u⟫_ℂ =
      ⟪S.vac, A.bounded f.val S.vac⟫_ℂ * (‖y‖ ^ 2 : ℂ) := by
    rw [boundedDiag _ f.property, boundedDiag _ f.property, fieldPrefix_gaussianLaw S b F hF,
      S.joint_vac, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)]
    simp [Complex.real_smul, mul_comm]
  have h (f : CylinderTests n) : ⟪A.bounded f.val u, v⟫_ℂ =
      ⟪F.pair (coordinateTest f) y, w⟫_ℂ := by
    change ⟪A.bounded f.val u, A.bounded p.val u⟫_ℂ = _
    change ⟪A.bounded f.val u, A.bounded p.val u⟫_ℂ =
      ⟪F.pair (coordinateTest f) y, F.pair (coordinateTest p) y⟫_ℂ
    rw [boundedPair _ f.property p.property, F.inner, coordinateTest_pair S b,
      inner_self_eq_norm_sq_to_K]
    change _ = ⟪A.bounded f.val S.vac, A.bounded p.val S.vac⟫_ℂ * _
    rw [boundedPair _ f.property p.property]
    exact law ⟨star f.val * p.val, bbMul (bbStar f.property) p.property⟩
  have hNorm : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    have hvw : ⟪v, v⟫_ℂ = ⟪w, w⟫_ℂ := h p
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hvw]
  have hChar (a : Fin n → ℝ) :
      ⟪T (coordinateTest ⟨gaussChar a, gaussBB a⟩), v⟫_ℂ =
        ⟪T (coordinateTest ⟨gaussChar a, gaussBB a⟩), w⟫_ℂ := by
    have hi := h ⟨gaussChar a, gaussBB a⟩
    rw [fieldPrefix_character S b F hF, ← coordinateTest_char] at hi
    exact hi
  have hAdj : T.adjoint v = T.adjoint w := by
    apply eqByTotal (coordinateChar_total n)
    intro a
    let q : (oscillatorSpace n).E := coordinateTest ⟨gaussChar a, gaussBB a⟩
    change ⟪q, T.adjoint v⟫_ℂ = ⟪q, T.adjoint w⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    exact hChar a
  have hInner : ⟪w,v⟫_ℂ = ⟪w,w⟫_ℂ := by
    change ⟪T (coordinateTest p),v⟫_ℂ = ⟪T (coordinateTest p),w⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, ContinuousLinearMap.adjoint_inner_right]
  have hz : ‖w-v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hInner, ← norm_sq_eq_re_inner, hNorm]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.mp hz))).symm

include hF in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a finite white polynomial on the whole oscillator
factor, with any original spectator. The coordinates are of variance one
in the ordinary vacuum. -/
theorem resetOrdinary_cylinder {p : (Fin n → ℝ) → ℝ} (hp : Measurable p) (t : ℝ)
    (u : (oscillatorSpace n).E) (y : K.E) :
    S.cylinder b hp t (F.pair u y) =
      F.pair (modulation (fun z => t * p (stdRead n z)) (by fun_prop) u) y := by
  let theta (z : Coord n) := t * p (stdRead n z)
  have htheta : Measurable theta := by dsimp [theta]; fun_prop
  let P : Unitary (oscillatorSpace n) (oscillatorSpace n) := modulation theta htheta
  let A := S.joint b n
  let f : CylinderTests n := ⟨wave t ∘ p, bb_comp (waveBB t) hp⟩
  let T := pairWith F y
  have he : (A.bounded f.val).comp T = T.comp (unitaryOp P) := by
    apply onTotal (coordinateChar_total n)
    intro a
    let g : CylinderTests n := ⟨gaussChar a, gaussBB a⟩
    let k : CylinderTests n := ⟨f.val * g.val, bbMul f.property g.property⟩
    change A.bounded f.val (F.pair (coordinateTest g) y) =
      F.pair (P (coordinateTest g)) y
    rw [← fieldPrefix_boundedVacuum S b F hF y g, boundedMul A f.property g.property,
      fieldPrefix_boundedVacuum S b F hF y k]
    congr 1
    apply Lp.ext
    filter_upwards [modulation_apply theta htheta (coordinateTest g), coordinateTest_ae g,
      coordinateTest_ae k] with x hP hg hk
    change ⇑(coordinateTest k) x = ⇑(modulation theta htheta (coordinateTest g)) x
    rw [hP,hg,hk]
    simp only [theta, f, k, Function.comp_apply, Pi.mul_apply, wave]
    rw [← mul_assoc]
  exact DFunLike.congr_fun he u

end QG.Scalar.Laboratory
