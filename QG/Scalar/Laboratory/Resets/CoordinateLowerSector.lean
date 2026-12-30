import QG.Scalar.Laboratory.Resets.CubicPhaseCovariance
import QG.Scalar.Laboratory.Resets.CylinderNumberTransport
import QG.Oscillator.Bopp

/-! Bounded coordinate lowering rows at a fixed occupation for use with
the total cylinder characters. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace LineDeriv

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Approximation Recognition Spectral Boson

open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private schwartzLower raise raise_adjoint dir from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private create_letters from QG.Oscillator.Bopp
open private ordinarySpectrum momentumLabel momentumLabel_proj momentumLabel_char
  from QG.Scalar.Laboratory.Resets.CylinderNumberTransport
open private coordinateTest from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private characterMomentum from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {n : ℕ}

private abbrev occupationGrid (n : ℕ) := occupationBasis one_pos (coordinateId n)

private abbrev occupationInd (k : ℕ) : ℝ → ℂ := ind {(k : ℝ)}

private theorem occupationIndBB (k : ℕ) : IsBoundedBorel (occupationInd k) :=
  indBB (measurableSet_singleton _)

private theorem finiteOccupation (k : ℕ) : {m : Occupation n | level m = k}.Finite := by
  have h : {m : Occupation n | ¬ k + 1 ≤ level m}.Finite :=
    eventually_cofinite.mp (level_cofinite.eventually_ge_atTop (k + 1))
  exact h.subset fun m hm => by simp [show level m = k from hm]

private def lowerSector (k : ℕ) (i : Fin n) :
    (oscillatorSpace n).E →L[ℂ] (oscillatorSpace n).E :=
  ∑ m ∈ (finiteOccupation (n := n) k).toFinset,
    (innerSL ℂ (occupationGrid n (m + step i))).smulRight
      ((Real.sqrt (m i + 1 : ℝ) : ℂ) • occupationGrid n m)

private theorem lowerSector_coeff (k : ℕ) (i : Fin n) (m : Occupation n) (v : (oscillatorSpace n).E) :
    ⟪occupationGrid n m, lowerSector k i v⟫_ℂ =
      if level m = k then (Real.sqrt (m i + 1 : ℝ) : ℂ) *
        ⟪occupationGrid n (m + step i), v⟫_ℂ else 0 := by
  simp only [lowerSector, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sum, inner_smul_right]
  by_cases hm : m ∈ (finiteOccupation (n := n) k).toFinset
  · rw [Finset.sum_eq_single_of_mem m hm]
    · have hlevel : level m = k := (finiteOccupation k).mem_toFinset.mp hm
      rw [ite_eq_left hlevel, inner_self_eq_norm_sq_to_K, (occupationGrid n).orthonormal.1 m]
      simp only [RCLike.ofReal_one, one_pow, mul_one]
      exact mul_comm _ _
    · intro j _ h
      simp [(occupationGrid n).orthonormal.2 (Ne.symm h)]
  · rw [Finset.sum_eq_zero]
    · simp [show level m ≠ k from fun h => hm ((finiteOccupation k).mem_toFinset.mpr h)]
    · intro j hj
      have hjm : m ≠ j := fun e => hm (e ▸ hj)
      simp [(occupationGrid n).orthonormal.2 hjm]

private def normalizedLower (i : Fin n) (f : SchwartzMap (Coord n) ℂ) : (oscillatorSpace n).E :=
  (Oscillator.scale 1 : ℂ) • (show (oscillatorSpace n).E from coordL2 (schwartzLower i f))

private theorem scale_mul_raise_realize (i : Fin n) (p : CorePoly n) :
    (Oscillator.scale 1 : ℂ) • raise i (schwartzRealize one_pos p) =
      schwartzRealize one_pos (create 1 i p) := by
  have hD (f : SchwartzMap (Coord n) ℂ) :
      (∂_{dir i} f) = Complex.I • schwartzCanonical 1 (.inr i) f := by
    simp [schwartzCanonical, smul_smul, Complex.I_mul_I]
  have ht (v : Variable n) :
      schwartzCanonical 1 v (schwartzRealize one_pos p) =
        schwartzRealize one_pos (polyOp 1 v p) := by
    ext x
    rw [schwartzCanonical_apply]
    exact congrFun (canonical_realize one_pos v p) x
  have hs : (Oscillator.scale 1 : ℂ) = (2 * (Oscillator.scale 1 : ℂ))⁻¹ := by
    field_simp [(scale_ne one_pos)]
    have hs2 := scale_sq one_pos
    norm_num at hs2
    linear_combination 2 * hs2
  change (Oscillator.scale 1 : ℂ) •
    (schwartzCanonical 1 (.inl i) (schwartzRealize one_pos p) -
      ∂_{dir i} (schwartzRealize one_pos p)) = _
  rw [hD, ht, ht, hs]
  change ((2 * (Oscillator.scale 1 : ℂ))⁻¹) •
      ((schwartzEmbedding one_pos) (polyOp 1 (.inl i) p) -
        Complex.I • (schwartzEmbedding one_pos) (polyOp 1 (.inr i) p)) = _
  rw [← map_smul, ← map_sub, ← map_smul]
  exact congrArg (schwartzEmbedding one_pos) (DFunLike.congr_fun (create_letters one_pos i) p)

private theorem normalizedLower_coeff (i : Fin n) (m : Occupation n)
    (f : SchwartzMap (Coord n) ℂ) :
    ⟪occupationGrid n m, normalizedLower i f⟫_ℂ =
      (Real.sqrt (m i + 1 : ℝ) : ℂ) *
        ⟪occupationGrid n (m + step i), (show (oscillatorSpace n).E from coordL2 f)⟫_ℂ := by
  let p := unitPoly one_pos (coordinateId n) m
  let g := schwartzRealize one_pos p
  have hg : (show (oscillatorSpace n).E from coordL2 g) = occupationGrid n m := by
    rw [occupationBasis_apply]
    rfl
  have hraise : (Oscillator.scale 1 : ℂ) • coordL2 (raise i g) =
      (Real.sqrt (m i + 1 : ℝ) : ℂ) • (show Osc n from occupationGrid n (m + step i)) := by
    let T := SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume
    change (Oscillator.scale 1 : ℂ) • T (raise i g) = _
    rw [← T.map_smul, scale_mul_raise_realize, unitPoly_create]
    rw [occupationBasis_apply]
    exact (hermiteLp one_pos).map_smul _ _
  have h := congrArg conj (raise_adjoint i f g)
  simp only [inner_conj_symm] at h
  have hr := congrArg
    (fun u : Osc n => ⟪u, coordL2 f⟫_ℂ) hraise
  simp only [inner_smul_left, Complex.conj_ofReal] at hr
  have hresult := hr
  rw [h] at hresult
  change (Oscillator.scale 1 : ℂ) * ⟪(show (oscillatorSpace n).E from coordL2 g),
    (show (oscillatorSpace n).E from coordL2 (schwartzLower i f))⟫_ℂ = _ at hresult
  rw [hg] at hresult
  change _ = ⟪(Real.sqrt (m i + 1 : ℝ) : ℂ) • occupationGrid n (m + step i),
    (show (oscillatorSpace n).E from coordL2 f)⟫_ℂ at hresult
  rw [inner_smul_left, Complex.conj_ofReal] at hresult
  exact (inner_smul_right _ _ _).trans hresult

/-- On Schwartz vectors the bounded row agrees with the occupation
projection of the ordinary normalized annihilation operator. -/
theorem lowerSector_schwartz (k : ℕ) (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    lowerSector k i (coordL2 f) =
      (ordinarySpectrum n).bounded (occupationInd k) (normalizedLower i f) := by
  apply (occupationGrid n).repr.injective
  apply Subtype.ext
  funext m
  let v : (oscillatorSpace n).E := coordL2 f
  change (occupationGrid n).repr (lowerSector k i v) m =
    (occupationGrid n).repr ((ordinarySpectrum n).bounded (occupationInd k) (normalizedLower i f)) m
  simp only [(occupationGrid n).repr_apply_apply]
  rw [lowerSector_coeff k i m v]
  have h := (basisDiagonal (occupationGrid n) (fun j => (level j : ℝ))).boundedCoeff
    (occupationIndBB k) (normalizedLower i f) m
  change ⟪occupationGrid n m, (ordinarySpectrum n).bounded (occupationInd k) (normalizedLower i f)⟫_ℂ =
    occupationInd k (level m : ℝ) * ⟪occupationGrid n m, normalizedLower i f⟫_ℂ at h
  rw [h, normalizedLower_coeff]
  by_cases hm : level m = k
  · simp [occupationInd, ind, hm]
    exact Or.inl rfl
  · simp [occupationInd, ind, hm]

private theorem lowerSector_char (k : ℕ) (i : Fin n) (a : Fin n → ℝ) :
    lowerSector k i (coordinateTest ⟨gaussChar a, gaussBB a⟩) =
      (-Complex.I * (a i : ℂ)) •
        (ordinarySpectrum n).bounded (occupationInd k) (coordinateTest ⟨gaussChar a, gaussBB a⟩) := by
  obtain ⟨m, hm⟩ := dense_axes
  let F := splitResolution m hm n 0
  let z := momentumLabel F (characterMomentum a)
  let v := ket one_pos F (coordinateId n) z
  have hv : (show Osc n from v) = coordinateTest ⟨gaussChar a, gaussBB a⟩ :=
    momentumLabel_char F a
  rw [← hv]
  apply (occupationGrid n).repr.injective
  apply Subtype.ext
  funext j
  change (occupationGrid n).repr (lowerSector k i v) j =
    (occupationGrid n).repr ((-Complex.I * (a i : ℂ)) •
      (ordinarySpectrum n).bounded (occupationInd k) v) j
  simp only [(occupationGrid n).repr_apply_apply, inner_smul_right]
  have hd := (basisDiagonal (occupationGrid n) (fun j => (level j : ℝ))).boundedCoeff
    (occupationIndBB k) v j
  change ⟪occupationGrid n j, (ordinarySpectrum n).bounded (occupationInd k) v⟫_ℂ =
    occupationInd k (level j : ℝ) * ⟪occupationGrid n j, v⟫_ℂ at hd
  rw [lowerSector_coeff, hd]
  by_cases hj : level j = k
  · simp only [hj, ite_true, occupationInd, ind, Set.mem_singleton_iff, Set.indicator_of_mem,
      Pi.one_apply, one_mul]
    have h := projection_step one_pos F (coordinateId n) z j i
    simp only [projectionCoeff, HilbertBasis.repr_apply_apply, normalization] at h
    have hslot : waveSlot F z i = (2 * (Oscillator.scale 1 : ℂ)) * (-Complex.I * (a i : ℂ)) := by
      have hs : (Real.sqrt 2 : ℂ) = 2 * (Oscillator.scale 1 : ℂ) := by
        rw [Oscillator.scale, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
          ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by positivity)]
        norm_num
      rw [waveSlot, (momentumLabel_proj F _).1, (momentumLabel_proj F _).2]
      simp only [characterMomentum, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, hs]
      change (0 : ℂ) + _ = _
      ring
    rw [hslot] at h
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (scale_ne one_pos))
    simpa only [mul_assoc] using h
  · have hj' : (level j : ℝ) ≠ (k : ℝ) := by exact_mod_cast hj
    simp [hj, occupationInd, ind, hj']

end QG.Scalar.Laboratory
