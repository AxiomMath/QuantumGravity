import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinOrthogonality
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The Pauli double cover and the descent of all integer-spin matrices. -/

noncomputable section

open MeasureTheory QG.Canonical.ReserveFibre
open QG.ScalarModel (Space3)
open QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinOrthogonality
open scoped Classical Matrix Topology ComplexConjugate

namespace QG.Scalar.Binding.MovingSpinCover

private def quaternionMatrix (a b c d : ℝ) : SpinMatrix :=
  !![⟨a,b⟩, ⟨c,d⟩; ⟨-c,d⟩, ⟨a,-b⟩]

private theorem spinLeft (g : SU2) : g.val.conjTranspose * g.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp g.property.1

private theorem spinRight (g : SU2) : g.val * g.val.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp g.property.1

private theorem spinForm (g : SU2) :
    g.val = quaternionMatrix (g.val 0 0).re (g.val 0 0).im (g.val 0 1).re (g.val 0 1).im := by
  have hadj : g.val.adjugate = g.val.conjTranspose := by
    have h := Matrix.adjugate_mul g.val
    rw [show g.val.det = 1 from g.property.2, one_smul] at h
    calc
      _ = (g.val.adjugate * g.val) * g.val.conjTranspose := by
        rw [Matrix.mul_assoc, spinRight, Matrix.mul_one]
      _ = _ := by rw [h, Matrix.one_mul]
  have h11 := congrArg (fun A : SpinMatrix => A 0 0) hadj
  have h10 := congrArg (fun A : SpinMatrix => A 0 1) hadj
  rw [Matrix.adjugate_fin_two] at h11 h10
  change g.val 1 1 = conj (g.val 0 0) at h11
  change -(g.val 0 1) = conj (g.val 1 0) at h10
  ext i j
  fin_cases i <;> fin_cases j
  · exact Complex.ext rfl rfl
  · exact Complex.ext rfl rfl
  · apply Complex.ext
    · have h := congrArg Complex.re h10
      simp only [Complex.neg_re, Complex.conj_re] at h
      change (g.val 1 0).re = -(g.val 0 1).re
      linarith
    · have h := congrArg Complex.im h10
      simp only [Complex.neg_im, Complex.conj_im] at h
      change (g.val 1 0).im = (g.val 0 1).im
      linarith
  · exact h11

private def lengthSq (a b c d : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

private theorem det_quaternionMatrix (a b c d : ℝ) :
    (quaternionMatrix a b c d).det = (lengthSq a b c d : ℂ) := by
  apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.det_fin_two, pow_two, Complex.mul_re, Complex.mul_im, lengthSq] <;>
    ring

private theorem spinLength (g : SU2) :
    lengthSq (g.val 0 0).re (g.val 0 0).im (g.val 0 1).re (g.val 0 1).im = 1 := by
  have h := g.property.2
  change g.val.det = 1 at h
  conv_lhs at h => rw [spinForm g]
  rw [det_quaternionMatrix] at h
  exact_mod_cast h

private def quaternionSpin (a b c d : ℝ) (h : lengthSq a b c d = 1) : SU2 := by
  let U := quaternionMatrix a b c d
  refine ⟨U, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change U.conjTranspose * U = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [U, quaternionMatrix, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    all_goals nlinarith [show a^2+b^2+c^2+d^2 = 1 from h]
  · exact (det_quaternionMatrix _ _ _ _).trans (by simp [h])

private def rotationMatrix (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a^2-b^2-c^2+d^2, 2*(a*b+c*d), -2*(a*c-b*d);
     -2*(a*b-c*d), a^2-b^2+c^2-d^2, 2*(a*d+b*c);
     2*(a*c+b*d), 2*(b*c-a*d), a^2+b^2-c^2-d^2]

private theorem rotationMatrix_orthogonal (a b c d : ℝ) :
    (rotationMatrix a b c d).transpose * rotationMatrix a b c d =
      lengthSq a b c d ^ 2 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, lengthSq, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three] <;> ring

private theorem rotationMatrix_det (a b c d : ℝ) :
    (rotationMatrix a b c d).det = lengthSq a b c d ^ 3 := by
  simp [rotationMatrix, lengthSq, Matrix.det_fin_three]
  ring

/-- The proper rotation induced by Pauli conjugation. -/
def spatial (g : SU2) : VacancySO3 := by
  let a := (g.val 0 0).re
  let b := (g.val 0 0).im
  let c := (g.val 0 1).re
  let d := (g.val 0 1).im
  refine ⟨rotationMatrix a b c d, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩⟩
  · rw [rotationMatrix_orthogonal]
    change lengthSq a b c d ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1
    rw [show lengthSq a b c d = 1 from spinLength g, one_pow, one_smul]
  · rw [rotationMatrix_det, show lengthSq a b c d = 1 from spinLength g, one_pow]

private theorem spatial_quaternion (a b c d : ℝ) (h) :
    (spatial (quaternionSpin a b c d h)).val = rotationMatrix a b c d := rfl

private def pauli (v : Fin 3 → ℝ) : SpinMatrix :=
  !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1 : ℂ);
    (v 0 : ℂ) + Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

private theorem pauli_injective : Function.Injective pauli := by
  intro u v h
  have h01 := congrArg (fun A : SpinMatrix => A 0 1) h
  have h00 := congrArg (fun A : SpinMatrix => A 0 0) h
  funext i
  fin_cases i
  · have h := congrArg Complex.re h01
    simpa [pauli, Complex.mul_re] using h
  · have h := congrArg Complex.im h01
    simpa [pauli, Complex.mul_im] using h
  · simpa [pauli] using congrArg Complex.re h00

private theorem pauli_rotationMatrix (a b c d : ℝ) (v : Fin 3 → ℝ) :
    pauli ((rotationMatrix a b c d).mulVec v) =
      quaternionMatrix a b c d * pauli v * (quaternionMatrix a b c d).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli, quaternionMatrix, rotationMatrix, Matrix.mul_apply, Matrix.mulVec,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three, dotProduct, pow_two,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem spatial_pauli (g : SU2) (v : Fin 3 → ℝ) :
    pauli ((spatial g).val.mulVec v) = g.val * pauli v * g.val.conjTranspose := by
  change pauli ((rotationMatrix _ _ _ _).mulVec v) = _
  rw [pauli_rotationMatrix, ← spinForm]

theorem spatial_pauliMomentum (g : SU2) (v : Space3) :
    pauliMomentum (WithLp.toLp 2 ((spatial g).val.mulVec v.ofLp)) =
      g.val * pauliMomentum v * g.val.conjTranspose :=
  spatial_pauli g v.ofLp

/-- The homomorphism defined by conjugation on the Pauli matrices. -/
def cover : SU2 →* VacancySO3 where
  toFun := spatial
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply pauli_injective
    rw [spatial_pauli]
    simp
  map_mul' g h := by
    apply Subtype.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply pauli_injective
    change pauli ((spatial (g * h)).val.mulVec v) =
      pauli (((spatial g).val * (spatial h).val).mulVec v)
    rw [← Matrix.mulVec_mulVec, spatial_pauli, spatial_pauli, spatial_pauli]
    change (g.val * h.val) * pauli v * (g.val * h.val).conjTranspose =
      g.val * (h.val * pauli v * h.val.conjTranspose) * g.val.conjTranspose
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem continuous_cover : Continuous cover := by
  have h (i j : Fin 2) : Continuous (fun g : SU2 => g.val i j) :=
    (continuous_subtype_val : Continuous fun g : SU2 => g.val).matrix_elem i j
  have ha := Complex.continuous_re.comp (h 0 0)
  have hb := Complex.continuous_im.comp (h 0 0)
  have hc := Complex.continuous_re.comp (h 0 1)
  have hd := Complex.continuous_im.comp (h 0 1)
  apply Continuous.subtype_mk
  refine continuous_matrix fun i j => ?_
  change Continuous (fun g : SU2 =>
    rotationMatrix (g.val 0 0).re (g.val 0 0).im (g.val 0 1).re (g.val 0 1).im i j)
  fin_cases i <;> fin_cases j
  · exact (((ha.pow 2).sub (hb.pow 2)).sub (hc.pow 2)).add (hd.pow 2)
  · exact continuous_const.mul ((ha.mul hb).add (hc.mul hd))
  · exact continuous_const.mul ((ha.mul hc).sub (hb.mul hd))
  · exact continuous_const.mul ((ha.mul hb).sub (hc.mul hd))
  · exact (((ha.pow 2).sub (hb.pow 2)).add (hc.pow 2)).sub (hd.pow 2)
  · exact continuous_const.mul ((ha.mul hd).add (hb.mul hc))
  · exact continuous_const.mul ((ha.mul hc).add (hb.mul hd))
  · exact continuous_const.mul ((hb.mul hc).sub (ha.mul hd))
  · exact (((ha.pow 2).add (hb.pow 2)).sub (hc.pow 2)).sub (hd.pow 2)

private theorem halfAngle (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a ^ 2 - b ^ 2 = x ∧ 2 * a * b = y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨x,y⟩ : ℂ) zero_lt_two
  have hx := congrArg Complex.re hz
  have hy := congrArg Complex.im hz
  have hnorm := congrArg Complex.normSq hz
  rw [map_pow] at hnorm
  have hunit : Complex.normSq z = 1 := by
    have hsq : Complex.normSq z ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, ← pow_two, h] using hnorm
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (Complex.normSq_nonneg z)))
  refine ⟨z.re, z.im, ?_, ?_, ?_⟩
  · simpa only [Complex.normSq_apply, ← pow_two] using hunit
  · simpa only [pow_two, Complex.mul_re] using hx
  · simp only [pow_two, Complex.mul_im] at hy
    linarith

private def planeZ (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x, -y, 0; y, x, 0; 0, 0, 1]

private def planeY (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x, 0, y; 0, 1, 0; -y, 0, x]

private theorem lift_planeZ (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ g : SU2, (cover g).val = planeZ x y := by
  obtain ⟨a, b, hab, hx, hy⟩ := halfAngle x y h
  have hn : lengthSq a (-b) 0 0 = 1 := by simpa [lengthSq] using hab
  refine ⟨quaternionSpin a (-b) 0 0 hn, ?_⟩
  change (spatial (quaternionSpin a (-b) 0 0 hn)).val = _
  rw [spatial_quaternion]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeZ, rotationMatrix, hx, ← hy] <;> nlinarith

private theorem lift_planeY (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ g : SU2, (cover g).val = planeY x y := by
  obtain ⟨a, b, hab, hx, hy⟩ := halfAngle x y h
  have hn : lengthSq a 0 (-b) 0 = 1 := by simpa [lengthSq] using hab
  refine ⟨quaternionSpin a 0 (-b) 0 hn, ?_⟩
  change (spatial (quaternionSpin a 0 (-b) 0 hn)).val = _
  rw [spatial_quaternion]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeY, rotationMatrix, hx, ← hy] <;> nlinarith

private theorem spatialGram (R : VacancySO3) : R.val.transpose * R.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.property.1

private def vertical : Fin 3 → ℝ := Pi.single 2 1

private theorem lift_sends_vertical (p : Fin 3 → ℝ)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    ∃ g : SU2, (cover g).val.mulVec vertical = p := by
  let r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hr : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hy : (p 2) ^ 2 + r ^ 2 = 1 := by linarith
  obtain ⟨gy, hgy⟩ := lift_planeY _ _ hy
  by_cases hr0 : r = 0
  · have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0)]
    refine ⟨gy, ?_⟩
    rw [hgy, vertical, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> simp [planeY, hr0, hp0, hp1]
  · have hz : (p 0 / r) ^ 2 + (p 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr, div_self (pow_ne_zero _ hr0)]
    obtain ⟨gz, hgz⟩ := lift_planeZ _ _ hz
    refine ⟨gz * gy, ?_⟩
    rw [map_mul]
    change ((cover gz).val * (cover gy).val).mulVec vertical = p
    rw [hgz, hgy, ← Matrix.mulVec_mulVec, vertical, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;>
      simp [planeZ, planeY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr0]

private theorem lift_fixes_vertical (R : VacancySO3) (hR : R.val.mulVec vertical = vertical) :
    ∃ g : SU2, cover g = R := by
  rw [vertical, Matrix.mulVec_single_one] at hR
  have hc0 : R.val 0 2 = 0 := by simpa using congrFun hR 0
  have hc1 : R.val 1 2 = 0 := by simpa using congrFun hR 1
  have hc2 : R.val 2 2 = 1 := by simpa using congrFun hR 2
  have hr0 : R.val 2 0 = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hc0, hc1, hc2] using
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 0) (spatialGram R)
  have hr1 : R.val 2 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hc0, hc1, hc2] using
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 1) (spatialGram R)
  have hn : R.val 0 0 ^ 2 + R.val 1 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hr0, pow_two] using
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 0) (spatialGram R)
  have hd : R.val 0 0 * R.val 0 1 + R.val 1 0 * R.val 1 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hr0] using
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 1) (spatialGram R)
  have hdet : R.val 0 0 * R.val 1 1 - R.val 1 0 * R.val 0 1 = 1 := by
    have h := R.property.2
    change R.val.det = 1 at h
    have he : R.val.det = R.val 0 0 * R.val 1 1 - R.val 1 0 * R.val 0 1 := by
      simp [Matrix.det_fin_three, hc0, hc1, hc2, hr0, hr1]
      ring
    rwa [he] at h
  have h01 : R.val 0 1 = -R.val 1 0 := by
    linear_combination R.val 0 0 * hd - R.val 1 0 * hdet - R.val 0 1 * hn
  have h11 : R.val 1 1 = R.val 0 0 := by
    linear_combination R.val 0 0 * hdet + R.val 1 0 * hd - R.val 1 1 * hn
  obtain ⟨g, hg⟩ := lift_planeZ _ _ hn
  refine ⟨g, Subtype.ext ?_⟩
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeZ, hc0, hc1, hc2, hr0, hr1, h01, h11]

/-- Every proper three-dimensional rotation has a spin lift. -/
theorem cover_surjective : Function.Surjective cover := by
  intro R
  let p := R.val.mulVec vertical
  have hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    simpa [p, vertical, Matrix.mulVec_single_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, pow_two] using
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 2) (spatialGram R)
  obtain ⟨g, hg⟩ := lift_sends_vertical p hp
  let H := (cover g)⁻¹ * R
  have hH : H.val.mulVec vertical = vertical := by
    change (((cover g)⁻¹).val * R.val).mulVec vertical = vertical
    rw [← Matrix.mulVec_mulVec, show R.val.mulVec vertical = p from rfl, ← hg,
      Matrix.mulVec_mulVec]
    change (((cover g)⁻¹ * cover g).val).mulVec vertical = vertical
    simp
  obtain ⟨h, hh⟩ := lift_fixes_vertical H hH
  refine ⟨g * h, ?_⟩
  simp [hh, H]

private theorem quaternion_one : quaternionMatrix 1 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [quaternionMatrix]

private theorem quaternion_neg_one : quaternionMatrix (-1) 0 0 0 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [quaternionMatrix]

/-- The double-cover kernel consists of the two scalar lifts. -/
theorem cover_eq_one_iff (g : SU2) : cover g = 1 ↔ g.val = 1 ∨ g.val = -1 := by
  let a := (g.val 0 0).re
  let b := (g.val 0 0).im
  let c := (g.val 0 1).re
  let d := (g.val 0 1).im
  have hlen : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := spinLength g
  constructor
  · intro h
    have h00 := congrArg (fun R : VacancySO3 => R.val 0 0) h
    have h11 := congrArg (fun R : VacancySO3 => R.val 1 1) h
    have h22 := congrArg (fun R : VacancySO3 => R.val 2 2) h
    change a^2-b^2-c^2+d^2 = 1 at h00
    change a^2-b^2+c^2-d^2 = 1 at h11
    change a^2+b^2-c^2-d^2 = 1 at h22
    have hb : b = 0 := by
      have hz : b^2 = 0 := by linarith only [hlen, h00, h11, h22]
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz
    have hc : c = 0 := by
      have hz : c^2 = 0 := by linarith only [hlen, h00, h11, h22]
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz
    have hd : d = 0 := by
      have hz : d^2 = 0 := by linarith only [hlen, h00, h11, h22]
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz
    have ha : a ^ 2 = 1 := by simpa [hb, hc, hd] using hlen
    have he : g.val = quaternionMatrix a b c d := spinForm g
    rw [he, hb, hc, hd]
    rcases sq_eq_one_iff.mp ha with ha | ha
    · rw [ha]
      exact Or.inl quaternion_one
    · rw [ha]
      exact Or.inr quaternion_neg_one
  · rintro (h | h)
    · rw [show g = 1 from Subtype.ext h, map_one]
    · apply Subtype.ext
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      apply pauli_injective
      change pauli ((spatial g).val.mulVec v) = pauli ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v)
      rw [spatial_pauli, h]
      simp

theorem same_fibre {g h : SU2} (H : cover g = cover h) : g.val = h.val ∨ g.val = -h.val := by
  have he : cover (h⁻¹ * g) = 1 := by simp [H]
  have hm : h * (h⁻¹ * g) = g := by simp
  have hv : h.val * (h⁻¹ * g).val = g.val := congrArg Subtype.val hm
  rcases (cover_eq_one_iff _).mp he with hr | hr
  · exact Or.inl (by simpa [hr] using hv.symm)
  · exact Or.inr (by simpa [hr] using hv.symm)

open private vacancySO3_univ from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

/-- The Pauli quotient sends Haar probability to the physical frame Haar probability. -/
theorem map_haar : Measure.map cover haar = vacancySO3Haar := by
  let ν := Measure.map cover haar
  have : Measure.IsMulLeftInvariant ν :=
    isMulLeftInvariant_map cover.toMulHom continuous_cover.measurable cover_surjective
  have : IsFiniteMeasure ν := haar.isFiniteMeasure_map cover
  have h := Measure.haarMeasure_unique ν vacancySO3_univ
  have hν : ν Set.univ = 1 := by
    change Measure.map cover haar Set.univ = 1
    rw [Measure.map_apply continuous_cover.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  change ν = ν Set.univ • vacancySO3Haar at h
  simpa only [hν, one_smul] using h

/-- The even spin matrix on the physical Haar frame group. -/
def descended (J : ℕ) (R : VacancySO3) : Matrix (Weight (2 * J)) (Weight (2 * J)) ℂ :=
  action (2 * J) (Classical.choose (cover_surjective R))

@[simp] theorem descended_cover (J : ℕ) (g : SU2) : descended J (cover g) = action (2 * J) g := by
  let h := Classical.choose (cover_surjective (cover g))
  change symmetricPower (2 * J) h.val = symmetricPower (2 * J) g.val
  have hh : cover h = cover g := Classical.choose_spec (cover_surjective (cover g))
  rcases same_fibre hh with he | he
  · rw [he]
  · rw [he, symmetricPower_even_neg]

theorem continuous_descended (J : ℕ) : Continuous (descended J) := by
  let hq := Topology.IsQuotientMap.of_surjective_continuous cover_surjective continuous_cover
  apply hq.continuous_iff.mpr
  have he : descended J ∘ cover = action (2 * J) := funext (descended_cover J)
  rw [he]
  exact (continuous_symmetricPower _).comp continuous_subtype_val

theorem measurable_descended (J : ℕ) : Measurable (descended J) :=
  (continuous_descended J).measurable

theorem descended_mul (J : ℕ) (A B : VacancySO3) :
    descended J (A * B) = descended J A * descended J B := by
  obtain ⟨g, rfl⟩ := cover_surjective A
  obtain ⟨h, rfl⟩ := cover_surjective B
  rw [← map_mul, descended_cover, descended_cover, descended_cover]
  exact symmetricPower_mul _ g.val h.val

theorem descended_one (J : ℕ) : descended J 1 = 1 := by
  rw [← map_one cover, descended_cover]
  exact symmetricPower_one _

/-- Equal-spin orthogonality for the physical frame, with its fixed Haar normalization. -/
theorem haar_frame_equal (J : ℕ) (i j k l : Weight (2 * J)) :
    (∫ R, descended J R i j * star (descended J R k l) ∂vacancySO3Haar) =
      if i = k ∧ j = l then (1 : ℂ) / (2 * J + 1 : ℂ) else 0 := by
  have h : Continuous (fun R => descended J R i j * star (descended J R k l)) :=
    ((continuous_descended J).matrix_elem i j).mul
      (((continuous_descended J).matrix_elem k l).star)
  rw [← map_haar, integral_map_of_stronglyMeasurable continuous_cover.measurable
    h.stronglyMeasurable]
  simpa only [descended_cover] using MovingSpinOrthogonality.haar_equal J i j k l

/-- Distinct integer spins are orthogonal on the physical frame. -/
theorem haar_frame_ne {J K : ℕ} (hJK : J ≠ K) (i j : Weight (2 * J)) (k l : Weight (2 * K)) :
    (∫ R, descended J R i j * star (descended K R k l) ∂vacancySO3Haar) = 0 := by
  have h : Continuous (fun R => descended J R i j * star (descended K R k l)) :=
    ((continuous_descended J).matrix_elem i j).mul
      (((continuous_descended K).matrix_elem k l).star)
  rw [← map_haar, integral_map_of_stronglyMeasurable continuous_cover.measurable
    h.stronglyMeasurable]
  simpa only [descended_cover] using MovingSpinOrthogonality.haar_ne hJK i j k l

/-- The SU(2) element of a physical lift, without choosing an orientation representative. -/
def ofPhysical (R : Rotation) : SU2 :=
  ⟨R.spin, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr R.unitary, R.determinant⟩⟩

/-- The physical momentum action is exactly the Pauli cover of its supplied spin. -/
theorem cover_ofPhysical_mulVec (R : Rotation) (v : Space3) :
    (cover (ofPhysical R)).val.mulVec v.ofLp = (R.momentum v).ofLp := by
  apply pauli_injective
  change pauli ((spatial (ofPhysical R)).val.mulVec v.ofLp) = pauliMomentum (R.momentum v)
  rw [spatial_pauli]
  exact (R.covers v).symm

open private vacancyFrameBasis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

private theorem toMatrix_ofPhysical (R : Rotation) :
    LinearMap.toMatrix vacancyFrameBasis.toBasis vacancyFrameBasis.toBasis
      R.momentum.toLinearEquiv.toLinearMap = (cover (ofPhysical R)).val := by
  ext i j
  have h := congrFun (cover_ofPhysical_mulVec R (vacancyFrameBasis j)) i
  change ((cover (ofPhysical R)).val.mulVec (vacancyFrameBasis j).ofLp) i =
    (R.momentum (vacancyFrameBasis j)) i at h
  have hj : (vacancyFrameBasis j).ofLp = Pi.single j 1 := by
    exact congrArg WithLp.ofLp (EuclideanSpace.basisFun_apply (Fin 3) ℝ j)
  rw [hj, Matrix.mulVec_single_one] at h
  rw [LinearMap.toMatrix_apply]
  exact h.symm

/-- A physically supplied Pauli lift has proper spatial momentum action. -/
def physicalRotation (R : Rotation) : VacancyRotation :=
  ⟨R.momentum, by
    rw [← LinearMap.det_toMatrix vacancyFrameBasis.toBasis, toMatrix_ofPhysical]
    exact (cover (ofPhysical R)).property.2⟩

theorem cover_ofPhysical (R : Rotation) :
    cover (ofPhysical R) = vacancySpatialRotationMatrix (physicalRotation R) := by
  apply Subtype.ext
  rw [← toMatrix_ofPhysical]
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

/-- The descended coefficient agrees pointwise with the frozen coefficient of any physical lift. -/
theorem descended_spinEntry (R : Rotation) (J : ℕ) (i j : Weight (2 * J)) :
    descended J (vacancySpatialRotationMatrix (physicalRotation R)) i j =
      spinEntry R J i.val j.val := by
  rw [← cover_ofPhysical, descended_cover]
  exact action_eq_spinEntry R J i j

end QG.Scalar.Binding.MovingSpinCover
