import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedSites
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact orthonormality of the literal Fourier sites on the tagged Cartesian cubes. -/

noncomputable section

open Filter MeasureTheory Set WithLp
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Interval

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

def oneDateCoordinateBox (a : Fin 3 → ℝ) (l : ℝ) : Set (Fin 3 → ℝ) :=
  univ.pi fun i => Ioc (a i) (a i + l)

private theorem measurable_oneDateCoordinateBox (a : Fin 3 → ℝ) (l : ℝ) :
    MeasurableSet (oneDateCoordinateBox a l) :=
  (measurableSet_pi (countable_univ : (univ : Set (Fin 3)).Countable)).mpr
    (Or.inl fun _ _ => measurableSet_Ioc)

/-- The enlarged cube is a Cartesian box up to a volume-null boundary.
Its lower corner may vary independently with the cube tag. -/
structure OneDateCubeGeometry {ι : Type} (C : TaggedCubes ι) (side : ι → ℝ) where
  lower : ι → Fin 3 → ℝ
  positive : ∀ Q, 0 < side Q
  box : ∀ Q, C.cube Q =ᵐ[volume] ofLp ⁻¹' oneDateCoordinateBox (lower Q) (side Q)

namespace OneDateCubeGeometry

variable {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}

/-- An open enlarged cube gives the same restricted volume as the
half-open coordinate box used in the product calculation. -/
def of_open (a : ι → Fin 3 → ℝ) (hside : ∀ Q, 0 < side Q)
    (hcube : ∀ Q, C.cube Q = ofLp ⁻¹' (univ.pi fun i => Ioo (a Q i) (a Q i + side Q))) :
    OneDateCubeGeometry C side := by
  refine ⟨a, hside, fun Q => ?_⟩
  rw [hcube Q]
  have h : (univ.pi fun i => Ioo (a Q i) (a Q i + side Q)) =ᵐ[(volume : Measure (Fin 3 → ℝ))]
      oneDateCoordinateBox (a Q) (side Q) :=
    Measure.ae_eq_set_pi fun _ _ => Ioo_ae_eq_Ioc
  exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae h

variable (B : OneDateCubeGeometry C side)

theorem coordinates_preserving (Q : ι) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      ((volume : Measure Space3).restrict (C.cube Q))
      ((volume : Measure (Fin 3 → ℝ)).restrict (oneDateCoordinateBox (B.lower Q) (side Q))) := by
  rw [Measure.restrict_congr_set (B.box Q)]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).restrict_preimage
    (measurable_oneDateCoordinateBox _ _)

include B in
theorem volume_cube (Q : ι) : volume (C.cube Q) = ENNReal.ofReal (side Q) ^ 3 := by
  have h := (B.coordinates_preserving Q).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  simp only [preimage_univ, Measure.restrict_apply_univ] at h
  rw [h, volume_pi, oneDateCoordinateBox, Measure.pi_pi]
  simp [Real.volume_Ioc, Finset.prod_const]

include B in
theorem finite_cube (Q : ι) : volume (C.cube Q) < ∞ := by
  rw [B.volume_cube Q]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

end OneDateCubeGeometry

/-- The integer lattice position in the original Euclidean momentum coordinates. -/
def oneDateLatticeSite {ι : Type} (side : ι → ℝ) (p : ι × Fin 3) (n : Fin 3 → ℤ) :
    OneDateFourierSite ι :=
  ⟨p, toLp 2 (fun i => (2 * Real.pi / side p.1) * (n i : ℝ))⟩

private def latticeCharacter (l : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((Complex.I * (n : ℂ) * (2 * Real.pi / l : ℝ)) * (x : ℂ))

private theorem latticeCharacter_integral (a : ℝ) {l : ℝ} (hl : 0 < l) (n : ℤ) :
    (∫ x in Ioc a (a + l), latticeCharacter l n x) = if n = 0 then (l : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + l)]
  by_cases hn : n = 0
  · subst n
    simp [latticeCharacter, Complex.real_smul]
  · let c : ℂ := Complex.I * (n : ℂ) * (2 * Real.pi / l : ℝ)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn))
      (Complex.ofReal_ne_zero.mpr (div_ne_zero (by positivity) hl.ne'))
    have hperiod : Complex.exp (c * (l : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I n using 2
      unfold c
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hl.ne']
    have he : Complex.exp (c * ((a + l : ℝ) : ℂ)) = Complex.exp (c * (a : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, hperiod, mul_one]
    change (∫ x in a..a + l, Complex.exp (c * x)) = _
    rw [integral_exp_mul_complex hc, he]
    simp [hn]

private theorem product_latticeCharacter_integral (a : Fin 3 → ℝ) {l : ℝ}
    (hl : 0 < l) (n m : Fin 3 → ℤ) :
    (∫ k in oneDateCoordinateBox a l, ∏ i, latticeCharacter l (n i - m i) (k i)) =
      if n = m then (l : ℂ) ^ 3 else 0 := by
  rw [oneDateCoordinateBox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp_rw [latticeCharacter_integral _ hl]
  by_cases h : n = m
  · subst m
    simp [Finset.prod_const]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ m i := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (sub_ne_zero.mpr hi))

private theorem wave_pair_coordinates {ι : Type} (side : ι → ℝ) (p : ι × Fin 3)
    (n m : Fin 3 → ℤ) (k : Fin 3 → ℝ) :
    conj (oneDateFourierWave side (oneDateLatticeSite side p n) (toLp 2 k)) *
        oneDateFourierWave side (oneDateLatticeSite side p m) (toLp 2 k) =
      ((side p.1 ^ (-3/2 : ℝ) : ℝ) : ℂ) ^ 2 *
        ∏ i, latticeCharacter (side p.1) (n i - m i) (k i) := by
  have harg (r : Fin 3 → ℤ) :
      Complex.I * (⟪toLp 2 k, (oneDateLatticeSite side p r).position⟫_ℝ : ℝ) =
        ∑ i, (Complex.I * (r i : ℂ) * (2 * Real.pi / side p.1 : ℝ)) * (k i : ℂ) := by
    rw [PiLp.inner_apply]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Complex.I * ((⟪k i, (2 * Real.pi / side p.1) * (r i : ℝ)⟫_ℝ : ℝ) : ℂ) = _
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_intCast]
    push_cast
    ring
  unfold oneDateFourierWave
  simp only [oneDateLatticeSite, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    Complex.conj_I, neg_neg]
  simp only [show ∀ x : ℂ, -Complex.I * x = -(Complex.I * x) from fun x => neg_mul _ _]
  change _ * Complex.exp (Complex.I * (⟪toLp 2 k, (oneDateLatticeSite side p n).position⟫_ℝ : ℝ)) *
    (_ * Complex.exp (-(Complex.I * (⟪toLp 2 k, (oneDateLatticeSite side p m).position⟫_ℝ : ℝ)))) = _
  rw [mul_mul_mul_comm, ← pow_two, ← Complex.exp_add, harg n, harg m]
  congr 1
  simp only [latticeCharacter, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- Exact same-tag pairing in the original restricted cube, including the
normalization at the zero difference. -/
theorem oneDateLatticeSite_cube_pair {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
    (B : OneDateCubeGeometry C side) (p : ι × Fin 3) (n m : Fin 3 → ℤ) :
    (∫ k in C.cube p.1,
        conj (oneDateFourierWave side (oneDateLatticeSite side p n) k) *
          oneDateFourierWave side (oneDateLatticeSite side p m) k) =
      if n = m then 1 else 0 := by
  have h := (B.coordinates_preserving p.1).integral_comp'
    (fun k => conj (oneDateFourierWave side (oneDateLatticeSite side p n) (toLp 2 k)) *
      oneDateFourierWave side (oneDateLatticeSite side p m) (toLp 2 k))
  change (∫ k in C.cube p.1,
    conj (oneDateFourierWave side (oneDateLatticeSite side p n) k) *
      oneDateFourierWave side (oneDateLatticeSite side p m) k) = _ at h
  rw [h]
  simp_rw [wave_pair_coordinates]
  rw [integral_const_mul, product_latticeCharacter_integral _ (B.positive p.1)]
  by_cases hnm : n = m
  · rw [ite_eq_left hnm, ite_eq_left hnm]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, Complex.ofReal_inj]
    rw [pow_two, ← Real.rpow_add (B.positive p.1)]
    rw [show (-3/2 : ℝ) + (-3/2) = -(3 : ℝ) by norm_num,
      Real.rpow_neg (B.positive p.1).le]
    have hp : side p.1 ^ (3 : ℝ) = side p.1 ^ (3 : ℕ) := by
      simp
    rw [hp]
    exact inv_mul_cancel₀ (pow_ne_zero 3 (B.positive p.1).ne')
  · simp [hnm]

section Tagged

variable {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The tagged insertion into the actual one-particle space. -/
def oneDateTaggedLatticeWave (side : ι → ℝ) (label : (ι × Fin 3) × (Fin 3 → ℤ)) :
    TaggedCubes.Point ι → ℂ :=
  TaggedCubes.taggedMode label.1 (oneDateFourierWave side (oneDateLatticeSite side label.1 label.2))

theorem oneDateTaggedLatticeWave_memLp (B : OneDateCubeGeometry C side)
    (label : (ι × Fin 3) × (Fin 3 → ℤ)) :
    MemLp (oneDateTaggedLatticeWave side label) 2 C.momentumMeasure :=
  C.taggedMode_memLp label.1 (oneDateFourierWave_memLp C side _ (B.finite_cube label.1.1))

theorem oneDateTaggedLatticeWave_pair (B : OneDateCubeGeometry C side)
    (i j : (ι × Fin 3) × (Fin 3 → ℤ)) :
    (∫ x, conj (oneDateTaggedLatticeWave side i x) * oneDateTaggedLatticeWave side j x
      ∂C.momentumMeasure) = if i = j then 1 else 0 := by
  obtain ⟨p, n⟩ := i
  obtain ⟨q, m⟩ := j
  simp only [oneDateTaggedLatticeWave]
  rw [C.taggedMode_pair p q
    (oneDateFourierWave_memLp C side (oneDateLatticeSite side p n) (B.finite_cube p.1))
    (oneDateFourierWave_memLp C side (oneDateLatticeSite side q m) (B.finite_cube q.1))]
  by_cases hp : p = q
  · subst q
    rw [ite_eq_left rfl, oneDateLatticeSite_cube_pair B]
    simp
  · simp [hp]

/-- The literal Fourier lattice is orthonormal in the restricted tagged
one-particle \(L^2\) space. -/
theorem oneDateTaggedLattice_orthonormal (B : OneDateCubeGeometry C side) :
    Orthonormal ℂ (fun label =>
      (oneDateTaggedLatticeWave_memLp B label).toLp (oneDateTaggedLatticeWave side label)) := by
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [L2.inner_def, ← oneDateTaggedLatticeWave_pair B i j]
  apply integral_congr_ae
  filter_upwards [(oneDateTaggedLatticeWave_memLp B i).coeFn_toLp,
    (oneDateTaggedLatticeWave_memLp B j).coeFn_toLp] with x hi hj
  rw [hi, hj, RCLike.inner_apply, mul_comm]

end Tagged
end QG.Scalar.Laboratory

open QG.Scalar.Laboratory
