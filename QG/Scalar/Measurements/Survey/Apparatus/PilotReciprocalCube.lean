import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedLattice
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbolExtract
import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredLattice
import QG.Scalar.Measurements.Survey.Apparatus.PilotSeparatedSynthesis

/-! Orthogonality on the original aperture cube, with the same radian
carrier convention as the Cartesian tensor packet. -/

noncomputable section

open MeasureTheory Filter Set WithLp
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private wave_pair_coordinates product_latticeCharacter_integral from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedLattice

set_option autoImplicit false

def grazingOriginalCube (a : Fin 3 → ℝ) (d : ℝ) : Set Space3 :=
  ofLp ⁻¹' oneDateCoordinateBox a d

theorem grazingOriginalCube_measurable (a : Fin 3 → ℝ) (d : ℝ) :
    MeasurableSet (grazingOriginalCube a d) := by
  apply MeasurableSet.preimage _ (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  exact (measurableSet_pi (countable_univ : (univ : Set (Fin 3)).Countable)).mpr
    (Or.inl fun _ _ => measurableSet_Ioc)

def grazingCubeWave (d : ℝ) (n : Fin 3 → ℤ) : Space3 → ℂ :=
  oneDateFourierWave (fun _ : Unit => d)
    (oneDateLatticeSite (fun _ : Unit => d) ((), 0) (-n))

theorem grazingCubeWave_formula {d : ℝ} (hd : 0 < d) (n : Fin 3 → ℤ) (x : Space3) :
    grazingCubeWave d n x =
      ((d * Real.sqrt d)⁻¹ : ℝ) * grazingCarrierPhase (grazingReciprocalSite (2 * Real.pi / d) n) x := by
  have hpos : (oneDateLatticeSite (fun _ : Unit => d) ((), 0) (-n)).position =
      -grazingReciprocalSite (2 * Real.pi / d) n := by
    ext i
    change (2 * Real.pi / d) * ((-n i : ℤ) : ℝ) = -(2 * Real.pi / d * (n i : ℝ))
    simp
  have hnorm : d ^ (-3 / 2 : ℝ) = (d * Real.sqrt d)⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) from by norm_num, Real.rpow_neg hd.le,
      Real.rpow_add hd, Real.rpow_one, ← Real.sqrt_eq_rpow]
  simp only [grazingCubeWave, oneDateFourierWave, hpos, hnorm, grazingCarrierPhase,
    inner_neg_right, Complex.ofReal_neg, neg_mul_neg, real_inner_comm x]

private theorem grazingCube_coordinates (a : Fin 3 → ℝ) (d : ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      ((volume : Measure Space3).restrict (grazingOriginalCube a d))
      ((volume : Measure (Fin 3 → ℝ)).restrict (oneDateCoordinateBox a d)) := by
  apply (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).restrict_preimage
  exact (measurableSet_pi (countable_univ : (univ : Set (Fin 3)).Countable)).mpr
    (Or.inl fun _ _ => measurableSet_Ioc)

private theorem grazingCube_volume (a : Fin 3 → ℝ) (d : ℝ) :
    volume (grazingOriginalCube a d) = ENNReal.ofReal d ^ 3 := by
  have h := (grazingCube_coordinates a d).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  simp only [preimage_univ, Measure.restrict_apply_univ] at h
  rw [h, volume_pi, oneDateCoordinateBox, Measure.pi_pi]
  simp [Real.volume_Ioc, Finset.prod_const]

theorem grazingCubeWave_memLp (a : Fin 3 → ℝ) {d : ℝ} (hd : 0 < d) (n : Fin 3 → ℤ) :
    MemLp (grazingCubeWave d n) 2 ((volume : Measure Space3).restrict (grazingOriginalCube a d)) := by
  let μ := (volume : Measure Space3).restrict (grazingOriginalCube a d)
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, grazingCube_volume]; finiteness⟩
  have hform := funext (grazingCubeWave_formula hd n)
  rw [hform]
  refine (memLp_const (μ := μ) ‖(((d * Real.sqrt d)⁻¹ : ℝ) : ℂ)‖).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold grazingCarrierPhase
    fun_prop
  · exact ae_of_all μ fun x => by
      rw [norm_mul, grazingCarrierPhase, Complex.norm_exp_I_mul_ofReal, mul_one]

theorem grazingCubeWave_pair (a : Fin 3 → ℝ) {d : ℝ} (hd : 0 < d) (n m : Fin 3 → ℤ) :
    (∫ x in grazingOriginalCube a d, conj (grazingCubeWave d n x) * grazingCubeWave d m x) =
      if n = m then 1 else 0 := by
  have h := (grazingCube_coordinates a d).integral_comp'
    (fun x => conj (grazingCubeWave d n (toLp 2 x)) * grazingCubeWave d m (toLp 2 x))
  change (∫ x in grazingOriginalCube a d, conj (grazingCubeWave d n x) * grazingCubeWave d m x) = _ at h
  rw [h]
  simp only [grazingCubeWave, wave_pair_coordinates, integral_const_mul, product_latticeCharacter_integral _ hd]
  by_cases hnm : n = m
  · subst m
    simp only [↓reduceIte]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, Complex.ofReal_inj]
    rw [pow_two, ← Real.rpow_add hd]
    rw [show (-3/2 : ℝ) + (-3/2) = -(3 : ℝ) from by norm_num, Real.rpow_neg hd.le,
      show d ^ (3 : ℝ) = d ^ (3 : ℕ) by simp, inv_mul_cancel₀ (pow_ne_zero _ hd.ne')]
  · have hn : -n ≠ -m := fun h => hnm (neg_injective h)
    simp [hnm, hn]

def grazingCubeWaveLp (a : Fin 3 → ℝ) {d : ℝ} (hd : 0 < d) (n : Fin 3 → ℤ) :
    Lp ℂ 2 ((volume : Measure Space3).restrict (grazingOriginalCube a d)) :=
  (grazingCubeWave_memLp a hd n).toLp _

theorem grazingCubeWave_orthonormal (a : Fin 3 → ℝ) {d : ℝ} (hd : 0 < d) :
    Orthonormal ℂ (grazingCubeWaveLp a hd) := by
  refine orthonormal_iff_ite.mpr fun n m => ?_
  rw [L2.inner_def, ← grazingCubeWave_pair a hd n m]
  apply integral_congr_ae
  filter_upwards [(grazingCubeWave_memLp a hd n).coeFn_toLp,
    (grazingCubeWave_memLp a hd m).coeFn_toLp] with x hx hy
  change ⟪grazingCubeWaveLp a hd n x, grazingCubeWaveLp a hd m x⟫_ℂ = _
  rw [show grazingCubeWaveLp a hd n x = _ from hx,
    show grazingCubeWaveLp a hd m x = _ from hy, RCLike.inner_apply, mul_comm]


end QG.Scalar.Laboratory.NativePilotAdmission
