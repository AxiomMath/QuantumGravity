import QG.Scalar.Geometry.Radial.Mesh.RadialTTShiftL2

/-! The differentiated Cartesian screen commutator on inhomogeneous
Fourier Sobolev orders, used for the frozen longitudinal shift strain. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Boson.TensorTests
open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- This inhomogeneous Fourier weight is equivalent at fixed order to
`(1 + ‖k‖ ^ 2) ^ (m/2)` and submultiplicative for convolution. -/
def radialScreenWeight (m : ℕ) (k : Space3) : ℝ := (1 + ‖k‖) ^ m

private theorem radialScreenWeight_nonneg (m : ℕ) (k : Space3) :
    0 ≤ radialScreenWeight m k := by unfold radialScreenWeight; positivity

private theorem radialScreenWeight_le_mul (m : ℕ) (k q : Space3) :
    radialScreenWeight m k ≤ radialScreenWeight m q * radialScreenWeight m (k-q) := by
  unfold radialScreenWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h := norm_le_insert' k q
  nlinarith [norm_nonneg k, norm_nonneg q, norm_nonneg (k-q),
    mul_nonneg (norm_nonneg q) (norm_nonneg (k-q))]

/-- A weighted physical derivative can be placed at the output or on the
input of the commutator. The same constant works at every fixed order
with the displayed coefficient moment. -/
theorem radial_screen_commutator_weighted_L2 :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (d u : Space3 → ℂ) (a b : Component) (i : Axis)
      (outputDerivative : Bool), Measurable d → Measurable u →
      let w := radialScreenWeight m
      let price := fun q => w q * (‖q‖ * ‖d q‖)
      let input := fun k => (w k : ℂ) * u k
      MemLp price 1 volume → MemLp input 2 volume →
      let H := fun k => (w k : ℂ) *
        ∫ q, radialScreenCommutatorKernel outputDerivative d u a b i k q
      MemLp H 2 volume ∧
        eLpNorm H 2 volume ≤ ‖C‖ₑ * eLpNorm price 1 volume * eLpNorm input 2 volume := by
  obtain ⟨C, hC, hSymbol⟩ := radial_screen_difference_weighted
  refine ⟨C, hC, ?_⟩
  intro m d u a b i outputDerivative hd hu w price input hdp hup H
  have hw : Measurable w := by unfold w radialScreenWeight; fun_prop
  have hp : Measurable price := hw.mul (measurable_norm.mul hd.norm)
  have hi : Measurable input := (Complex.continuous_ofReal.measurable.comp hw).mul hu
  let F (q : Space3) := ‖C * price q‖ₑ
  let G (l : Space3) := ‖input l‖ₑ
  let K (k q : Space3) := (w k : ℂ) * radialScreenCommutatorKernel outputDerivative d u a b i k q
  have hF : Measurable F := (measurable_const.mul hp).enorm
  have hNormF : eLpNorm F 1 volume = ‖C‖ₑ * eLpNorm price 1 volume := by
    change eLpNorm (fun q => ‖(C • price) q‖ₑ) 1 volume = _
    rw [eLpNorm_enorm _ (hp.aestronglyMeasurable.const_smul C), eLpNorm_const_smul]
  have hNormG : eLpNorm G 2 volume = eLpNorm input 2 volume :=
    eLpNorm_enorm _ hi.aestronglyMeasurable
  have hK : Measurable (fun p : Space3 × Space3 => K p.1 p.2) := by
    have hsub : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
      measurable_fst.sub measurable_snd
    have hCoord : Measurable (fun p : Space3 × Space3 =>
        ((if outputDerivative then p.1 else p.1 - p.2) i : ℝ)) := by
      have hc : Measurable (fun k : Space3 => k i) :=
        (PiLp.continuous_apply 2 _ i).measurable
      cases outputDerivative
      exacts [hc.comp hsub, hc.comp measurable_fst]
    exact ((Complex.continuous_ofReal.measurable.comp (hw.comp measurable_fst)).mul
      (((measurable_screenCoordinate a b).comp measurable_fst).sub
        ((measurable_screenCoordinate a b).comp hsub) |>.mul
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hCoord)) |>.mul
          (hd.comp measurable_snd) |>.mul (hu.comp hsub)))
  have hDom (k q : Space3) : ‖K k q‖ₑ ≤ F q * G (k - q) := by
    let l := k - q
    let v := if outputDerivative then k else l
    have hkl : k - l = q := by simp [l]
    have hV : ‖v‖ * ‖screenCoordinate a k b - screenCoordinate a l b‖ ≤ C * ‖q‖ := by
      rw [← hkl]
      cases outputDerivative
      exacts [(hSymbol a b k l).2, (hSymbol a b k l).1]
    have hCoord : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le _ _
    have hW (x : Space3) : 0 ≤ w x := radialScreenWeight_nonneg m x
    have hPrice : 0 ≤ price q := mul_nonneg (hW q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    change ‖K k q‖ₑ ≤ ‖C * price q‖ₑ * ‖input l‖ₑ
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change ‖(w k : ℂ) * ((screenCoordinate a k b - screenCoordinate a l b) *
      (Complex.I * (v i : ℂ)) * d q * u l)‖ ≤ ‖C * price q‖ * ‖(w l : ℂ) * u l‖
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
      Real.norm_of_nonneg (hW _), Real.norm_of_nonneg hC, Real.norm_of_nonneg hPrice]
    calc
      _ = w k * (‖v i‖ * ‖screenCoordinate a k b - screenCoordinate a l b‖) *
          (‖d q‖ * ‖u l‖) := by ring
      _ ≤ (w q * w l) * (C * ‖q‖) * (‖d q‖ * ‖u l‖) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (radialScreenWeight_le_mul m k q)
            ((mul_le_mul_of_nonneg_right hCoord (norm_nonneg _)).trans hV)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (hW q) (hW l))) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by dsimp only [price]; ring
  have hFfin : eLpNorm F 1 volume < ∞ := by
    rw [hNormF]
    exact ENNReal.mul_lt_top enorm_lt_top hdp.eLpNorm_lt_top
  have hGfin : eLpNorm G 2 volume < ∞ := hNormG.trans_lt hup.eLpNorm_lt_top
  have h := cartesianIntegral_bound hF (show Measurable G from hi.enorm) hFfin hGfin hK hDom
  rw [hNormF, hNormG] at h
  simpa only [K, integral_const_mul, H] using h.2

end QG.Scalar.Geometry
