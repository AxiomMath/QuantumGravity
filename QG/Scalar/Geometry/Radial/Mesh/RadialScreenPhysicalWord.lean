import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftScreen
import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

/-! Physical L² representatives of the commuted screened strain. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel
open private spatialWeight_norm_le realInverseAngular realInverseAngular_norm
  from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Ordered spectral differentiation through order m costs only the
displayed inhomogeneous Fourier weight. Taking the real angular L²
inverse gives the corresponding norm bound on physical Lebesgue space. -/
theorem radial_screen_physical_word_price {f : Space3 → ℂ} {m : ℕ}
    (hW : MemLp (fun k => (radialScreenWeight m k : ℂ) * f k) 2 volume)
    (a : List Axis) (ha : a.length ≤ m) :
    ∃ h : MemLp (spatialWeight a f) 2 volume,
      ‖realInverseAngular (h.toLp (spatialWeight a f))‖ ≤
        lpNorm (fun k => (radialScreenWeight m k : ℂ) * f k) 2 volume := by
  let W (k : Space3) := radialScreenWeight m k
  have hWM : Measurable (fun k => (W k : ℂ)⁻¹) := by
    dsimp only [W, radialScreenWeight]
    fun_prop
  have hW1 (k : Space3) : 1 ≤ W k := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hf : AEStronglyMeasurable f volume := by
    apply ((hWM.aestronglyMeasurable).mul hW.aestronglyMeasurable).congr
    apply Eventually.of_forall
    intro k
    change (W k : ℂ)⁻¹ * ((W k : ℂ) * f k) = f k
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hW1 k)).ne'), one_mul]
  have hMeas (b : List Axis) : AEStronglyMeasurable (spatialWeight b f) volume := by
    induction b with
    | nil => exact hf
    | cons j b ih =>
      exact (((PiLp.continuous_apply 2 _ j).measurable.complex_ofReal.mul
        measurable_const).aestronglyMeasurable).mul ih
  have hDom (k : Space3) : ‖spatialWeight a f k‖ ≤ ‖(W k : ℂ) * f k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hW1 k))]
    apply (spatialWeight_norm_le a f k).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ (1 + ‖k‖) ^ a.length :=
        pow_le_pow_left₀ (norm_nonneg k) (le_add_of_nonneg_left zero_le_one) a.length
      _ ≤ W k := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) ha
  let h := hW.mono (hMeas a) (.of_forall hDom)
  refine ⟨h, (realInverseAngular_norm _).trans ?_⟩
  rw [Lp.norm_toLp, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hW.eLpNorm_ne_top (eLpNorm_mono_ae (hMeas a) (.of_forall hDom))

end QG.Scalar.Geometry

namespace QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private abbrev ShiftRow := RadialSpatialWordSix × Component × Axis

private def shiftWordSpectrum (d : Space3 → ℂ) (Y : Space3 → Axis → ℂ) (q : ShiftRow) :
    Space3 → ℂ := spatialWeight (List.ofFn q.1.2) (screenedStrainSpectrum d Y q.2.1 q.2.2)

/-- Sum the physical L² squares of the exact normalized screened
shift-strain symbols through six words, including the fixed ADM factor.
The date and direction uniformity is the same as for the individual
spectral bounds. -/
theorem tangent_screened_strain_word_sum_bound (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C,
      ∃ (d : Space3 → ℂ) (Y : Space3 → Axis → ℂ),
        (A.a r.t).1.1 = inverseReal d ∧
        (∀ i j, ∃ H : SpatialLpJets 2 6 (r.tangentShiftStrain i j),
          (fun k => radialNativeShiftStrain Y k (tt i j)) =ᵐ[volume]
            slotFourier (r.tangentShiftStrain i j) H.value) ∧
        ∃ L : ∀ q : ShiftRow, MemLp (shiftWordSpectrum d Y q) 2 volume,
          (∑ q, ‖units.kappa⁻¹ • realInverseAngular ((L q).toLp (shiftWordSpectrum d Y q))‖ ^ 2) ≤
            B * r.weight ^ 2 := by
  obtain ⟨F, hF, hSpectrum⟩ := tangent_screened_strain_spectrum_priced (A := A) (K := K) hK hC
  let G := ‖units.kappa⁻¹‖ * F
  refine ⟨(Fintype.card ShiftRow : ℝ) * G ^ 2, by positivity, fun r => ?_⟩
  obtain ⟨d, Y, _, _, _, hCoef, _, hStrain, hW⟩ := hSpectrum r
  refine ⟨d, Y, hCoef, fun i j => ?_, ?_⟩
  · obtain ⟨H, hEq, _⟩ := hStrain i j
    exact ⟨H, hEq⟩
  have hEach (q : ShiftRow) : ∃ L : MemLp (shiftWordSpectrum d Y q) 2 volume,
      ‖units.kappa⁻¹ • realInverseAngular (L.toLp (shiftWordSpectrum d Y q))‖ ≤ G * r.weight := by
    have hWord : (List.ofFn q.1.2).length ≤ 6 := by
      simp only [List.length_ofFn]
      exact Nat.le_of_lt_succ q.1.1.isLt
    obtain ⟨L, hL⟩ := radial_screen_physical_word_price (hW q.2.1 q.2.2).1 _ hWord
    refine ⟨L, ?_⟩
    rw [norm_smul, show G * r.weight = ‖units.kappa⁻¹‖ * (F * r.weight) by dsimp only [G]; ring]
    exact mul_le_mul_of_nonneg_left (hL.trans (hW q.2.1 q.2.2).2) (norm_nonneg _)
  choose L hL using hEach
  refine ⟨L, ?_⟩
  calc
    _ ≤ ∑ _ : ShiftRow, (G * r.weight) ^ 2 :=
      Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hL q) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_assoc]

end QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection
