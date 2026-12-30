import QG.Scalar.Scattering.Radial.OccupationRadialReturnNorm
import QG.Scalar.Scattering.Radial.OccupationRadialPV
import QG.Recognition.Square

/-! A width-uniform estimate for the full spin column at each occupation. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def occupationRadialBound (ϑ : Cutoff) : ℝ :=
  radialMultiplierBound ϑ + ‖starRadialOperator ϑ‖

theorem occupationRadialBound_nonneg (ϑ : Cutoff) : 0 ≤ occupationRadialBound ϑ :=
  add_nonneg (radialMultiplierBound_nonneg ϑ) (norm_nonneg _)

theorem radialWidthOperator_norm_le (ϑ : Cutoff) (width : Option ℝ) :
    ‖radialWidthOperator ϑ width‖ ≤ occupationRadialBound ϑ := by
  cases width with
  | none =>
    exact le_add_of_nonneg_left (radialMultiplierBound_nonneg ϑ)
  | some w =>
    exact (radialFourierOperator_norm_le ϑ w).trans (le_add_of_nonneg_right (norm_nonneg _))

private theorem lintegral_spinColumn_norm_sq {X : Type} {J : Type*} [MeasurableSpace X] [Fintype J]
    {μ : Measure X} {f : X → J → ℂ} (hf : ∀ i, MemLp (fun x => f x i) 2 μ) :
    (∫⁻ x, ENNReal.ofReal (∑ i, ‖f x i‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑ i, ‖(hf i).toLp (fun x => f x i)‖ ^ 2) := by
  have h (i : J) :
      (∫⁻ x, ENNReal.ofReal (‖f x i‖ ^ 2) ∂μ) =
        ENNReal.ofReal (‖(hf i).toLp (fun x => f x i)‖ ^ 2) := by
    rw [← Recognition.sqRepEq (hf i), Recognition.sqNorm (hf i)]
    exact (ofReal_integral_eq_lintegral_ofReal ((hf i).integrable_norm_pow (by decide))
      (Eventually.of_forall fun x => sq_nonneg ‖f x i‖)).symm
  have hsum (x : X) : ENNReal.ofReal (∑ i, ‖f x i‖ ^ 2) =
      ∑ i, ENNReal.ofReal (‖f x i‖ ^ 2) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖f x i‖)
  simp_rw [hsum]
  rw [lintegral_finsetSum' _ (fun i _ => ((hf i).aemeasurable.norm.pow_const 2).ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖(hf i).toLp (fun x => f x i)‖)]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The fixed and star widths have one occupation-independent norm bound. -/
theorem lintegral_occupationRadialProductOutput_norm_sq_le (c : Constants) (ϑ : Cutoff)
    (width : Option ℝ) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    let h := memLp_occupationRestWave_of_ordered c ϑ n hu
    (∫⁻ z, ENNReal.ofReal (∑ i, ‖occupationRadialProductOutput ϑ width u h z i‖ ^ 2)
        ∂occupationLogMassProduct n) ≤
      ENNReal.ofReal (occupationRadialBound ϑ ^ 2) *
        ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖cartesian c u k i‖ ^ 2) := by
  let h := memLp_occupationRestWave_of_ordered c ϑ n hu
  let f (i : Spins (2+n)) := (h i).toLp
    (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2 u z.2 i)
  let μ := (volume : Measure Space3).prod (occupationRestMeasure n)
  let T := radialProductOperator μ (radialWidthOperator ϑ width)
  have hT : ‖T‖ ≤ occupationRadialBound ϑ :=
    (norm_radialProductOperator_le (μ := μ) _).trans (radialWidthOperator_norm_le ϑ width)
  let g (z : OccupationLogMassSpace n) (i : Spins (2+n)) := T (f i) z
  have hg (i : Spins (2+n)) : MemLp (fun z => g z i) 2 (occupationLogMassProduct n) :=
    Lp.memLp (T (f i))
  have he (i : Spins (2+n)) : (hg i).toLp (fun z => g z i) = T (f i) :=
    Lp.ext (hg i).coeFn_toLp
  change (∫⁻ z, ENNReal.ofReal (∑ i, ‖g z i‖ ^ 2) ∂occupationLogMassProduct n) ≤ _
  rw [lintegral_spinColumn_norm_sq hg, ← lintegral_occupationRestWave_cartesian_norm_sq c ϑ n hu,
    lintegral_spinColumn_norm_sq h, ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [he]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_of_opNorm_le hT _) _

/-- Reconstruction of a screened L² product column preserves its squared norm
and yields genuine Cartesian L² components even for arbitrary representatives. -/
theorem occupationRadialReturn_cartesian_memLp_norm_sq (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {a : OccupationLogMassSpace n → Spins (2+n) → ℂ}
    (ha : ∀ i, MemLp (fun z => a z i) 2 (occupationLogMassProduct n))
    (hs : ∀ᵐ z ∂occupationLogMassProduct n, SpinScreened z.1.2 (a z)) :
    (∀ i, MemLp (fun k => cartesian c (occupationRadialReturn ϑ a) k i) 2 volume) ∧
      (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (occupationRadialReturn ϑ a) k i‖ ^ 2)) =
        ∫⁻ z, ENNReal.ofReal (∑ i, ‖a z i‖ ^ 2) ∂occupationLogMassProduct n := by
  let h (i : Spins (2+n)) := (ha i).aemeasurable
  let g (z : OccupationLogMassSpace n) (i : Spins (2+n)) := (h i).mk (fun z => a z i) z
  have hg (i : Spins (2+n)) : Measurable (fun z => g z i) := (h i).measurable_mk
  have he : a =ᵐ[occupationLogMassProduct n] g := by
    have hAll : ∀ᵐ z ∂occupationLogMassProduct n, ∀ i, a z i = g z i :=
      ae_all_iff.mpr fun i => (h i).ae_eq_mk
    exact hAll.mono fun z hz => funext hz
  have hgScr : ∀ᵐ z ∂occupationLogMassProduct n, SpinScreened z.1.2 (g z) := by
    filter_upwards [he, hs] with z he hz
    rwa [← he]
  have hcart : cartesian c (occupationRadialReturn ϑ a) =ᵐ[volume]
      cartesian c (occupationRadialReturn ϑ g) := by
    filter_upwards [ae_occupationLogMassCoordinates_cartesian c ϑ n he] with k hk
    funext i
    simp only [cartesian, occupationRadialReturn, hk]
  have hnorm := lintegral_occupationRadialReturn_cartesian_norm_sq c ϑ n hg hgScr
  have htotal : (∫⁻ z, ENNReal.ofReal (∑ i, ‖a z i‖ ^ 2) ∂occupationLogMassProduct n) < ⊤ := by
    rw [lintegral_spinColumn_norm_sq ha]
    exact ENNReal.ofReal_lt_top
  have hgEq :
      (∫⁻ z, ENNReal.ofReal (∑ i, ‖g z i‖ ^ 2) ∂occupationLogMassProduct n) =
      ∫⁻ z, ENNReal.ofReal (∑ i, ‖a z i‖ ^ 2) ∂occupationLogMassProduct n :=
    lintegral_congr_ae (he.symm.mono fun z hz => by
      change ENNReal.ofReal (∑ i, ‖g z i‖ ^ 2) = _
      rw [hz])
  refine ⟨?_, ?_⟩
  · intro i
    refine MemLp.ae_eq (hcart.symm.mono fun k hk => congrFun hk i) ?_
    rw [memLp_two_iff_ofReal_sq
      (measurable_cartesian_component c (measurable_occupationRadialReturn ϑ hg i))]
    refine lt_of_le_of_lt (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_) (hnorm ▸ hgEq ▸ htotal)
    exact Finset.single_le_sum
      (f := fun j : Spins (2+n) => ‖cartesian c (occupationRadialReturn ϑ g) k j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · calc
      _ = ∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (occupationRadialReturn ϑ g) k i‖ ^ 2) :=
        lintegral_congr_ae (hcart.mono fun k hk => by rw [hk])
      _ = _ := hnorm.trans hgEq

end QG.Scalar.Scattering
