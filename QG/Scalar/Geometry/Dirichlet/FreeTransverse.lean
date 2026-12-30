import QG.Scalar.Geometry.Dirichlet.Plancherel
import QG.Boson.LegActions

/-! The trace and divergence cancellations of the reconstructed free tensor fields. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH.RegularFlow

private def ttSpectrum (y : Amp) (sign : ℝ) (k : Space3) : Fibre :=
  fun i => y k i + sign • realMate y k i

private theorem ttSpectrum_screen {y : Amp} (hy : SmoothEnergy y) (sign : ℝ) :
    ∀ᵐ k ∂volume, Screen k (ttSpectrum y sign k) := by
  have h0 := hy 0
  change Amplitude (fun k => bracket k ^ (0 : ℕ) • y k) at h0
  have h : Amplitude y := by simpa only [pow_zero, one_smul] using h0
  filter_upwards [h.2, (QG.Boson.mate_valid h).2] with k hk hm
  have hs := QG.Boson.screen_add hk (QG.Boson.screen_smul (sign : ℂ) hm)
  change Screen k (fun i => y k i + sign • realMate y k i)
  simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Screen, smul_eq_mul] using hs

private theorem sum_inverseReal_eq_zero (f : Axis → Space3 → ℂ)
    (hf : ∀ i, Integrable (f i)) (hz : ∀ᵐ k ∂volume, ∑ i, f i k = 0) (x : Space3) :
    ∑ i, inverseReal (f i) x = 0 := by
  have hcis : Continuous (fun k : Space3 => cis ⟪k,x⟫_ℝ) := by
    unfold cis
    fun_prop
  have hi (i : Axis) : Integrable (fun k => cis ⟪k,x⟫_ℝ * f i k) := by
    refine (hf i).mono (hcis.aestronglyMeasurable.mul (hf i).aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_)
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  unfold inverseReal
  rw [← Finset.mul_sum]
  change (2 * Real.pi) ^ (-3 / 2 : ℝ) *
    (∑ i, Complex.reCLM (∫ k, cis ⟪k,x⟫_ℝ * f i k)) = 0
  rw [← map_sum, ← integral_finsetSum _ (fun i _ => hi i)]
  have he : (fun k => ∑ i, cis ⟪k,x⟫_ℝ * f i k) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hz] with k hk
    rw [← Finset.mul_sum, hk, mul_zero]
  rw [integral_congr_ae he, integral_zero, map_zero, mul_zero]

private theorem trace_inverseReal {y : Amp} (hy : SmoothEnergy y) (sign : ℝ)
    (w : Space3 → ℂ) {m : ℕ} (hw : MemLp (energyFourierWeight m w) 2 volume) (x : Space3) :
    ∑ i, inverseReal (fun k => w k * ttSpectrum y sign k (tt i i)) x = 0 := by
  apply sum_inverseReal_eq_zero _ (fun i => spectrum_integrable (hy m) hw sign (tt i i)) _ x
  filter_upwards [ttSpectrum_screen hy sign] with k hk
  change (∑ i, w k * ttSpectrum y sign k (tt i i)) = 0
  rw [← Finset.mul_sum, hk.2.1, mul_zero]

private theorem divergence_inverseReal {y : Amp} (hy : SmoothEnergy y) (sign : ℝ)
    (w : Space3 → ℂ) {m : ℕ}
    (hw : ∀ i, MemLp (energyFourierWeight m (derivWeight i w)) 2 volume) (j : Axis) (x : Space3) :
    ∑ i, inverseReal (fun k => derivWeight i w k * ttSpectrum y sign k (tt i j)) x = 0 := by
  apply sum_inverseReal_eq_zero _ (fun i => spectrum_integrable (hy m) (hw i) sign (tt i j)) _ x
  filter_upwards [ttSpectrum_screen hy sign] with k hk
  calc
    _ = (Complex.I * w k) * ∑ i, (k i : ℂ) * ttSpectrum y sign k (tt i j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [derivWeight, ttSpectrum]
        ring
    _ = 0 := by rw [hk.2.2 j, mul_zero]

/-- The reconstructed tensor position has zero flat trace everywhere. -/
theorem position_tt_trace {y : Amp} (hy : SmoothEnergy y) (x : Space3) :
    ∑ i, position y (tt i i) x = 0 := by
  have hs (i : Axis) := positionDerivative_spectrum (m := 2) (a := []) (by simp) hy (tt i i)
  calc
    _ = ∑ i, inverseReal (fun q => spatialWeight [] positionFourierWeight q *
        ttSpectrum y 1 q (tt i i)) x :=
      Finset.sum_congr rfl fun i _ => congrFun (hs i).2 x
    _ = 0 := trace_inverseReal hy 1 (spatialWeight [] positionFourierWeight) (hs 0).1 x

/-- The pointwise cancellations of the tensor position and velocity in the free chart. -/
theorem free_transverse {y : Amp} (hy : SmoothEnergy y) :
    (∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0) ∧
    (∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0) ∧
    (∀ x, ∑ i, velocity y (tt i i) x = 0) ∧
    (∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k x
    have hs (i : Axis) := positionDerivative_spectrum (m := 3) (a := [k]) le_rfl hy (tt i i)
    calc
      _ = ∑ i, inverseReal (fun q => spatialWeight [k] positionFourierWeight q *
          ttSpectrum y 1 q (tt i i)) x :=
        Finset.sum_congr rfl fun i _ => congrFun (hs i).2 x
      _ = 0 := trace_inverseReal hy 1 (spatialWeight [k] positionFourierWeight) (hs 0).1 x
  · intro j x
    have hs (i : Axis) := positionDerivative_spectrum (m := 3) (a := [i]) le_rfl hy (tt i j)
    calc
      _ = ∑ i, inverseReal (fun q => derivWeight i positionFourierWeight q *
          ttSpectrum y 1 q (tt i j)) x :=
        Finset.sum_congr rfl fun i _ => congrFun (hs i).2 x
      _ = 0 := divergence_inverseReal hy 1 positionFourierWeight (fun i => (hs i).1) j x
  · intro x
    have hs (i : Axis) := velocityDerivative_spectrum (m := 2) (a := []) le_rfl hy (tt i i)
    calc
      _ = ∑ i, inverseReal (fun q => velocityFourierWeight q *
          ttSpectrum y (-1) q (tt i i)) x :=
        Finset.sum_congr rfl fun i _ => congrFun (hs i).2 x
      _ = 0 := trace_inverseReal hy (-1) velocityFourierWeight (hs 0).1 x
  · intro j x
    have hs (i : Axis) := velocityDerivative_spectrum (m := 3) (a := [i]) le_rfl hy (tt i j)
    calc
      _ = ∑ i, inverseReal (fun q => derivWeight i velocityFourierWeight q *
          ttSpectrum y (-1) q (tt i j)) x :=
        Finset.sum_congr rfl fun i _ => congrFun (hs i).2 x
      _ = 0 := divergence_inverseReal hy (-1) velocityFourierWeight (fun i => (hs i).1) j x

end QG.Scalar.Geometry
