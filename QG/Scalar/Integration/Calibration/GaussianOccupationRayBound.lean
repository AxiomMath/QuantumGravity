import QG.Scalar.Integration.Calibration.GaussianWeightedOccupationTrace

/-! Removing the one-particle weight cutoff in the actual Gaussian shell law. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration
open QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false

private theorem tsum_iSup_of_monotone {ι : Type} {a : ℕ → ι → ℝ≥0∞}
    (ha : Monotone a) : (∑' i, ⨆ t, a t i) = ⨆ t, ∑' i, a t i := by
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  simpa only [lintegral_count] using
    (lintegral_iSup (μ := (Measure.count : Measure ι)) (fun _ _ _ => trivial) ha)

private theorem weightedOccupation_iSup_min {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    (ρ : State H) {w : Space3 → ℝ} (hw : Measurable w) (hω : ∀ k, 0 ≤ w k) :
    weightedOccupation F ρ w =
      ⨆ t : ℕ, weightedOccupation F ρ (fun k => min (w k) t) := by
  let f (i : WaveIndex) (t : ℕ) (k : Shell i.1) :=
    ENNReal.ofReal (∑ l : Fin i.1, min (w (k l)) t)
  have hMeas (i : WaveIndex) (t : ℕ) : Measurable (f i t) := by dsimp [f]; fun_prop
  have hMono (i : WaveIndex) : Monotone (f i) := by
    intro a b hab k
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun l _ =>
      min_le_min le_rfl (Nat.cast_le.mpr hab))
  have hSup (i : WaveIndex) (k : Shell i.1) :
      ENNReal.ofReal (∑ l : Fin i.1, w (k l)) = ⨆ t, f i t k := by
    apply le_antisymm
    · obtain ⟨t, ht⟩ := exists_nat_ge (∑ l : Fin i.1, w (k l))
      apply le_iSup_of_le t
      have hEach (l : Fin i.1) : w (k l) ≤ (t : ℝ) :=
        (Finset.single_le_sum (fun j _ => hω (k j)) (Finset.mem_univ l)).trans ht
      simp only [f, min_eq_left (hEach _)]
      exact le_rfl
    · apply iSup_le
      intro t
      exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun _ _ => min_le_left _ _)
  let a (t j : ℕ) (i : WaveIndex) :=
    ∫⁻ k, f i t k ∂(Recognition.weight (waveMeasure i) (fun k => F.wave i.1 (ρ.vec j) k i.2))
  have ha (j : ℕ) : Monotone (fun t => a t j) :=
    fun t u htu i => lintegral_mono (hMono i htu)
  simp only [weightedOccupation]
  simp_rw [hSup, lintegral_iSup (hMeas _) (hMono _)]
  change (∑' j, ∑' i, ⨆ t, a t j i) = ⨆ t, ∑' j, ∑' i, a t j i
  simp_rw [tsum_iSup_of_monotone (ha _)]
  exact tsum_iSup_of_monotone (fun _ _ h j => ENNReal.tsum_le_tsum (ha j h))

set_option maxHeartbeats 1600000 in
/-- At the fixed fit order the original, uncut Gaussian weighted
occupation is bounded by the absolute trace of the given signed rays. -/
theorem carrierGaussian_weightedOccupation_le_rayTrace {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : 0 < ħ) {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    (κ : Density (fockCarrier (S.fock ħ) (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl (S.fock ħ) (carrier D) f) = Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ))
    (m : ℕ) :
    weightedOccupation (S.fock ħ) ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩
      (fun k => (ħ * ‖k‖) ^ (2 * (2*m+1))) ≤ covarianceRayOccupation D ħ m := by
  let d := 2 * (2*m+1)
  let e (k : Space3) := ħ * ‖k‖
  let w (k : Space3) := e k ^ d
  have he (k : Space3) : 0 ≤ e k := mul_nonneg hħ.le (norm_nonneg k)
  have hw : Measurable w := by dsimp [w, e]; fun_prop
  have hω (k : Space3) : 0 ≤ w k := pow_nonneg (he k) d
  change weightedOccupation (S.fock ħ) _ w ≤ _
  rw [weightedOccupation_iSup_min _ _ hw hω]
  apply iSup_le
  intro t
  let v (k : Space3) := min (w k) t
  let C : ℝ := max 1 t
  have hv : Measurable v := hw.min measurable_const
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hClip (k : Space3) : 0 ≤ v k ∧ v k ≤ t :=
    ⟨le_min (hω k) (Nat.cast_nonneg _), min_le_right _ _⟩
  have hCompare (k : Space3) : 0 ≤ v k ∧ v k ≤ C * e k := by
    refine ⟨(hClip k).1, ?_⟩
    by_cases hk : e k ≤ 1
    · have hd : 1 ≤ d := by dsimp [d]; omega
      have hp : w k ≤ e k := by simpa only [pow_one] using pow_le_pow_of_le_one (he k) hk hd
      exact (min_le_left _ _).trans (hp.trans
        (le_mul_of_one_le_left (he k) (le_max_left _ _)))
    · exact (hClip k).2.trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right hC (le_of_not_ge hk)))
  rw [carrierGaussian_weightedOccupation_eq_rayTrace S hħ D κ hκ hv hC hCompare
    (fun k => (hClip k).2)]
  let I (i : Fin D.size) := ∫ k, v k * ScalarModel.sq (D.dir i) k
  have hIN (i : Fin D.size) : 0 ≤ I i := integral_nonneg fun k =>
    mul_nonneg (hClip k).1 (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hReal (i : Fin D.size) : ENNReal.ofReal (I i) =
      ∫⁻ k, ENNReal.ofReal (v k * ScalarModel.sq (D.dir i) k) := by
    have hI : Integrable (ScalarModel.sq (D.dir i)) volume :=
      integrable_finsetSum _ (fun j _ => Recognition.sqInt ((D.regular i).1.1 j))
    have hIv : Integrable (fun k => v k * ScalarModel.sq (D.dir i) k) volume := by
      apply (hI.norm.const_mul (t : ℝ)).mono' (hv.aestronglyMeasurable.mul hI.1)
      exact ae_of_all _ fun k => by
        rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hClip k).1]
        exact mul_le_mul_of_nonneg_right (hClip k).2 (norm_nonneg _)
    exact ofReal_integral_eq_lintegral_ofReal hIv
      (ae_of_all _ fun k => mul_nonneg (hClip k).1 (Finset.sum_nonneg fun j _ => sq_nonneg _))
  change ENNReal.ofReal (∑ i, D.weight i * I i) ≤ _
  unfold covarianceRayOccupation
  calc
    _ ≤ ENNReal.ofReal (∑ i, |D.weight i| * I i) :=
      ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (le_abs_self _) (hIN i))
    _ = ∑ i, ENNReal.ofReal |D.weight i| *
        ∫⁻ k, ENNReal.ofReal (v k * ScalarModel.sq (D.dir i) k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hIN i))]
      simp_rw [ENNReal.ofReal_mul (abs_nonneg _), hReal]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left ?_ zero_le
      exact lintegral_mono fun k => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun j _ => sq_nonneg _))

end QG.Scalar.Integration
