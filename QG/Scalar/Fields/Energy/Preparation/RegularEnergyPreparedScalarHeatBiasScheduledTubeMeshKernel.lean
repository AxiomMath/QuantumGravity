import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeKernelCutoff
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeProductKernel
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledReadSymbol

/-! Fixed-order cutoff bounds in the coefficient and Euclidean mesh norms. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

namespace QG.Scalar.Fields

open private heatCutoffUnitBump
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeCutoff

/-- The price through order `n` of the one fixed complex-coordinate kernel.
Only the derivative order enters this constant. -/
def regularHeatScheduled_meshKernelOrder (n : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (n + 1), regularHeatCutoffKernelPrice ℂ i

theorem regularHeatScheduled_meshKernelOrder_ge_one (n : ℕ) :
    1 ≤ regularHeatScheduled_meshKernelOrder n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => regularHeatCutoffKernelPrice_nonneg ℂ i)

private theorem scheduledTube_meshKernelOrder_mono : Monotone regularHeatScheduled_meshKernelOrder := by
  intro m n hmn
  unfold regularHeatScheduled_meshKernelOrder
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hmn))
    (fun i _ _ => regularHeatCutoffKernelPrice_nonneg ℂ i)) 1

private theorem scheduledTube_fixed_kernel :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, 0 ≤ f z) ∧ tsupport f ⊆ closedBall 0 1 ∧
      (∫ z, f z = 1) ∧
        ∀ k n, n ≤ k → (∫ z, ‖iteratedFDeriv ℝ n f z‖) ≤ regularHeatScheduled_meshKernelOrder k ^ n := by
  let A (n : ℕ) := regularHeatCutoffKernelPrice ℂ n
  let bump := heatCutoffUnitBump ℂ
  refine ⟨bump.normed volume, bump.contDiff_normed, bump.nonneg_normed, ?_, bump.integral_normed, ?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro z hz
    exact ball_subset_closedBall (by simpa [bump, heatCutoffUnitBump] using
      (show z ∈ ball 0 bump.rOut by rwa [← bump.support_normed_eq (μ := volume)]))
  · intro k n hn
    change A n ≤ regularHeatScheduled_meshKernelOrder k ^ n
    rcases n with _ | n
    · simp [A, regularHeatScheduledTube_literal_kernel_order_zero]
    · have hA : A (n + 1) ≤ ∑ i ∈ Finset.range (k + 1), A i :=
        Finset.single_le_sum (f := A) (fun i _ => regularHeatCutoffKernelPrice_nonneg ℂ i)
          (Finset.mem_range.mpr (by omega))
      calc
        _ ≤ regularHeatScheduled_meshKernelOrder k :=
          hA.trans (le_add_of_nonneg_left zero_le_one)
        _ ≤ _ := by
          simpa only [pow_one] using
            (pow_le_pow_right₀ (regularHeatScheduled_meshKernelOrder_ge_one k)
              (show 1 ≤ n + 1 by omega))

/-- Each mesh has one mass-one kernel for all orders and both norms.
The constants per order depend only on the fixed complex-coordinate
kernel. The Euclidean kernel uses a smaller product box to stay
inside its ball. -/
theorem regularHeatScheduledTube_mesh_kernels_all (d : ℕ) {a : ℝ} (ha : 0 < a) :
    let price (n : ℕ) := (a⁻¹ * regularHeatScheduled_meshKernelOrder n * ((d : ℝ) + 1) ^ (2 : ℕ)) ^ n
    (∃ f : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ closedBall 0 a ∧
      (∫ x, f x = 1) ∧ ∀ n, (∫ x, ‖iteratedFDeriv ℝ n f x‖) ≤ price n) ∧
    ∃ g : EuclideanSpace ℂ (Fin d) → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ closedBall 0 a ∧
      (∫ x, g x = 1) ∧ ∀ n, (∫ x, ‖iteratedFDeriv ℝ n g x‖) ≤ price n := by
  obtain ⟨f, hf, hf₀, hfS, hfMass, hfD⟩ := scheduledTube_fixed_kernel
  have hProduct (n : ℕ) := regularHeatScheduledTube_product_mollifier_through
    (ι := Fin d) f hf hf₀ hfS hfMass (hfD n)
  obtain ⟨hG, hG₀, hGS, hGMass, _⟩ := hProduct 0
  have hGD (n : ℕ) := (hProduct n).2.2.2.2 n le_rfl
  let G (x : Fin d → ℂ) := ∏ i, f (x i)
  let D : ℝ := (d : ℝ) + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let c := D / a
  have hc : 0 < c := div_pos hD₀ ha
  let L := (LinearEquiv.smulOfNeZero ℝ (Fin d → ℂ) c hc.ne').toContinuousLinearEquiv
  have hL' (x : Fin d → ℂ) : L x = c • x := rfl
  have hLinv' (x : Fin d → ℂ) : L.symm x = c⁻¹ • x := rfl
  have hL : ‖(L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ ≤ c := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro x
    change ‖L x‖ ≤ _
    rw [hL', norm_smul, Real.norm_of_nonneg hc.le]
  let I := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)
  have hI (x : EuclideanSpace ℂ (Fin d)) : ‖I x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (PiLp.norm_apply_le x)
  have hIinv (x : Fin d → ℂ) : ‖I.symm x‖ ≤ D * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD₀.le (norm_nonneg _))).mp
    change ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, mul_pow]
    calc
      _ ≤ ∑ _ : Fin d, ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
      _ ≤ D ^ 2 * ‖x‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp [D]
        nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg (d : ℝ)]
  have hInv : D * c⁻¹ = a := by dsimp [c]; field_simp
  let B := regularHeatScheduled_meshKernelOrder
  have hB (n : ℕ) : 1 ≤ B n := regularHeatScheduled_meshKernelOrder_ge_one n
  have hFwd (n : ℕ) : c * ((Fintype.card (Fin d) : ℝ) * B n) ≤ a⁻¹ * B n * D ^ 2 := by
    rw [Fintype.card_fin]
    have h : (d : ℝ) ≤ D := by dsimp [D]; linarith
    calc
      _ ≤ c * (D * B n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (zero_le_one.trans (hB n))) hc.le
      _ = _ := by dsimp [c]; ring
  have hKernel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
      (T : E ≃L[ℝ] (Fin d → ℂ)) (hT : ‖(T : E →L[ℝ] (Fin d → ℂ))‖ ≤ c)
      (hTi : ‖(T.symm : (Fin d → ℂ) →L[ℝ] E)‖ ≤ a) :
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ closedBall 0 a ∧
        (∫ x, g x = 1) ∧ ∀ n, (∫ x, ‖iteratedFDeriv ℝ n g x‖) ≤
          (a⁻¹ * B n * D ^ 2) ^ n := by
    obtain ⟨g, hg, _, hs, hm, hDeriv⟩ :=
      regularHeatScheduledTube_kernel_transfer T hTi G hG hG₀ hGS hGMass
    refine ⟨g, hg, hs, hm, fun n => (hDeriv n).trans ?_⟩
    calc
      _ ≤ c ^ n * ((Fintype.card (Fin d) : ℝ) * B n) ^ n :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hT _) (hGD n)
          (integral_nonneg fun _ => norm_nonneg _) (pow_nonneg hc.le _)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀
          (mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hB n))))
          (hFwd n) _
  refine ⟨hKernel L hL ?_, hKernel (I.trans L) ?_ ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ ha.le
    intro x
    change ‖L.symm x‖ ≤ _
    rw [hLinv', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact mul_le_mul_of_nonneg_right
      (calc c⁻¹ ≤ D * c⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hc.le) hD
            _ = a := hInv) (norm_nonneg _)
  · apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro x
    change ‖L (I x)‖ ≤ _
    rw [hL', norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (hI x) hc.le
  · apply ContinuousLinearMap.opNorm_le_bound _ ha.le
    intro x
    change ‖I.symm (L.symm x)‖ ≤ _
    apply (hIinv _).trans
    rw [hLinv', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← mul_assoc, hInv]

/-- One constant through order four recovers the energy compression price. -/
theorem regularHeatScheduledTube_mesh_kernels :
    ∃ B ≥ (1 : ℝ), ∀ d : ℕ, ∀ a > (0 : ℝ),
      let price (n : ℕ) := (a⁻¹ * B * ((d : ℝ) + 1) ^ (2 : ℕ)) ^ n
      (∃ f : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ closedBall 0 a ∧
        (∫ x, f x = 1) ∧ ∀ n ≤ 4, (∫ x, ‖iteratedFDeriv ℝ n f x‖) ≤ price n) ∧
      ∃ g : EuclideanSpace ℂ (Fin d) → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ closedBall 0 a ∧
        (∫ x, g x = 1) ∧ ∀ n ≤ 4, (∫ x, ‖iteratedFDeriv ℝ n g x‖) ≤ price n := by
  refine ⟨regularHeatScheduled_meshKernelOrder 4, regularHeatScheduled_meshKernelOrder_ge_one 4, ?_⟩
  intro d a ha price
  obtain ⟨⟨f,hf,hfS,hfMass,hfD⟩, ⟨g,hg,hgS,hgMass,hgD⟩⟩ := regularHeatScheduledTube_mesh_kernels_all d ha
  have hPrice (n : ℕ) (hn : n ≤ 4) :
      (a⁻¹ * regularHeatScheduled_meshKernelOrder n * ((d : ℝ) + 1)^2)^n ≤ price n := by
    apply pow_le_pow_left₀
    · have hB := regularHeatScheduled_meshKernelOrder_ge_one n
      positivity
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (scheduledTube_meshKernelOrder_mono hn) (inv_nonneg.mpr ha.le)) (sq_nonneg _)
  exact ⟨⟨f,hf,hfS,hfMass,fun n hn => (hfD n).trans (hPrice n hn)⟩,
    ⟨g,hg,hgS,hgMass,fun n hn => (hgD n).trans (hPrice n hn)⟩⟩

def regularHeatScheduled_meshOrderPrice (d : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  (a⁻¹ * regularHeatScheduled_meshKernelOrder n * ((d : ℝ) + 1) ^ 2) ^ n

theorem regularHeatScheduled_meshOrderPrice_nonneg (d : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 ≤ regularHeatScheduled_meshOrderPrice d a n := by
  have h := zero_le_one.trans (regularHeatScheduled_meshKernelOrder_ge_one n)
  unfold regularHeatScheduled_meshOrderPrice
  positivity

theorem regularHeatScheduled_meshCutoffsThrough {d : ℕ} {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∀ K : Set (Fin d → ℂ), IsCompact K →
      regularHeatScheduled_cutoffOn k a (regularHeatScheduled_meshOrderPrice d a) K) ∧
    (∀ K : Set (EuclideanSpace ℂ (Fin d)), IsCompact K →
      regularHeatScheduled_cutoffOn k a (regularHeatScheduled_meshOrderPrice d a) K) := by
  obtain ⟨⟨f, hf, hs, hm, hd⟩, ⟨g, hg, hs', hm', hd'⟩⟩ :=
    regularHeatScheduledTube_mesh_kernels_all d ha
  constructor
  · intro K hK
    obtain ⟨χ, hc, hComp, hSupport, hEq, hD⟩ :=
      regularHeatScheduledTube_cutoff_of_kernel hK ha f hf hs hm
    exact ⟨χ, hc k, hComp, hSupport, hEq, fun n _ x => (hD n x).trans (hd n)⟩
  · intro K hK
    obtain ⟨χ, hc, hComp, hSupport, hEq, hD⟩ :=
      regularHeatScheduledTube_cutoff_of_kernel hK ha g hg hs' hm'
    exact ⟨χ, hc k, hComp, hSupport, hEq, fun n _ x => (hD n x).trans (hd' n)⟩

end QG.Scalar.Fields
