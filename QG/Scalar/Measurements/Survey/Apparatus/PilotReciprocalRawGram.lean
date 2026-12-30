import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralCubeGram
import QG.Scalar.Measurements.Survey.Apparatus.PilotCubicGeometry
import QG.Scalar.Measurements.Survey.Apparatus.PilotCubeParseval

/-! Common raw Gram lower bound for the literal reciprocal lattice, both real phases, in
the unweighted tensor Fourier norm. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem grazingFrozen_lower {z ξ : Space3} {K w r ρ α : ℝ}
    (hK : 0 < K) (hw : 0 < w) (hr : 0 < r) (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (annulus : r ≤ ‖z‖) (carrier : ρ * K ≤ ‖ξ‖)
    (angle : α * K * Real.sqrt w ≤ ‖grazingAngularPart z ξ‖) :
    (r ^ 2 * ρ * α ^ 2) ^ 2 ≤ ∑ v : Axis × Axis, ‖grazingCubeFrozenSymbol z K w ξ v‖ ^ 2 := by
  have hz : z ≠ 0 := norm_pos_iff.mp (hr.trans_le annulus)
  have h := grazingCubicSymbol_frobenius_sq hz ξ
  rw [Fintype.sum_prod_type]
  simp only [grazingCubeFrozenSymbol, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ K ^ 3 * w)), ← Finset.mul_sum]
  change _ ≤ (K ^ 3 * w)⁻¹ ^ 2 * grazingFrobeniusSq (grazingCubicSymbol z ξ)
  rw [h]
  have hDen : 0 < (K ^ 3 * w) ^ 2 := by positivity
  rw [inv_pow, ← div_eq_inv_mul]
  apply (le_div_iff₀ hDen).mpr
  have hbase : r ^ 4 * (ρ * K) ^ 2 * (α * K * Real.sqrt w) ^ 4 ≤
      ‖z‖ ^ 4 * ‖ξ‖ ^ 2 * ‖grazingAngularPart z ξ‖ ^ 4 := by gcongr
  calc
    _ = r ^ 4 * (ρ * K) ^ 2 * (α * K * Real.sqrt w) ^ 4 := by
      simp only [mul_pow]
      rw [show Real.sqrt w ^ 4 = w ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
        Real.sq_sqrt hw.le]]
      ring
    _ ≤ _ := hbase.trans (by
      have hnn : 0 ≤ ‖z‖ ^ 4 * ‖ξ‖ ^ 2 * ‖grazingAngularPart z ξ‖ ^ 4 := by positivity
      linarith)

/-- Once the annular geometry and the literal TT packaging are supplied,
the common raw lower Gram follows on the original list. The constants
are fixed before the mode list, the aperture and the carrier scale. -/
theorem grazingReciprocalRawGram_uniform
    (χ : ContDiffBump (0 : Space3)) {r ρ α Z V U : ℝ} (J : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hα : 0 < α)
    (hZ : 0 ≤ Z) (hV : 0 ≤ V) (hU : 0 ≤ U) :
    ∃ g > 0, ∃ C ≥ 0, ∃ L ≥ 0, ∀ {I : Type} [Fintype I] (n : I → Fin 3 → ℤ),
      Function.Injective n → (∀ i j, n i ≠ -n j) →
      ∀ (a : Fin 3 → ℝ) {d K w : ℝ}, 0 < d → 1 ≤ K → 0 < w → w + Real.sqrt w ≤ 1 →
      3 * (C * Real.sqrt w + L / (K * w)) ≤ (r ^ 2 * ρ * α ^ 2) / 2 →
      let μ := (volume : Measure Space3).restrict (grazingOriginalCube a d)
      let ξ := fun p : I × Bool => grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)
      ∀ (b : Test) (z : Space3) (T : I × Bool → TT),
        z ∈ Metric.closedBall 0 Z → r ≤ ‖z‖ → χ.rOut ≤ ‖z‖ →
        (∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 Z ∧ ‖x - z‖ ≤ J * w ∧ χ.rOut ≤ ‖x‖) →
        (∀ᵐ x ∂μ, (fun y => b (d⁻¹ • (y - z))) =ᶠ[𝓝 x] (fun _ => 1)) →
        (∀ p, ρ * K ≤ ‖ξ p‖ ∧ ‖ξ p‖ ≤ V * K) →
        (∀ p, α * K * Real.sqrt w ≤ ‖grazingAngularPart z (ξ p)‖ ∧
          ‖grazingAngularPart z (ξ p)‖ ≤ U * K * Real.sqrt w) →
        (∀ p (v : Axis × Axis), ∀ᵐ x ∂μ, ((T p).val v.1 v.2 x : ℂ) =
          grazingRawRealTensorComponent χ v.1 v.2 b z
            (grazingReciprocalSite (2 * Real.pi / d) (n p.1)) d K w p.2 x) →
        ∀ c : I × Bool → ℝ,
          g * grazingSlotNorm c ≤ normAmp (fourierSlice (∑ p, c p • ((T p, 0) : Slice))) := by
  obtain ⟨C, hC, hCubic⟩ := grazingCubicVariation_budget χ Z J V U hZ hV hU
  obtain ⟨L, hL, hCube⟩ :=
    grazingLiteralCubeGram_of_cubicBudget χ (isCompact_closedBall (0 : Space3) Z) V
  let g₀ := r ^ 2 * ρ * α ^ 2
  have hg₀ : 0 < g₀ := by positivity
  refine ⟨g₀ / (2 * Real.sqrt 2), by positivity, C, hC, L, hL, ?_⟩
  intro I _ n hn hopp a d K w hd hK hw small precision μ ξ b z T hz hzr hzχ hμ hb hξ hang hT c
  let s : Slice := ∑ p, c p • ((T p, 0) : Slice)
  let u := grazingRestrictSlice a d s
  have hRaw (v : Axis × Axis) : ∀ᵐ x ∂μ, u v x = ∑ p : I × Bool,
      (c p : ℂ) * grazingRawRealTensorComponent χ v.1 v.2 b z
        (grazingReciprocalSite (2 * Real.pi / d) (n p.1)) d K w p.2 x := by
    filter_upwards [grazingRestrictRawTensor_ae a d T c v, ae_all_iff.mpr (fun p => hT p v)]
      with x hx h
    rw [hx]
    exact Finset.sum_congr rfl fun p _ => by rw [h p]
  have hRef := hCube n hn hopp a hd hK hw b z c u (g := g₀) (C := C) hg₀.le
    (fun p => (hξ p).2) (hμ.mono fun _ hx => hx.1) (hμ.mono fun _ hx => hx.2.2) hb
    (fun p => grazingFrozen_lower (by linarith) hw hr hρ.le hα.le hzr (hξ p).1 (hang p).1)
    (fun v => hCubic μ ξ z hz (by linarith) hw.le small hzχ
      (fun p => (hξ p).2) (fun p => (hang p).2) hμ v.1 v.2) hRaw
  calc
    _ = (g₀ / 2) * (grazingSlotNorm c / Real.sqrt 2) := by ring
    _ ≤ (g₀ - 3 * (C * Real.sqrt w + L / (K * w))) *
        (grazingSlotNorm c / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right (by change 3 * (C * Real.sqrt w + L / (K * w)) ≤ g₀ / 2 at precision; linarith)
        (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ ‖u‖ := hRef
    _ ≤ _ := grazingRestrictSlice_le_normAmp a d s

/-- Reindex the complete real bank into the raw Fourier norm consumed
by the existing reciprocal infrared theorem. -/
theorem grazingRawGram_reindex {I : Type} [Fintype I] {n : ℕ}
    (e : (I × Bool) ≃ Fin n) (T : I × Bool → TT) {g : ℝ}
    (lower : ∀ c : I × Bool → ℝ,
      g * grazingSlotNorm c ≤ normAmp (fourierSlice (∑ p, c p • ((T p, 0) : Slice)))) :
    ∀ c : Fin n → ℝ, g * grazingSlotNorm c ≤ normAmp (rawTensorFourier (T ∘ e.symm) c) := by
  intro c
  have hn : grazingSlotNorm (c ∘ e) = grazingSlotNorm c := by
    unfold grazingSlotNorm
    congr 1
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hs : (∑ p : I × Bool, (c ∘ e) p • ((T p, 0) : Slice)) =
      ∑ j : Fin n, c j • (((T ∘ e.symm) j, 0) : Slice) := by
    exact Fintype.sum_equiv e _ _ fun p => by simp
  simpa only [hn, hs, rawTensorFourier] using lower (c ∘ e)


end QG.Scalar.Laboratory.NativePilotAdmission
