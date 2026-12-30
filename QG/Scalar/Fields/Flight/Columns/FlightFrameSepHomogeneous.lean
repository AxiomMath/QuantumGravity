import QG.Scalar.Fields.Flight.Columns.FlightFrameHomogeneous
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparable
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentumWindow

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {F : E → Space3 → Space3 → ℂ} {a : Space3 → ℂ} {d : ℝ}

theorem FlightFrameSeparable.homogeneous (h : FlightFrameSeparable I F a)
    (hF : ∀ t ∈ I, ∀ x, FlightFrameHomogeneous d (F t x)) (ha : FlightFrameHomogeneous d a) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → E → Function3) (c : ι → ℝ) (b : ι → Space3 → ℂ),
      (∀ i, FlightFrameAtInfinity I (p i) (c i)) ∧ (∀ i, ContDiffOn ℝ ∞ (b i) {0}ᶜ) ∧
      (∀ i, FlightFrameHomogeneous d (b i)) ∧
      (∀ t ∈ I, ∀ x k, k ≠ 0 → F t x k = ∑ i, (p i t x : ℂ) * b i k) ∧
      ∀ k, k ≠ 0 → a k = ∑ i, (c i : ℂ) * b i k := by
  classical
  obtain ⟨ι, hι, p, c, B, hp, hB, hSep, hFlat⟩ := h
  let direction (k : Space3) := ‖k‖⁻¹ • k
  let b (i : ι) (k : Space3) := (‖k‖ ^ d : ℝ) • B i (direction k)
  have hNormNe (k : Space3) (hk : k ≠ 0) : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hDirectionNe (k : Space3) (hk : k ≠ 0) : direction k ≠ 0 :=
    smul_ne_zero (inv_ne_zero (hNormNe k hk)) hk
  have hNorm : ContDiffOn ℝ ∞ (fun k : Space3 => ‖k‖) {0}ᶜ := fun k hk =>
    (contDiffAt_norm ℝ (show k ≠ 0 from hk)).contDiffWithinAt
  have hDirection : ContDiffOn ℝ ∞ direction {0}ᶜ :=
    (hNorm.inv hNormNe).smul contDiffOn_id
  have hPower : ContDiffOn ℝ ∞ (fun k : Space3 => ‖k‖ ^ d) {0}ᶜ :=
    hNorm.rpow_const_of_ne hNormNe
  have hScaleDirection (r : ℝ) (hr : 0 < r) (k : Space3) :
      direction (r • k) = direction k := by
    simp only [direction, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, smul_smul]
    rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have hHom (i : ι) : FlightFrameHomogeneous d (b i) := by
    intro r hr k _
    dsimp only [b]
    rw [hScaleDirection r hr k, norm_smul, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg k), smul_smul]
  have hSum (w : ι → ℂ) {g : Space3 → ℂ} (hg : FlightFrameHomogeneous d g)
      (he : ∀ k, k ≠ 0 → g k = ∑ i, w i * B i k) (k : Space3) (hk : k ≠ 0) :
      g k = ∑ i, w i * b i k := by
    have hRestore : ‖k‖ • direction k = k := smul_inv_smul₀ (hNormNe k hk) k
    have hDir := hDirectionNe k hk
    calc
      g k = (‖k‖ ^ d : ℝ) • g (direction k) := by
        simpa only [hRestore] using hg ‖k‖ (norm_pos_iff.mpr hk) (direction k) hDir
      _ = _ := by
        rw [he (direction k) hDir, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [b, Complex.real_smul]
        ring
  refine ⟨ι, hι, p, c, b, hp, fun i => hPower.smul ((hB i).comp hDirection hDirectionNe),
    hHom, ?_, ?_⟩
  · intro t ht x
    exact hSum (fun i => (p i t x : ℂ)) (hF t ht x) (hSep t ht x)
  · exact hSum (fun i => (c i : ℂ)) ha hFlat

theorem flight_frame_window_jet (a : Space3 → ℂ) (j : ℕ) (v : Fin j → Axis) {k : Space3}
    (hk : ‖k‖ ∈ Ioo (1/4:ℝ) 4) :
    flightFrameMomentumJet (flightFrameWindow * a) j v k = flightFrameMomentumJet a j v k := by
  obtain ⟨_, _, _, _, hOne, _⟩ := flight_frame_window
  have hOpen : IsOpen ((fun q : Space3 => ‖q‖) ⁻¹' Ioo (1/4 : ℝ) 4) :=
    isOpen_Ioo.preimage continuous_norm
  have hNear : flightFrameWindow * a =ᶠ[nhds k] a := by
    filter_upwards [hOpen.mem_nhds hk] with q hq
    change ‖q‖ ∈ Ioo (1/4 : ℝ) 4 at hq
    rw [Pi.mul_apply, hOne q ⟨hq.1.le, hq.2.le⟩, one_mul]
  unfold flightFrameMomentumJet
  rw [(hNear.iteratedFDeriv ℝ j).eq_of_nhds]

end QG.Scalar.Fields
