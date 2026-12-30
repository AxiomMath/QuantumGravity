import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout

/-! Uniform physical multiplier prices for the actual undivided carrier
rows. The spatial price includes the unprojected entrance defect. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 2500
set_option maxHeartbeats 800000

open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-- One near-flat constant prices every actual coefficient derivative in
the undivided energy. It is uniform in phase, point, cutoff, carrier and
time. The lifted spatial derivatives use the compatible cut gradient
and the discarded entrance gradient; the temporal derivative uses the
cut velocity. -/
theorem exists_reached_cylinderUndividedCoefficient_physical_prices (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ)
        (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ)
        (v₀ : Axis → ReducedComponent → CylinderL2) (V : ℝ) (G Δ : Axis → ℝ),
        let z τ θ x := reachedConfigurationReadout s n Q θ x a (u τ)
        let A τ := configurationSources s n a (u τ)
        (∀ θ x, ‖z t θ x‖ < δ) →
        (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
        (∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞) →
        (∀ j, HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0,j))) t) →
        (∀ i j, u t (.inr (i.succ,j)) = cylinderCut n (v₀ i j) +
          cylinderCutDerivative Q n i (u t (.inl j))) →
        (∀ᶠ τ in 𝓝 t, (u τ).FourierReal ∧ P.Fits s (A τ) ∧ M.Fits s (A τ) ∧
          (∀ θ x k, z τ θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
          (∀ θ x, z τ θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius)) →
        (∀ j θ x, ‖(cylinderCutReadout n Q θ x (u t (.inr (0,j)))).re‖ ≤ V) →
        (∀ i j θ x, ‖(cylinderCutReadout n Q θ x (u t (.inr (i.succ,j)))).re‖ ≤ G i) →
        (∀ i j θ x, ‖(evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
          (cylinderCutReadout n Q θ x (v₀ i j)).re‖ ≤ Δ i) →
        (∀ k θ x, ∃ d : ℝ, HasDerivAt (fun τ =>
          (cylinderL1Readout Q θ x (cylinderUndividedCoefficient P M s (A τ) k)).re) d t ∧
          ‖d‖ ≤ K * V) ∧
        (∀ i k θ x, ∃ d : ℝ, HasLineDerivAt ℝ (fun y =>
          (cylinderL1Readout Q θ y (cylinderUndividedCoefficient P M s (A t) k)).re)
          d x (axis i) ∧ ‖d‖ ≤ K * (G i + Δ i)) := by
  classical
  choose δk Kk hδk hKk hRead using exists_hasDerivAt_cylinderUndividedCoefficient_readout_bound c
  have hNear : ∀ᶠ z : ReducedComponent → ℝ in 𝓝 0, ∀ k, ‖z‖ < δk k := by
    apply eventually_all.mpr
    intro k
    have h : ‖(0 : ReducedComponent → ℝ)‖ < δk k := by simpa only [norm_zero] using hδk k
    exact continuous_norm.continuousAt.eventually (gt_mem_nhds h)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let K := ∑ k, Kk k
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => hKk k
  have hKle (k : Option ReducedCoefficient) : Kk k ≤ K :=
    Finset.single_le_sum (f := Kk) (fun b _ => hKk b) (Finset.mem_univ k)
  refine ⟨δ,K,hδ,hK,?_⟩
  intro P M s n Q a u t v₀ V G Δ z A hz ha hMoment hTime hSpace hChart hV hG hΔ
  have hSmall (k : Option ReducedCoefficient) (θ : ℝ) (x : Space3) : ‖z t θ x‖ < δk k :=
    hBall (by simpa only [mem_ball,dist_zero_right] using hz θ x) k
  have hReal {τ : ℝ} (hu : (u τ).FourierReal) (θ : ℝ) (x : Space3) (j : ReducedComponent) :
      evalMode Q (sourceDensity s (A τ j)) θ x = (z τ θ x j : ℂ) :=
    evalMode_eq_ofReal_re (modeConjugateSymmetric_configurationSources s n a ha (u τ) hu j) θ x
  constructor
  · intro k θ x
    let v j := (cylinderCutReadout n Q θ x (u t (.inr (0,j)))).re
    have hd := hasDerivAt_reachedConfigurationReadout s n Q θ x a u t hTime
    have hFits : ∀ᶠ τ in 𝓝 t, P.Fits s (A τ) ∧ M.Fits s (A τ) ∧
        (∀ l, z τ θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius l)) ∧
        z τ θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧
        ∀ j, evalMode Q (sourceDensity s (A τ j)) θ x = (z τ θ x j : ℂ) :=
      hChart.mono fun τ ⟨hu,hP,hM,hR,hRM⟩ => ⟨hP,hM,hR θ x,hRM θ x,hReal hu θ x⟩
    obtain ⟨_,d,hD,hBound⟩ := hRead k P M s Q A (fun _ => θ) (fun _ => x)
      (fun τ => z τ θ x) t v (hSmall k θ x) hd hFits
    have hv : ‖v‖ ≤ V := (pi_norm_le_iff_of_nonempty v).2 fun j => hV j θ x
    exact ⟨d,hD,hBound.trans ((mul_le_mul_of_nonneg_left hv (hKk k)).trans
      (mul_le_mul_of_nonneg_right (hKle k) ((norm_nonneg _).trans hv)))⟩
  · intro i k θ x
    let line (r : ℝ) := x + r • axis i
    let v j := (cylinderCutReadout n Q θ x (u t (.inr (i.succ,j)))).re +
      ((evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
        (cylinderCutReadout n Q θ x (v₀ i j)).re)
    have hd : HasDerivAt (fun r => z t θ (line r)) v 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      exact hasLineDerivAt_reachedConfigurationReadout s n Q θ x a (u t) i j
        (v₀ i j) (hMoment j) (hSpace i j)
    have h0 : line 0 = x := by simp [line]
    have hSmall' : ‖z t θ (line 0)‖ < δk k := by rw [h0]; exact hSmall k θ x
    obtain ⟨hu,hP,hM,hR,hRM⟩ := hChart.self_of_nhds
    have hFits : ∀ᶠ r : ℝ in 𝓝 0, P.Fits s (A t) ∧ M.Fits s (A t) ∧
        (∀ l, z t θ (line r) ∈ eball (0 : ReducedComponent → ℝ) (P.radius l)) ∧
        z t θ (line r) ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧
        ∀ j, evalMode Q (sourceDensity s (A t j)) θ (line r) = (z t θ (line r) j : ℂ) :=
      Filter.Eventually.of_forall fun r => ⟨hP,hM,hR θ (line r),hRM θ (line r),hReal hu θ (line r)⟩
    obtain ⟨_,d,hD,hBound⟩ := hRead k P M s Q (fun _ => A t) (fun _ => θ) line
      (fun r => z t θ (line r)) 0 v hSmall' hd hFits
    have hv : ‖v‖ ≤ G i + Δ i := (pi_norm_le_iff_of_nonempty v).2 fun j =>
      (norm_add_le _ _).trans (add_le_add (hG i j θ x) (hΔ i j θ x))
    exact ⟨d,hD,hBound.trans ((mul_le_mul_of_nonneg_left hv (hKk k)).trans
      (mul_le_mul_of_nonneg_right (hKle k) ((norm_nonneg _).trans hv)))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
