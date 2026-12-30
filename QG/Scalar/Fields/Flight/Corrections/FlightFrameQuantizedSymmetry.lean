import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientMoments
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Mat" => Matrix Component Component ℂ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Time" => E × ℝ
attribute [local instance] flightFrameTopology

theorem FlightFrameQuantizedMatrix.symmetry {I : Set (Time)}
    {n : ℕ} {F : Time → Space3 → Space3 → Mat} {g : E → ℝ → Factor}
    (h : FlightFrameQuantizedMatrix I I n F g) (hI : IsOpen I) (hn : 1 ≤ n)
    {θ : E} {t : ℝ} (ht : (θ,t) ∈ I) :
    let d := (deriv (fun s => (g θ s).1) t,deriv (fun s => (g θ s).2) t)
    ∀ q ∈ ({g θ t,d} : Set (Factor)),
      (∀ u v, (⟪u,flightFramePart q v⟫_ℂ).im = (⟪v,flightFramePart q u⟫_ℂ).im) ∧
      (∀ u, flightFramePart q (Complex.I • u) = -Complex.I • flightFramePart q u) := by
  intro d
  classical
  let : NormedSpace ℝ (FrameOp) := inferInstance
  let : NormedSpace ℝ (Factor) := inferInstance
  let : Module ℝ (FrameOp) := inferInstance
  let : Module ℝ (Factor) := inferInstance
  obtain ⟨ι, hι, i, j, p, a, q, hp, ha, _, hRead⟩ := h
  let z : Time := (θ,t)
  let v : Time := (0,1)
  let K : Set (Time) := {z}
  have hzK : z ∈ K := mem_singleton z
  have hK : IsCompact K := isCompact_singleton
  have hKI : K ⊆ I := singleton_subset_iff.mpr ht
  obtain ⟨hValue, hSlope, _, hEntry, _⟩ := hRead θ t ht
  have hUnique {i' j' : Component} {a' : Space3 → ℂ} {p' : Time → Function3}
      (hp' : FlightFrameCoefficient I p') {Q R : Factor}
      (hQ : FlightFrameQuantized i' j' a' (p' z) Q)
      (hR : FlightFrameQuantized i' j' a' (p' z) R) : Q = R := by
    obtain ⟨_, _, hMom⟩ := hp'.moments hI hK hKI 0
    obtain ⟨e, he, hi, hSpec, _⟩ := hMom z hzK
    obtain ⟨hQ₁, hQ₂⟩ := hQ e he hi hSpec
    obtain ⟨hR₁, hR₂⟩ := hR e he hi hSpec
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro w <;>
      apply Subtype.ext <;> apply frameRep_ext
    · filter_upwards [hQ₁ w, hR₁ w] with k hq hr using hq.trans hr.symm
    · filter_upwards [hQ₂ w, hR₂ w] with k hq hr using hq.trans hr.symm
  have hSphere : Metric.sphere (0 : Space3) 1 ⊆ {0}ᶜ := by
    intro k hk hzero
    have hk0 : k = 0 := hzero
    simpa [hk0] using mem_sphere_zero_iff_norm.mp hk
  have hAngular (r : ι) := flight_frame_angular_high ((ha r).continuousOn.mono hSphere) hn
    (b := 0) le_rfl
  choose M hM hMul using fun r => (hAngular r).2.1
  choose W _ R _ hQuant hShift using fun r =>
    (hp r).quantize hI hK hKI v (i r) (j r) le_rfl (hM r) (hAngular r).1 (hMul r)
  have hEach (r : ι) : FlightFrameShift 0 (W r) (q r z) ∧
      FlightFrameShift 0 (W r) (fderiv ℝ (q r) z v) := by
    have hq := hEntry r
    have hR := hQuant r z ht
    have hVal : q r z = R r z := hUnique (hp r) hq.1 hR.1
    have hDeriv : fderiv ℝ (q r) z v = fderiv ℝ (R r) z v :=
      hUnique ((hp r).parameter hI v) hq.2 hR.2
    rw [hVal, hDeriv]
    exact hShift r z hzK
  intro Q hQ
  have hBound : FlightFrameShift 0 (∑ r, W r) Q := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
    rcases hQ with rfl | rfl
    · rw [hValue]
      exact FlightFrameShift.sum Finset.univ fun r _ => (hEach r).1
    · rw [show d = ∑ r, fderiv ℝ (q r) z v from hSlope]
      exact FlightFrameShift.sum Finset.univ fun r _ => (hEach r).2
  obtain ⟨hAdj, hLeft, hRight, _⟩ := hBound.1
  obtain ⟨C, hC, hSym, hAnti, _, _⟩ := flight_frame_correction Q.1 Q.2 hAdj hLeft hRight
  rw [show flightFramePart Q = C from ContinuousLinearMap.ext fun w => (hC w).symm]
  exact ⟨hSym, hAnti⟩

end QG.Scalar.Fields
