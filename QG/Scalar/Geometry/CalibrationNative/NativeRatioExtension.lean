import QG.Scalar.Geometry.CalibrationNative.NativeRadialRatio
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compact coefficient neighbourhood gives one smooth extension for the
whole active germ of the prescribed translated integral. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.NativeRatioExtension
open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativePlaneLocality NativeStageDifferentiation NativeProbeRegularity
open NativeAperture NativeRadialRatio

open private affine_pair_translate_contDiff from QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity

variable {s : Schedule} {j : ℕ}

def coefficients (S : Stage s j) (z : Amp) : Coeff S :=
  S.mesh.mulVec fun i => pairAmp (S.modes.b i) z

theorem coefficients_project (S : Stage s j) (z : Amp) :
    amplitude S (coefficients S z) = S.project z := rfl

theorem nativeCoefficients_contDiff (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) (k : ℕ) :
    ContDiff ℝ k (fun p : (Fin n → ℝ) × Space3 =>
      coefficients S (DS.translate p.2 (nativePlane R j y v p.1))) := by
  apply contDiff_pi.mpr
  intro l
  simp only [coefficients, Matrix.mulVec, dotProduct, nativePlane_eq_affine]
  refine ContDiff.sum fun i _ => contDiff_const.mul ?_
  have hBand (x : Space3) (hx : 2*s.band j < ‖x‖) : S.modes.b i x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => (not_le_of_gt hx) ?_
    exact S.modesBand i h
  exact affine_pair_translate_contDiff (S.modes.valid i) (amplitude_native hR j hy)
    hBand (fun i => amplitude_native_direction hR j (hv i).1) k

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact agreement on the compact set, with a smooth ambient extension. -/
theorem smooth_extension_of_compact {K : Set E} (hK : IsCompact K) {f : E → ℝ} (k : ℕ)
    (hf : ∀ p ∈ K, ContDiffAt ℝ k f p) :
    ∃ F : E → ℝ, ContDiff ℝ k F ∧ EqOn F f K := by
  let U := {p | ContDiffAt ℝ k f p}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr
    (fun p hp => (show ContDiffAt ℝ k f p from hp).eventually (by simp))
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    (mem_nhdsSet_iff_forall.mpr fun p hp => hU.mem_nhds (hf p hp))
  obtain ⟨b, hb, _, hbS, hbK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (k : ℕ∞)) hVo hK.isClosed hKV
  refine ⟨fun p => b p * f p, contDiff_iff_contDiffAt.mpr fun p => ?_, fun p hp => ?_⟩
  · by_cases h : p ∈ U
    · exact hb.contDiffAt.mul h
    · have hOff : (closure V)ᶜ ∈ 𝓝 p :=
        isClosed_closure.isOpen_compl.mem_nhds (fun hp => h (hVU hp))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hOff] with q hq
      have hz : b q = 0 := by
        classical
        by_contra hn
        exact hq (subset_closure (hbS ▸ (show q ∈ Function.support b from hn)))
      simp [hz]
  · change b p * f p = f p
    rw [(hbK p).1 hp, one_mul]

end Extension

/-- A small closed parameter ball and the active translated mesh outputs.
Its closure includes any limits at the projected aperture edge. -/
def activeCoefficients (S : Stage s j) {R : ℝ} (y : Amp) {n : ℕ} (v : Fin n → Amp)
    (d : ℝ) : Set (Coeff S) :=
  {c | ∃ p ∈ closedBall (0 : Fin n → ℝ) d, ∃ a : Space3,
    S.edge < projectedPower S (nativePlane R j y v) (p, a) ∧
    c = coefficients S (DS.translate a (nativePlane R j y v p))}

theorem activeCoefficients_compactClosure (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) :
    ∃ d > (0 : ℝ), IsCompact (closure (activeCoefficients S (R := R) y v d)) := by
  have hZ := nativePlane_amplitude hR j hy (fun i => (hv i).1) 0
  obtain ⟨δ, hδ, H, hB⟩ := stage_active_projected_bounded_near S hZ
  obtain ⟨d₀, hd₀, hBall⟩ := eventually_nhds_iff_ball.mp
    (nativePlane_scalar_L2_germ hR j hy hv δ hδ)
  let d := d₀ / 2
  refine ⟨d, half_pos hd₀, ?_⟩
  let C (p : (Fin n → ℝ) × Space3) :=
    coefficients S (DS.translate p.2 (nativePlane R j y v p.1))
  let L := C '' (closedBall (0 : Fin n → ℝ) d ×ˢ closedBall (0 : Space3) H)
  have hL : IsCompact L := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (nativeCoefficients_contDiff S hR hy hv 0).continuous
  refine hL.of_isClosed_subset isClosed_closure (closure_minimal ?_ hL.isClosed)
  rintro c ⟨p, hp, a, ha, rfl⟩
  have hp' := hBall p (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (half_lt_self hd₀)))
  exact ⟨(p, a), ⟨hp, hB _ hp'.1 hp'.2 a ha⟩, rfl⟩

/-- The valid stage's positive aperture margin persists to every limit
of active coefficients, by continuity of the exact normalizer. -/
theorem aperture_floor_of_activeTube (S : Stage s j) {R : ℝ} {y : Amp} {n : ℕ}
    {v : Fin n → Amp} {d : ℝ} (hValid : S.valid)
    (hTube : ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a,
      S.edge < projectedPower S (nativePlane R j y v) (p, a) →
        S.project (DS.translate a (nativePlane R j y v p)) ∈ S.tube) :
    ∃ lower > (0 : ℝ), ∀ c ∈ closure (activeCoefficients S (R := R) y v d),
      lower ≤ aperture S c := by
  obtain ⟨_, lower, hlower, _, _, hLaw⟩ := hValid
  refine ⟨lower, hlower, fun c hc => ?_⟩
  apply closure_minimal _ ((isClosed_Ici (a := lower)).preimage (aperture_contDiff S 0).1.continuous) hc
  rintro _ ⟨p, hp, a, ha, rfl⟩
  exact (hLaw _ (hTube p hp a ha)).2.2.2.1

/-- One extension on the compact active coefficient closure suffices
for differentiating the original fitted integral on the native germ. -/
theorem fitted_contDiffAt_of_ratio (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i))
    (hValid : S.valid) (k : ℕ) {d : ℝ} (hd : 0 < d)
    (hCompact : IsCompact (closure (activeCoefficients S (R := R) y v d)))
    (hTube : ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a,
      S.edge < projectedPower S (nativePlane R j y v) (p, a) →
        S.project (DS.translate a (nativePlane R j y v p)) ∈ S.tube)
    (hRatio : ∀ c ∈ closure (activeCoefficients S (R := R) y v d), ContDiffAt ℝ k (ratio S) c) :
    ContDiffAt ℝ k (fun p => S.fitted (nativePlane R j y v p)) 0 := by
  obtain ⟨F, hF, hFEq⟩ := smooth_extension_of_compact hCompact k hRatio
  let C (p : (Fin n → ℝ) × Space3) := coefficients S (DS.translate p.2 (nativePlane R j y v p.1))
  apply nativePlane_fitted_contDiffAt S hR hy hv hValid (ρ := F ∘ C) _ k
    (hF.comp (nativeCoefficients_contDiff S hR hy hv k))
  filter_upwards [closedBall_mem_nhds (0 : Fin n → ℝ) hd] with p hBall
  intro a ha
  refine ⟨hTube p hBall a ha, ?_⟩
  have hc : C (p, a) ∈ closure (activeCoefficients S (R := R) y v d) :=
    subset_closure ⟨p, hBall, a, ha, rfl⟩
  exact hFEq hc

/-- The exact selected radial traces and the aperture floor give a
smooth extension that recovers the canonical fitted fraction. -/
theorem fitted_contDiffAt_of_radialRatio (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i))
    (hValid : S.valid) (k : ℕ) {d : ℝ} (hd : 0 < d)
    (hCompact : IsCompact (closure (activeCoefficients S (R := R) y v d)))
    (hTube : ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a,
      S.edge < projectedPower S (nativePlane R j y v) (p, a) →
        S.project (DS.translate a (nativePlane R j y v p)) ∈ S.tube)
    (hChart : ∀ c ∈ closure (activeCoefficients S (R := R) y v d),
      (∀ᶠ b in 𝓝 c, regularSolve (datum S b) (S.solve (datum S b)) (conformalTrace S b) ∧
        0 < adm S b) ∧
      ContDiffAt ℝ (↑k + 2) (adm S) c ∧
      ContDiffAt ℝ (↑k + 2) (Function.uncurry (conformalTrace S)) (c, radius S c) ∧
      ContDiffAt ℝ (↑k + 1) (curvatureTrace S) (c, radius S c)) :
    ContDiffAt ℝ k (fun p => S.fitted (nativePlane R j y v p)) 0 := by
  obtain ⟨lower, hLower, hD⟩ := aperture_floor_of_activeTube S hValid hTube
  apply fitted_contDiffAt_of_ratio S hR hy hv hValid k hd hCompact hTube
  intro c hc
  obtain ⟨hSolve, hM, hψ, hK⟩ := hChart c hc
  exact (ratio_contDiffAt_and_norm_le S c k (hLower.trans_le (hD c hc)) hSolve hM hψ hK).1.of_le (by simp)

end QG.Scalar.Geometry.NativeRatioExtension
