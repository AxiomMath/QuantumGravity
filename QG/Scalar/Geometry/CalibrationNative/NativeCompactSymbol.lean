import QG.Scalar.Geometry.CalibrationNative.NativeRatioExtension
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Compact finite-order symbols for the exact translated native reading. -/

noncomputable section
open Filter Metric Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.NativeRatioExtension
open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativeAperture NativeRadialRatio NativeStageDifferentiation NativePlaneLocality
open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture

/-- An extension that agrees on the compact coefficient set and has
compact support in the same finite-dimensional coefficient plane. -/
theorem compact_extension_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {f : E → ℝ} (k : ℕ)
    (hf : ∀ p ∈ K, ContDiffAt ℝ k f p) :
    ∃ F : E → ℝ, ContDiff ℝ k F ∧ HasCompactSupport F ∧ EqOn F f K := by
  obtain ⟨F, hF, hEq⟩ := smooth_extension_of_compact hK k hf
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨b, hb, _, hSupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (k : ℕ∞)) isOpen_ball hK.isClosed hR
  have hCompact : HasCompactSupport b := by
    change IsCompact (closure (Function.support b))
    exact (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
      (closure_minimal (hSupport.le.trans ball_subset_closedBall) isClosed_closedBall)
  refine ⟨b * F, hb.mul hF, hCompact.mul_right, fun p hp => ?_⟩
  change b p * F p = f p
  rw [(hOne p).1 hp, one_mul, hEq hp]

/-- The extension is applied to the area fraction divided by the
exact aperture. The original cutoff on projected annular power is retained. -/
theorem exists_compact_localSymbol (S : Stage s j) (hValid : S.valid)
    {K : Set (Coeff S)} (hK : IsCompact K) (k : ℕ)
    (hRatio : ∀ p ∈ K, ContDiffAt ℝ k (ratio S) p)
    (hTube : ∀ p ∈ K, S.edge < probePower S.probe (amplitude S p) → amplitude S p ∈ S.tube) :
    ∃ B : Coeff S → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ p ∈ K, B p = S.localSymbol (amplitude S p)) ∧
      (∀ p, probePower S.probe (amplitude S p) ≤ S.edge → B p = 0) ∧
      ∀ m ≤ k, ∃ D : ℝ, ∀ p, ‖iteratedFDeriv ℝ m B p‖ ≤ D := by
  obtain ⟨ρ, hρ, hCompact, hEq⟩ := compact_extension_of_compact hK k hRatio
  let P (p : Coeff S) := probePower S.probe (amplitude S p)
  let B (p : Coeff S) := S.cutoff (P p) / (P p)^2 * ρ p
  have hP : ContDiff ℝ k P := by
    have hPair (i : Fin S.count) (p : Coeff S) :
        pairAmp (S.probe i) (scalar (amplitude S p)) =
          ∑ l, p l * pairAmp (S.probe i) (S.modes.b l) := by
      rw [pair_scalar (S.probes i).2, NativeAperture.amplitude,
        DifferenceProof.pairSumRight _ (fun l _ => amplitude_smul _ (S.modes.valid l)) (S.probes i).1.1]
      simp only [pair_smul_right]
    unfold P probePower
    simp_rw [hPair]
    exact ContDiff.sum fun i _ => ContDiff.norm_sq ℂ
      (ContDiff.sum fun l _ => (contDiff_apply ℝ ℂ l).mul contDiff_const)
  have hB : ContDiff ℝ k B :=
    ((cutoff_div_sq_contDiff S k).comp hP).mul hρ
  have hBC : HasCompactSupport B := hCompact.mul_left
  have hZero (p : Coeff S) (hp : P p ≤ S.edge) : B p = 0 := by
    change S.cutoff (P p) / (P p)^2 * ρ p = 0
    rw [S.cutoffStep.2.2.2.1 (P p) hp, zero_div, zero_mul]
  refine ⟨B, hB, hBC, ?_, hZero, ?_⟩
  · intro p hp
    by_cases ha : S.edge < P p
    · obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
      have hh := (hLaw _ (hTube p hp ha)).2.2.2.2.2.2.2.2
      change S.localSymbol (amplitude S p) = S.cutoff (P p) / (P p)^2 * ratio S p at hh
      change S.cutoff (P p) / (P p)^2 * ρ p = _
      rw [hEq hp, hh]
    · rw [hZero p (le_of_not_gt ha), hValid.1 _ (le_of_not_gt ha)]
  · intro m hm
    exact (hB.continuous_iteratedFDeriv (by exact_mod_cast hm)).bounded_above_of_compact_support
      (hBC.iteratedFDeriv m)

/-- A single compact coefficient symbol gives the original fitted
reading on the whole native perturbation germ. The equality includes
every spatial translation and every point on the cutoff edge. -/
theorem exists_native_compactSymbol (S : Stage s j) (hValid : S.valid)
    {R : ℝ} {y : Amp} {n : ℕ} {v : Fin n → Amp} {d : ℝ} (hd : 0 < d) (k : ℕ)
    (hCompact : IsCompact (closure (activeCoefficients S (R := R) y v d)))
    (hChart : ∀ c ∈ closure (activeCoefficients S (R := R) y v d),
      ContDiffAt ℝ k (ratio S) c)
    (hClosureTube : ∀ c ∈ closure (activeCoefficients S (R := R) y v d),
      S.edge < probePower S.probe (amplitude S c) → amplitude S c ∈ S.tube) :
    ∃ B : Coeff S → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ m ≤ k, ∃ D : ℝ, ∀ c, ‖iteratedFDeriv ℝ m B c‖ ≤ D) ∧
      ∀ᶠ p : Fin n → ℝ in 𝓝 0,
        S.fitted (nativePlane R j y v p) =
          ∫ a : Space3, outerPower S (nativePlane R j y v) (p, a)^2 *
            B (coefficients S (DS.translate a (nativePlane R j y v p))) := by
  obtain ⟨B, hB, hBC, hAgree, hZero, hBound⟩ :=
    exists_compact_localSymbol S hValid hCompact k hChart hClosureTube
  refine ⟨B, hB, hBC, hBound, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : Fin n → ℝ) hd] with p hp
  unfold Stage.fitted
  apply integral_congr_ae
  exact .of_forall fun a => by
    let c := coefficients S (DS.translate a (nativePlane R j y v p))
    change _ * S.localSymbol (amplitude S c) = _ * B c
    congr 1
    by_cases h : S.edge < projectedPower S (nativePlane R j y v) (p, a)
    · exact (hAgree c (subset_closure ⟨p, hp, a, h, rfl⟩)).symm
    · have he : probePower S.probe (amplitude S c) ≤ S.edge := le_of_not_gt h
      rw [hValid.1 _ he, hZero c he]

end QG.Scalar.Geometry.NativeRatioExtension
