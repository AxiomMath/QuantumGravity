import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarRegistered
import QG.Scalar.Fields.Energy.Traces.RegularEnergyActiveCoordinates
import Mathlib.Topology.MetricSpace.Thickening

/-! Exact high-band projection and a uniform aperture germ for the integral. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativeAntiWickCoherent
  NativeAperture NativeMeshInputSymbol
open private nativeCollarPower_eq from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarExtension
open ScalarModel.BH (Schedule)

/-- The original `P⁺` on native amplitudes, the upper momentum cutoff. -/
def registeredTrace_highBand (b : ℝ) (z : Amp) : Amp :=
  {k : Space3 | ‖k‖ ≤ b ^ 2}.indicator z

/-- `P⁺` preserves every projected energy label, before or after spatial
translation. The exterior probes in the translated integral still use `P⁺z`. -/
theorem registeredTrace_highBand_projectedLabel {s : Schedule} {j : ℕ} (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (hb : 2 ≤ s.band j) (z : Amp) (y : Space3) :
    nativeCollarProjectedLabel S (DS.translate y (registeredTrace_highBand (s.band j) z)) =
      nativeCollarProjectedLabel S (DS.translate y z) := by
  have hb' : 2 * s.band j ≤ s.band j ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ s.band j by linarith) (sub_nonneg.mpr hb)]
  have hSupport (k : Space3) (hk : ¬‖k‖ ≤ (s.band j) ^ 2) (i : Fin S.modes.d) :
      S.modes.b i k = 0 := by
    have hMode : ∀ (M : DS.Modes), M = (nativeRadialMeshSpeciesCoordinates s j).modes →
        ∀ l : Fin M.d, M.b l k = 0 := by
      intro M hM
      subst M
      intro l
      apply Function.notMem_support.mp
      intro h
      exact hk ((nativeRadialMeshSpeciesCoordinates_band s j l (subset_closure h)).trans hb')
    exact hMode _ hModes i
  have hLabel : label S.modes (DS.translate y (registeredTrace_highBand (s.band j) z)) =
      label S.modes (DS.translate y z) := by
    ext i
    change pairAmp (S.modes.b i) (DS.translate y (registeredTrace_highBand (s.band j) z)) =
      pairAmp (S.modes.b i) (DS.translate y z)
    unfold pairAmp
    refine integral_congr_ae (.of_forall fun k => ?_)
    by_cases hk : ‖k‖ ≤ (s.band j) ^ 2
    · have hK : k ∈ {ξ : Space3 | ‖ξ‖ ≤ (s.band j) ^ 2} := hk
      simp only [DS.translate, Pi.smul_apply, registeredTrace_highBand, indicator_of_mem hK]
    · simp only [hSupport k hk i, Pi.zero_apply, map_zero, zero_mul]
  simp only [nativeCollarProjectedLabel, hLabel]

variable {Y E S₀ : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]

/-- Compactness makes the quotient germs on the entire spatial strip
uniform. A strict projected probe margin keeps every exterior label
inactive during the same energy perturbation. -/
theorem registeredTrace_uniform_germ (Q : Y → E →L[ℝ] S₀) (z : E) {K edge : ℝ}
    (hQ : ∀ y, ‖Q y‖ ≤ K) {T : Set Y} (hT : IsCompact T)
    (hCont : ContinuousOn (fun y => Q y z) T)
    (power B literal : S₀ → ℝ) (hPower : Continuous power) (hEdge : 0 < edge)
    (hExt : ∀ y ∉ T, power (Q y z) ≤ edge / 2)
    (hB₀ : ∀ p, power p ≤ edge → B p = 0)
    (hL₀ : ∀ p, power p ≤ edge → literal p = 0)
    (hIn : ∀ y ∈ T, B =ᶠ[𝓝 (Q y z)] literal) :
    ∀ᶠ w in 𝓝 z, ∀ y, B (Q y w) = literal (Q y w) := by
  let K₀ := max 1 K
  have hK₀ : 0 < K₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hMap (y : Y) (w : E) : ‖Q y w‖ ≤ K₀ * ‖w‖ :=
    ((Q y).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hQ y).trans (le_max_right _ _)) (norm_nonneg w))
  let G := {p : S₀ | B p = literal p}
  have hSub : (fun y => Q y z) '' T ⊆ interior G := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hIn y hy)
  obtain ⟨ρ, hρ, hG⟩ := (hT.image_of_continuousOn hCont).exists_thickening_subset_open
    isOpen_interior hSub
  let R := K₀ * (‖z‖ + 1)
  have hUnif := (isCompact_closedBall (0 : S₀) R).uniformContinuousOn_of_continuous hPower.continuousOn
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp hUnif (edge / 2) (by positivity)
  let r := min 1 (min ρ δ / K₀)
  have hr : 0 < r := lt_min zero_lt_one (div_pos (lt_min hρ hδ) hK₀)
  filter_upwards [ball_mem_nhds z hr] with w hw y
  have hw' : ‖w - z‖ < r := by simpa only [mem_ball, dist_eq_norm] using hw
  have hD : dist (Q y w) (Q y z) < min ρ δ := by
    rw [dist_eq_norm, ← map_sub]
    apply (hMap y (w - z)).trans_lt
    rw [mul_comm, ← lt_div_iff₀ hK₀]
    exact hw'.trans_le (min_le_right _ _)
  by_cases hy : y ∈ T
  · apply interior_subset (hG _)
    exact mem_thickening_iff.mpr ⟨Q y z, ⟨y, hy, rfl⟩, hD.trans_le (min_le_left _ _)⟩
  · have hwR : Q y w ∈ closedBall 0 R := by
      rw [mem_closedBall_zero_iff]
      refine (hMap y w).trans (mul_le_mul_of_nonneg_left ?_ hK₀.le)
      have h₁ : ‖w - z‖ ≤ 1 := hw'.le.trans (min_le_left _ _)
      calc
        ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + 1 := by linarith
    have hzR : Q y z ∈ closedBall 0 R := by
      rw [mem_closedBall_zero_iff]
      exact (hMap y z).trans (mul_le_mul_of_nonneg_left (by linarith) hK₀.le)
    have hp := hU _ hwR _ hzR (hD.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hp
    have hEdge' : power (Q y w) ≤ edge := by linarith only [hp.2, hExt y hy]
    exact (hB₀ _ hEdge').trans (hL₀ _ hEdge').symm

omit [TopologicalSpace Y] [FiniteDimensional ℝ S₀] in
/-- The uniform projected germ passes through the original spatial
integration with the uncompressed exterior factors. -/
theorem registeredTrace_integral_germ [MeasurableSpace Y] {μ : Measure Y}
    (Q : Y → E →L[ℝ] S₀) (z : E) (a : E → Y → ℝ) (B literal : S₀ → ℝ)
    (h : ∀ᶠ w in 𝓝 z, ∀ y, B (Q y w) = literal (Q y w)) :
    (fun w => ∫ y, a w y ^ 2 * B (Q y w) ∂μ) =ᶠ[𝓝 z]
      fun w => ∫ y, a w y ^ 2 * literal (Q y w) ∂μ := by
  filter_upwards [h] with w hw
  apply integral_congr_ae
  exact .of_forall fun y => congrArg (a w y ^ 2 * ·) (hw y)

/-- Consume the installed strip germs and exterior margin at the actual
high-band base point, keeping the exterior translated probe factors. -/
theorem registeredTrace_native_integral_germ {s : Schedule} {j : ℕ} (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (hb : 2 ≤ s.band j) (B : NativeCollarEnergySpace S → ℝ) (F : Amp → ℝ)
    (w₀ : Amp) (z : E) (rep : E → Amp)
    (hRep : rep z = registeredTrace_highBand (s.band j) w₀)
    (Q : Space3 → E →L[ℝ] NativeCollarEnergySpace S)
    (hQEq : ∀ w y, Q y w = nativeCollarProjectedLabel S (DS.translate y (rep w)))
    {K : ℝ} (hQ : ∀ y, ‖Q y‖ ≤ K) (hCont : Continuous (fun y => Q y z))
    (hB₀ : ∀ p, nativeCollarPower S p ≤ S.edge → B p = 0)
    (hIn : ∀ y ∈ closedBall (0 : Space3) (s.band j),
      B =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y w₀))] nativeCollarLiteralQuotient S F)
    (hExt : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      probePower S.probe (S.project (DS.translate y w₀)) ≤ S.edge / 2) :
    (fun w => ∫ y : Space3, (regularEnergyProbePower S.probe (DS.translate y (rep w))) ^ 2 *
      B (Q y w)) =ᶠ[𝓝 z]
    fun w => ∫ y : Space3, (regularEnergyProbePower S.probe (DS.translate y (rep w))) ^ 2 *
      regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S) (S.project (DS.translate y (rep w))) := by
  have hBase (y : Space3) : Q y z = nativeCollarProjectedLabel S (DS.translate y w₀) := by
    rw [hQEq, hRep, registeredTrace_highBand_projectedLabel S hModes hb]
  have hDec (w : Amp) : amplitude S (nativeCollarDecode S (nativeCollarProjectedLabel S w)) = S.project w := by
    have hDecode : nativeCollarDecode S (nativeCollarProjectedLabel S w) =
        projectCoefficients S (label S.modes w) := (nativeCollarEnergyCoordinates S).symm_apply_apply _
    rw [hDecode]
    rfl
  have hPower : Continuous (nativeCollarPower S) := by
    rw [show nativeCollarPower S = fun q => ∑ i, ‖nativeCollarProbeRead S 0 q i‖ ^ 2 from
      funext (nativeCollarPower_eq S)]
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp (nativeCollarProbeRead S 0).continuous).norm).pow 2
  have hLitZero (p : NativeCollarEnergySpace S) (hp : nativeCollarPower S p ≤ S.edge) :
      nativeCollarLiteralQuotient S F p = 0 := by
    have hcut := S.cutoffStep.2.2.2.1 _ hp
    unfold nativeCollarLiteralQuotient regularEnergyLocalQuotient
    rw [regularEnergyProbePower_eq_stage]
    change S.cutoff (nativeCollarPower S p) / _ * _ = 0
    rw [hcut, zero_div, zero_mul]
  have h := registeredTrace_uniform_germ Q z hQ (isCompact_closedBall (0 : Space3) (s.band j))
    hCont.continuousOn (nativeCollarPower S) B (nativeCollarLiteralQuotient S F) hPower S.edgePositive
    (fun y hy => by rw [hBase, nativeCollarPower, hDec]; exact hExt y hy) hB₀ hLitZero
    (fun y hy => by rw [hBase]; exact hIn y hy)
  have he := registeredTrace_integral_germ (μ := (volume : Measure Space3)) Q z
    (fun w y => regularEnergyProbePower S.probe (DS.translate y (rep w))) B (nativeCollarLiteralQuotient S F) h
  simpa only [hQEq, nativeCollarLiteralQuotient, hDec] using he

end QG.Scalar.Fields
