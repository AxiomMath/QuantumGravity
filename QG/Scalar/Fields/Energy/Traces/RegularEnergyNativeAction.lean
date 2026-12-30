import QG.Scalar.Fields.Energy.Traces.RegularEnergyCompact
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNormalizationSmooth
import QG.Scalar.Geometry.MassVariation.MassRayPhaseAction
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! The compact native fit using the exact stationary canonical action
on a supplied strong mesh chart. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH.FractionSymbol QG.Canonical.BH.RegularFlow
  QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof

set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

/-- The prescribed tapered quadratic energy is smooth in the same finite
mesh. The weight includes the one-leg energy factor and the actual taper. -/
theorem regularEnergyWeightedFree_contDiff_mesh (P : DS.Modes)
    (M : Matrix (Fin P.d) (Fin P.d) ℂ) (w : Space3 → ℝ) (α : ℝ)
    (hw : ∀ i, Amplitude (weightedAmp (P.b i) w)) :
    ContDiff ℝ ∞ (regularEnergyMeshLocal P M (fun z => α * BH.e₀ (weightedAmp z w))) := by
  rw [regularEnergyMeshLocal_eq_comp]
  let M₀ := (regularEnergyMeshCoordinates P M).restrictScalars ℝ
  apply ContDiff.comp (g := fun z => α * BH.e₀ (weightedAmp (P.vector z) w)) _ M₀.contDiff
  let b (i : Fin P.d) := weightedAmp (P.b i) w
  let L (z : EuclideanSpace ℂ (Fin P.d)) := ∑ i, z i • ampLp (b i)
  have hL : ContDiff ℝ ∞ L := ContDiff.sum fun i _ =>
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin P.d => ℂ) i).restrictScalars ℝ).contDiff.smul contDiff_const
  have he (z : EuclideanSpace ℂ (Fin P.d)) : BH.e₀ (weightedAmp (P.vector z) w) = ‖L z‖ ^ 2 := by
    have hsum : weightedAmp (P.vector z) w = ∑ i, z i • b i := by
      funext k a
      simp only [weightedAmp, DS.Modes.vector, b, Pi.smul_apply, Finset.sum_apply,
        Complex.real_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hterm (i : Fin P.d) : Amplitude (z i • b i) := amplitude_smul _ (hw i)
    rw [BH.e₀, hsum, ← ampLp_norm (amplitudeSum _ (fun i _ => hterm i)),
      ampLp_sum _ _ hterm]
    exact congrArg (fun v : RealFrameAmbient => ‖v‖ ^ 2)
      (Finset.sum_congr rfl fun i _ => ampLp_smul (z i) (hw i))
  simp_rw [he]
  exact contDiff_const.mul (hL.norm_sq ℝ)

/-- Derive smoothness of the actual reduced energy on a completed
stationary chart. Stationarity supplies the finite action and pointwise
field regularity used by the canonical integral. -/
theorem regularEnergyAction_contDiffOn (c : Constants)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (y : X → Amp) (a : X → Aux) {U : Set X} {n : ℕ}
    (lift : X → Auxiliary 2)
    (hY : ContDiffOn ℝ n (fun z => coordinates 2 (y z)) U)
    (hLift : ContDiffOn ℝ n lift U)
    (hS : ∀ z ∈ U, SmoothEnergy (y z) ∧
      Energy.Stationary c (y z) 0 (a z) ∧ realizeAux (lift z) = a z)
    {lo hi : ℝ} (hlo : 0 < lo) (hband : lo ≤ hi)
    (hdet : ∀ z ∈ U, ∀ x, let d := (fieldValues c (coordinates 2 (y z), lift z) x).metric.det
      lo ≤ d ∧ d ≤ hi) :
    ContDiffOn ℝ n (fun z => Energy.action c (y z) 0 (a z)) U := by
  obtain ⟨G, hG, hEq⟩ := phaseAction_smooth_on_det_range c hlo hband n
  have hP : ContDiffOn ℝ n (fun z => (coordinates 2 (y z), lift z)) U := hY.prodMk hLift
  refine (hG.comp_contDiffOn hP).congr ?_
  intro z hz
  obtain ⟨hy, hs, ha⟩ := hS z hz
  have hs' : Energy.Stationary c (y z) 0 (realizeAux (lift z)) := ha.symm ▸ hs
  have h := hEq (y z) (lift z) hy (Energy.regularPoint_of_stationary hs' hy) hs'.defined (hdet z hz)
  exact (congrArg (Energy.action c (y z) 0) ha).symm.trans h.symm

/-- Choose a compact coherent symbol with the installed Gram mesh and the
actual stationary-action quotient. At every planted input covered by the
active agreement set, the spatial integral is the prescribed native fit.
The chart hypothesis refers to the selected solve itself. -/
theorem regularEnergyNativeAction_compact_exists {ι : Type*} [Fintype ι]
    (c : Constants) (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (prepare : Amp → Amp) (solve : Amp → Aux)
    (probe : ι → Amp) (hp : ∀ i, Amplitude (probe i))
    (χ : ℝ → ℝ) (E : Amp → ℝ)
    {K U : Set (EuclideanSpace ℂ (Fin P.d))} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    {n : ℕ} {e : ℝ} (he : 0 < e)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ)
    (hzero : ∀ a ≤ e, χ a = 0) (hnonneg : ∀ a, 0 ≤ χ a)
    (hReach : ∀ z ∈ K, ∃ y : Space3,
      χ (regularEnergyProbePower probe (DS.translate y (meshProject P M (P.vector z)))) ≠ 0)
    (hE : ContDiffOn ℝ n (regularEnergyMeshLocal P M E) U)
    (lift : EuclideanSpace ℂ (Fin P.d) → Auxiliary 2)
    (hY : ContDiffOn ℝ n (fun z => coordinates 2 (prepare (meshProject P M (P.vector z)))) U)
    (hLift : ContDiffOn ℝ n lift U)
    (hS : ∀ z ∈ U, let y := prepare (meshProject P M (P.vector z))
      SmoothEnergy y ∧ Energy.Stationary c y 0 (solve y) ∧ realizeAux (lift z) = solve y)
    {lo hi : ℝ} (hlo : 0 < lo) (hband : lo ≤ hi)
    (hdet : ∀ z ∈ U, ∀ x, let y := prepare (meshProject P M (P.vector z))
      let d := (fieldValues c (coordinates 2 y, lift z) x).metric.det
      lo ≤ d ∧ d ≤ hi) :
    let F (z : Amp) := Energy.action c (prepare z) 0 (solve (prepare z))
    let Q := regularEnergyLocalQuotient probe χ F E
    ∃ B : EuclideanSpace ℂ (Fin P.d) → ℝ,
      ContDiff ℝ n B ∧ HasCompactSupport B ∧ tsupport B ⊆ U ∧
      (∀ z, regularEnergyMeshLocal P M (regularEnergyProbePower probe) z ≤ e → B z = 0) ∧
      (∀ z ∈ K, B =ᶠ[𝓝 z] regularEnergyMeshLocal P M Q) ∧
      ∀ z : Amp, (∀ y : Space3,
        e < regularEnergyProbePower probe (meshProject P M (DS.translate y z)) →
        WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y z)) ∈ K) →
        E z + (∫ y : Space3, (regularEnergyProbePower probe (DS.translate y z)) ^ 2 *
          B (WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y z)))) =
          regularNativeEnergySymbol probe E Q (meshProject P M) z := by
  let F (z : Amp) := Energy.action c (prepare z) 0 (solve (prepare z))
  let D := regularEnergyMeshLocal P M (regularEnergyNormalization probe χ)
  let V := U ∩ D ⁻¹' Ioi 0
  let M₀ := (regularEnergyMeshCoordinates P M).restrictScalars ℝ
  have hF : ContDiffOn ℝ n (regularEnergyMeshLocal P M F) U :=
    regularEnergyAction_contDiffOn c (fun z => prepare (meshProject P M (P.vector z)))
      (fun z => solve (prepare (meshProject P M (P.vector z)))) lift hY hLift hS hlo hband hdet
  have hA : ContDiff ℝ n (regularEnergyMeshLocal P M (regularEnergyProbePower probe)) := by
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyProbePower_contDiff_modes P hp n).comp M₀.contDiff
  have hD : ContDiff ℝ n D := by
    change ContDiff ℝ n (regularEnergyMeshLocal P M (regularEnergyNormalization probe χ))
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyNormalization_contDiff_modes P hp hχ he hzero n).comp M₀.contDiff
  have hV : IsOpen V := hU.inter (isOpen_Ioi.preimage hD.continuous)
  have hKV : K ⊆ V := by
    intro z hz
    obtain ⟨y, hy⟩ := hReach z hz
    refine ⟨hKU hz, ?_⟩
    change 0 < D z
    show 0 < regularEnergyMeshLocal P M (regularEnergyNormalization probe χ) z
    rw [regularEnergyMeshLocal_eq_comp]
    apply regularEnergyNormalization_pos_modes P hp (hχ 0).continuous he hzero hnonneg (y := y)
    have h := congrFun (regularEnergyMeshLocal_eq_comp P M
      (fun w => χ (regularEnergyProbePower probe (DS.translate y w)))) z
    change χ (regularEnergyProbePower probe (DS.translate y (meshProject P M (P.vector z)))) =
      χ (regularEnergyProbePower probe
        (DS.translate y (P.vector (regularEnergyMeshCoordinates P M z)))) at h
    rwa [← h]
  obtain ⟨B, hB, hBc, hBV, hB₀, hBK⟩ :=
    regularEnergyCompactSymbol_exists P M probe χ F E hK hV hKV he (hχ n) hzero hA.contDiffOn
      (hF.mono inter_subset_left) (hE.mono inter_subset_left) hD.contDiffOn
      (fun _ hz => ne_of_gt hz.2)
  refine ⟨B, hB, hBc, hBV.trans inter_subset_left, hB₀, hBK, ?_⟩
  intro z hz
  apply regularEnergyCompactSymbol_fitted_eq P M probe χ F E hzero B hB₀
  intro y hy
  have h := (hBK _ (hz y hy)).eq_of_nhds
  rwa [regularEnergyMeshLocal_at_label] at h

end QG.Scalar.Fields
