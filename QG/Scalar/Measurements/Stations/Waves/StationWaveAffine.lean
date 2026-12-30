import QG.Scalar.Measurements.Stations.Waves.StationWaveBall
import QG.Scalar.Measurements.Stations.Cells.StationCellConformal
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Transport of the characteristic Wronskian to the affine station band. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem StationCellCore.Analytic.wave_coordinate {Z : StationCellCore}
    {U : Set StationCellPoint} {G b y r : ℝ} {u θ : ℝ × ℝ} {I : Band} (h : Z.Analytic U)
    (hT : MapsTo (stationCellParam G b) (stationCellRegion u y r) U)
    (hI : StationCellPatch b y r I) (hθ : θ ∈ Metric.closedBall u r) :
    let X := Z.conformal G b θ
    StrictMonoOn X (Icc I.A I.B) ∧ ∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s := by
  intro X
  obtain ⟨_,_,hK⟩ := h.conformal_bound hT hI
  refine ⟨fun x hx z hz hlt => sub_pos.mp (hK θ hθ x hx z hz hlt).1,?_⟩
  intro s hs
  let site (a : ℝ) : StationCellAxis := ((θ.2,b,Real.sqrt (θ.1/(Real.pi*G))),a/b)
  have hSite : AnalyticAt ℝ site s := analyticAt_const.prod analyticAt_id.div_const
  have hZ : Z.Regular (site s) := h.conformal_regular hT hI hθ s hs
  exact (hZ.radius.fun_comp hSite).differentiableAt

private theorem wave_trace_deriv {b t : ℝ} {u Y : ℝ × ℝ → ℝ} {d : ℕ} {f : ℕ → ℝ → ℝ}
    (hY : StationWaveField b t d u Y f) {x : ℝ} (hx : x ∈ Ioo 0 (b-t)) :
    DifferentiableAt ℝ (f 0) x := by
  have he : f 0 =ᶠ[𝓝 x] fun z => Y (b-z,z) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    simpa only [stationWaveTime_zero] using (hY.trace z ⟨hz.1,hz.2.le⟩ 0 (Nat.zero_le _)).symm
  have hreg := hY.regular (b-x,x) (by dsimp; linarith only [hx.2]) (by simp) hx.1
  let line (z : ℝ) := (b-z,z)
  have hLine : DifferentiableAt ℝ line x := by unfold line; fun_prop
  have hDiff : DifferentiableAt ℝ Y (line x) := hreg.differentiableAt (by simp)
  exact (hDiff.comp x hLine).congr_of_eventuallyEq he

/-- Both traces can be read solely on the crossing band. A derivative on
either entry carries the full affine Jacobian. -/
theorem stationWaveAffine {I : Band} {X : ℝ → ℝ} {b t r : ℝ}
    (hX : StrictMonoOn X (Icc I.A I.B)) (hd : ∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s)
    (hA : 0 < X I.A) (hB : X I.B ≤ r) (hr : r < b-t)
    {u Y Z : ℝ × ℝ → ℝ} {d e : ℕ} {f k : ℕ → ℝ → ℝ}
    (hY : StationWaveField b t d u Y f) (hZ : StationWaveField b t e u Z k)
    (hf : tsupport (f 0) ⊆ Ioo (X I.A) (X I.B)) {F G : ℝ → ℝ}
    (hF : ∀ s ∈ Icc I.A I.B, f 0 (X s) = F s)
    (hG : ∀ s ∈ Icc I.A I.B, k 0 (X s) = G s) :
    (∫ x in (0:ℝ)..r, f 0 x * deriv (k 0) x - deriv (f 0) x * k 0 x) =
      ∫ s in I.A..I.B, F s * deriv G s - deriv F s * G s := by
  have hI : I.A ≤ I.B := by
    unfold Band.A Band.B
    linarith only [I.inside.1]
  have h₀ := hA.le.trans ((hX.monotoneOn (left_mem_Icc.mpr hI)
    (right_mem_Icc.mpr hI) hI).trans hB)
  let W (x : ℝ) := f 0 x * deriv (k 0) x - deriv (f 0) x * k 0 x
  have hSupport (s : Set ℝ) (hs : Ioo (X I.A) (X I.B) ⊆ s) :
      (∫ x in s, W x) = ∫ x, W x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h : x ∉ tsupport (f 0) := fun h => hx (hs (hf h))
    simp only [W,image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h,zero_mul,sub_self]
  have hC : ContinuousOn X (Icc I.A I.B) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have him := hC.image_Ioo_of_strictMonoOn hI hX
  have hD (s : ℝ) (hs : s ∈ Ioo I.A I.B) :
      HasDerivWithinAt X (deriv X s) (Ioo I.A I.B) s :=
    (hd s (Ioo_subset_Icc_self hs)).hasDerivAt.hasDerivWithinAt
  rw [intervalIntegral.integral_of_le h₀,integral_Ioc_eq_integral_Ioo,
    hSupport _ (Ioo_subset_Ioo hA.le hB),← hSupport _ (Subset.refl _),← him,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hD
      (hX.monotoneOn.mono Ioo_subset_Icc_self) W,
    intervalIntegral.integral_of_le hI,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hxs : X s ∈ Ioo 0 (b-t) :=
    Ioo_subset_Ioo hA.le (hB.trans hr.le) (him ▸ mem_image_of_mem X hs)
  have hChain {q Q : ℝ → ℝ} (h : DifferentiableAt ℝ q (X s))
      (hq : ∀ s ∈ Icc I.A I.B, q (X s) = Q s) :
      deriv Q s = deriv q (X s) * deriv X s := by
    have he : Q =ᶠ[𝓝 s] q ∘ X := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with v hv
      exact (hq v (Ioo_subset_Icc_self hv)).symm
    exact he.deriv_eq.trans (h.hasDerivAt.comp s (hd s (Ioo_subset_Icc_self hs)).hasDerivAt).deriv
  have hs' := Ioo_subset_Icc_self hs
  change deriv X s * W (X s) = F s * deriv G s - deriv F s * G s
  rw [hChain (wave_trace_deriv hY hxs) hF,hChain (wave_trace_deriv hZ hxs) hG,
    ← hF s hs',← hG s hs']
  unfold W
  ring

end QG.Scalar.Measurements.Stations
