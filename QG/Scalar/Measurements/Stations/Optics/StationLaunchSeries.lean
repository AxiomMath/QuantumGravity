import QG.Scalar.Measurements.Stations.Optics.StationLaunchDual
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSeriesDensity
import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularDecay
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute domination of the optical launch series on compact supports. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Barriers (modes modeEquiv)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private launchDual_series from QG.Scalar.Measurements.Stations.Optics.StationLaunchDual
open private summable_inverse_degree_four from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

set_option autoImplicit false
set_option maxHeartbeats 2000000

local instance : Fintype Species where
  elems := {.odd, .polar, .scalar}
  complete s := by cases s <;> simp

local instance : Countable ModeIndex := Countable.of_equiv _ modeEquiv

/-- Compact optical testing commutes with the odd harmonic expansion. -/
theorem stationLaunchSeries {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {θ : Param} {z : Label} {τ b d ε : ℝ}
    {ψ α v : QuotientPoint → ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε ψ α v F) (hb' : 0 < b) (hb : b < ε) (hd : b ≤ d)
    (hE : ∀ D' : Canonical.Null.Diamond e d z, D'.slab = Ioo (-τ) τ →
      Nonempty (StationEquatorFamily D'))
    {u v₀ : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWard : StationOpticalWard e hχ θ z τ d (-b) F u v₀ W)
    (hWave : StationWaveWard d (-b) u v₀ W)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    {f : QuotientPoint → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ stationLaunchCone b) (w : Label) :
    HasSum (fun m => ∫ p, f p * (stationOddColumn Barriers.modes Y m * W w m p))
      (∫ p, f p * ∑' m, stationOddColumn Barriers.modes Y m * W w m p) := by
  obtain ⟨P,hz,Q,hProbe,hQ⟩ := hWard
  let D := P.realize hχ hz
  obtain ⟨E⟩ := hE D rfl
  have hDate (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) : -b ≤ p.1 :=
    (neg_nonpos.mpr hb'.le).trans hp.1.le
  have hSum (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) : p.1+p.2 ≤ d :=
    hp.2.2.le.trans hd
  have hPatch (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) : Q p ∈ D.patch := by
    obtain ⟨_,ha,hr,_⟩ := hProbe.interior p (hDate p hp) (hSum p hp) hp.2.1
    exact ⟨ha.1,ha.2,hr⟩
  have hMatch (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) :=
    hQ p (hDate p hp) (hSum p hp) hp.2.1
  obtain ⟨_,hSmooth,_⟩ := A.launchChart P hb (Q := Q)
    (fun p hp => ⟨(hPatch p hp).1,(hPatch p hp).2.1⟩)
    (fun p hp => (hPatch p hp).2.2) (fun p hp => (hMatch p hp).1)
  let K := Q '' tsupport f
  have hK : IsCompact K := hc.image_of_continuousOn fun p hp =>
    (hSmooth p (hs hp)).continuousAt.continuousWithinAt
  have hKP : K ⊆ D.patch := image_subset_iff.mpr fun p hp => hPatch p (hs hp)
  let h := (faceWardVariation D w).1
  have hReg (a : QuotientPoint) (ha : a ∈ K) (n : Space3) (_ : ‖n‖ = 1) :
      ContDiffAt ℝ 2 h (radialMap D.q a n) :=
    ((E.ward w).1 2).1.contDiffAt
      ((D.regular.1.preimage continuous_fst).mem_nhds (P.date a ⟨(hKP ha).1,(hKP ha).2.1⟩))
  obtain ⟨B,hB,hCurl⟩ := stationLaunchSeries_curl_bound D hK hKP hReg
  let scale (a : QuotientPoint) := a.2^3 / Real.sqrt (c.gamma*c.hbar) / D.k a
  have hScale : ContinuousOn scale K := by
    intro a ha
    have hk : ContinuousAt D.k a := ((D.chart.2.2.1 0).2.1.continuousOn).continuousAt
      (D.chart.1.mem_nhds (hKP ha))
    exact ((((continuous_snd.continuousAt.pow 3).div_const _).div hk
      (D.chart.2.2.2 a (hKP ha)).1.ne').continuousWithinAt)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hScale
  let M := max 0 L
  have hM : 0 ≤ M := le_max_left _ _
  have hTest : FaceAngularSmooth 0 (fun p : ℝ × Space3 => Y p.2) := by
    intro r _ n k
    exact ((hY.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt).comp (r,n.val) contDiffAt_snd
  obtain ⟨C,hC,hCoeff⟩ := hTest.coefficient_decay modes
  let ρ (m : ModeIndex) := ((((m.degree : ℝ)+1)^4)⁻¹)
  have hρ : Summable ρ := summable_inverse_degree_four
  have hYBound (m : ModeIndex) : ‖readScalar modes m Y‖ ≤ C * ρ m := by
    simpa only [faceAngularCoefficient,ρ,← div_eq_mul_inv] using (hCoeff m 0 (by simp)).1
  let T (m : ModeIndex) (p : QuotientPoint) := stationOddColumn modes Y m * W w m p
  have hMode (m : ModeIndex) (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) (hm : m.type = .odd) :
      T m p = readScalar modes m Y * (scale (Q p) * stationLaunchCurl D (modes.atMode m) h (Q p)) := by
    simp only [T,stationOddColumn,ite_eq_left hm]
    rw [(hMatch p hp).2 w m hm,mul_assoc,stationLaunchCurl_odd D modes m hm]
    unfold scale
    ring
  have hTerm (m : ModeIndex) (p : QuotientPoint) (hp : p ∈ tsupport f) :
      ‖T m p‖ ≤ (C * M * B) * ρ m := by
    by_cases hm : m.type = .odd
    · have ha : Q p ∈ K := mem_image_of_mem Q hp
      rw [hMode m p (hs hp) hm,norm_mul,norm_mul,show C * M * B * ρ m = (C * ρ m) * (M * B) by ring]
      exact mul_le_mul (hYBound m)
        (mul_le_mul ((hL _ ha).trans (le_max_right _ _)) (hCurl _ ha m) (norm_nonneg _) hM)
        (by positivity) (by positivity)
    · simp only [T,stationOddColumn,ite_eq_right hm,zero_mul,norm_zero]
      positivity
  have hMeas (m : ModeIndex) : AEStronglyMeasurable (fun p => f p * T m p) volume := by
    apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ tsupport f
    · by_cases hm : m.type = .odd
      · have hW := ((hWave w m hm).regular p (hDate p (hs hp)) (hSum p (hs hp)) (hs hp).2.1).continuousAt
        exact hf.continuousAt.mul (continuousAt_const.mul hW)
      · simp only [T,stationOddColumn,ite_eq_right hm,zero_mul,mul_zero]
        exact continuousAt_const
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      have hOff : (tsupport f)ᶜ ∈ 𝓝 p := (isClosed_tsupport (f := f)).isOpen_compl.mem_nhds hp
      filter_upwards [hOff] with q hq
      have hZero : f q = 0 := image_eq_zero_of_notMem_tsupport hq
      rw [hZero,zero_mul]
  let bound (m : ModeIndex) (p : QuotientPoint) := ((C * M * B) * ρ m) * ‖f p‖
  have hDom (m : ModeIndex) (p : QuotientPoint) : ‖f p * T m p‖ ≤ bound m p := by
    change ‖f p * T m p‖ ≤ ((C * M * B) * ρ m) * ‖f p‖
    by_cases hp : p ∈ tsupport f
    · rw [norm_mul,mul_comm _ ‖f p‖]
      exact mul_le_mul_of_nonneg_left (hTerm m p hp) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hp,zero_mul,norm_zero,mul_zero]
  have hMass : Integrable (fun p => ∑' m, bound m p) volume := by
    have hEq : (fun p => ∑' m, bound m p) = fun p => (∑' m, (C * M * B) * ρ m) * ‖f p‖ := by
      funext p
      exact tsum_mul_right
    rw [hEq]
    exact (hf.norm.integrable_of_hasCompactSupport (hc.comp_left (g := norm) norm_zero)).const_mul _
  apply hasSum_integral_of_dominated_convergence bound hMeas
    (fun m => ae_of_all _ (hDom m))
    (ae_of_all _ fun p => (hρ.mul_left (C * M * B)).mul_right ‖f p‖) hMass
  refine ae_of_all _ fun p => ?_
  by_cases hp : p ∈ tsupport f
  · have hSeries := launchDual_series P hχ hz E w (hPatch p (hs hp)) hY
    have hOptical := hSeries.congr_fun (g := fun m => T m p) (fun m => by
      by_cases hm : m.type = .odd
      · dsimp only [T]
        rw [(hMatch p (hs hp)).2 w m hm]
      · simp only [T,stationOddColumn,ite_eq_right hm,zero_mul])
    exact hOptical.summable.hasSum.mul_left (f p)
  · simp only [image_eq_zero_of_notMem_tsupport hp,zero_mul]
    exact hasSum_zero

end QG.Scalar.Measurements.Stations
