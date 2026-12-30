import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice
import QG.Spectral.Core
import QG.Spectral.Interpolate
import QG.Recognition.Instruments

/-! Homogeneous real-order free-energy propagation of the calibration colours. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical RadialDelay Recognition QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)

private def clampedShift (e : ℝ) : ℝ := max 1 e - 1

private theorem clampedShift_measurable : Measurable clampedShift := by
  unfold clampedShift
  fun_prop

private def clampedSpectrum {H : Hilbert} (E : Spectrum H) : Spectrum H :=
  (marginal E clampedShift_measurable).spectral

private theorem clampedSpectrum_nonnegative {H : Hilbert} (E : Spectrum H) :
    (clampedSpectrum E).nonnegative := by
  change E.P (clampedShift ⁻¹' Iio 0) = 0
  have hEmpty : clampedShift ⁻¹' Iio 0 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun e he => ?_
    exact (not_lt_of_ge (sub_nonneg.mpr (le_max_left 1 e))) (show clampedShift e < 0 from he)
  rw [hEmpty]
  ext x : 1
  exact (lawZero E MeasurableSet.empty x).mp measure_empty

private theorem homogeneous_measurable (p : ℝ) : Measurable (fun e : ℝ => ((e^p : ℝ) : ℂ)) := by
  fun_prop

private theorem clampedGraph_iff {H : Hilbert} (E : Spectrum H)
    (p : ℝ) {v w : H.E} (hv : E.P (Iic 1) v = 0) :
    Graph ((clampedSpectrum E).power p) v w ↔
      Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) v w := by
  refine (marginalGraph E clampedShift_measurable (powerMeas p) v w).trans
    (graphCongr E ((powerMeas p).comp clampedShift_measurable) (homogeneous_measurable p) ?_)
  have ha : ∀ᵐ e ∂E.law v, 1 < e := by
    simp only [ae_iff, not_lt]
    exact (lawZero E measurableSet_Iic v).mpr hv
  filter_upwards [ha] with e he
  rw [Function.comp_apply, powerSymbol, clampedShift, max_eq_right he.le,
    show 1 + (e - 1) = e by ring]

/-- An energy-one fixed subspace lets ordinary power interpolation act on
the exact homogeneous graph with the same upper integer constant. -/
theorem homogeneousEnergyPower_interpolate {H : Hilbert} (E : Spectrum H)
    (U : Unitary H H) (hFix : ∀ v, U (E.P (Iic 1) v) = E.P (Iic 1) v)
    {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C)
    (hInteger : ∀ v w, Graph (E.mult (fun e => ((e^n : ℝ) : ℂ))) v w →
      ∃ z, Graph (E.mult (fun e => ((e^n : ℝ) : ℂ))) (U v) z ∧ ‖z‖ ≤ C * ‖w‖)
    {p : ℝ} (hp : 0 ≤ p) (hpN : p ≤ n) {v w : H.E}
    (hw : Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) v w) :
    ∃ z, Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) (U v) z ∧ ‖z‖ ≤ C * ‖w‖ := by
  let s : Set ℝ := Iic 1
  let P := E.P s
  let Q := E.P sᶜ
  let A := clampedSpectrum E
  let T : Op H := U.toLinearIsometry.toContinuousLinearMap * Q
  have hs : MeasurableSet s := measurableSet_Iic
  have hA : A.nonnegative := clampedSpectrum_nonnegative E
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP : P.adjoint = P := (E.symm _ hs).adjoint_eq
  have hPU (u : H.E) : P (U u) = P u := by
    apply ext_inner_left ℂ
    intro a
    rw [← ContinuousLinearMap.adjoint_inner_left P, hP,
      ← ContinuousLinearMap.adjoint_inner_left P, hP]
    nth_rw 1 [← hFix a]
    exact U.inner_map_map _ _
  have hPQ (u : H.E) : P (Q u) = 0 := by
    change (E.P s * E.P sᶜ) u = 0
    rw [← E.inter _ _ hs hs.compl, inter_compl_self]
    exact (lawZero E MeasurableSet.empty u).mp measure_empty
  have hSplit (u : H.E) : P u + Q u = u := by
    have hInd : ind s + ind sᶜ = (1 : ℝ → ℂ) := by
      ext e
      by_cases he : e ∈ s <;> simp [ind, he]
    have hGraph := graphAdd (indBB hs).1 (indBB hs.compl).1
      (graphBounded E (indBB hs) u) (graphBounded E (indBB hs.compl) u)
    rw [hInd, boundedInd E hs, boundedInd E hs.compl] at hGraph
    exact graphUnique hGraph (graphOne E u)
  have hQ (u : H.E) : Q (Q u) = Q u := by
    simpa only [hPQ, zero_add] using hSplit (Q u)
  have hT : ‖T‖ ≤ C := by
    apply T.opNorm_le_bound (zero_le_one.trans hC)
    intro u
    change ‖U (Q u)‖ ≤ C * ‖u‖
    rw [U.norm_map]
    exact ((fromSpectral E).toEvents.contract hs.compl u).trans
      (le_mul_of_one_le_left (norm_nonneg _) hC)
  have hEnd (u y : H.E) (hy : Graph (A.power n) u y) : A.graphBound n (T u) (C * ‖y‖) := by
    have hProjected := projectionGraph hs.compl ((powerMeas n).comp clampedShift_measurable)
      ((marginalGraph E clampedShift_measurable (powerMeas n) u y).mp hy)
    have h := (clampedGraph_iff E _ (hPQ u)).mp
      ((marginalGraph E clampedShift_measurable (powerMeas n) (Q u) (Q y)).mpr hProjected)
    simp only [Real.rpow_natCast] at h
    obtain ⟨z, hz, hnz⟩ := hInteger _ _ h
    refine ⟨z, (clampedGraph_iff E _ ((hPU (Q u)).trans (hPQ u))).mpr ?_,
      hnz.trans (mul_le_mul_of_nonneg_left ((fromSpectral E).toEvents.contract hs.compl y)
        (zero_le_one.trans hC))⟩
    simpa only [Real.rpow_natCast] using hz
  have hθ : p / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp hnR.le, (div_le_one₀ hnR).mpr hpN⟩
  have hOrder : (n : ℝ) * (p / (n : ℝ)) = p := by rw [mul_comm, div_mul_cancel₀ _ hnR.ne']
  have hHigh := (clampedGraph_iff E p (hPQ v)).mpr (projectionGraph hs.compl
    (homogeneous_measurable p) hw)
  have hi := powerGraphBoundInterpolate A A hA hA hnR.le hnR.le T
    (zero_le_one.trans hC) hT hEnd (p / (n : ℝ)) hθ
  rw [hOrder] at hi
  obtain ⟨z, hz, hzn⟩ := hi (Q v) (Q w) hHigh
  change Graph (A.power p) (U (Q (Q v))) z at hz
  rw [hQ] at hz
  have hzE := (clampedGraph_iff E p ((hPU (Q v)).trans (hPQ v))).mp hz
  have hPz : P z = 0 := by
    have hZero := projectionGraph hs (homogeneous_measurable p) hzE
    change Graph _ (P (U (Q v))) (P z) at hZero
    rw [hPU, hPQ] at hZero
    exact graphUnique hZero (graphMem.mpr ((E.mult _).graph.zero_mem))
  have hQz : Q z = z := by simpa only [hPz, zero_add] using hSplit z
  have hPP (u : H.E) : P (P u) = P u := by
    have h := DFunLike.congr_fun (E.inter s s hs hs).symm u
    simpa only [inter_self, mul_apply_eq_comp] using h
  have hQP (u : H.E) : Q (P u) = 0 := by
    simpa only [hPP, add_eq_left] using hSplit (P u)
  have hSum : Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) (P v + U (Q v)) (P w + z) :=
    graphMem.mpr ((E.mult _).graph.add_mem
      (graphMem.mp (projectionGraph hs (homogeneous_measurable p) hw)) (graphMem.mp hzE))
  have hvSum : P v + U (Q v) = U v := by rw [← hFix v, ← map_add, hSplit]
  refine ⟨P w + z, hvSum ▸ hSum, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  have hOutput := splitNorm E hs (P w + z)
  change ‖P (P w + z)‖^2 + ‖Q (P w + z)‖^2 = _ at hOutput
  rw [map_add, map_add, hPP, hPz, hQP, hQz, add_zero, zero_add] at hOutput
  rw [← hOutput, mul_pow, ← splitNorm E hs w, mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hC))
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzn 2)

/-- The installed colour fixes every vector below or at free energy one,
at each signed time. -/
theorem Calibration.colour_fixed_lowEnergy {c : Constants} {W : Windows}
    {start cap : ℝ} {first : ℕ} {F : Table c} (P : Calibration c W start cap first F)
    (i : ℕ) (t : ℝ) (v : (base c).H.E) :
    (P.colour i).run t ((base c).F.energy.P (Iic 1) v) = (base c).F.energy.P (Iic 1) v := by
  apply (P.colour i).fixed P.row t
  apply dyad_protected (base c) W start cap first F P.late
  refine Or.inr (Or.inl ?_)
  change (base c).F.energy.P (Iic 1) ((base c).F.energy.P (Iic 1) v) = _
  rw [← mul_apply_eq_comp, ← (base c).F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
    inter_self]

/-- The literal signed colour has the same bound on every lower
homogeneous real order as on the chosen upper integer order. -/
theorem Calibration.colour_homogeneousEnergyRpow_of_integer {c : Constants} {W : Windows}
    {start cap : ℝ} {first : ℕ} {F : Table c} (P : Calibration c W start cap first F)
    (i : ℕ) (t : ℝ) {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C)
    (hInteger : ∀ v w, Graph ((base c).F.energy.mult (fun e => ((e^n : ℝ) : ℂ))) v w →
      ∃ z, Graph ((base c).F.energy.mult (fun e => ((e^n : ℝ) : ℂ))) ((P.colour i).run t v) z ∧
        ‖z‖ ≤ C * ‖w‖)
    {p : ℝ} (hp : 0 ≤ p) (hpN : p ≤ n) {v w : (base c).H.E}
    (hw : Graph ((base c).F.energy.mult (fun e => ((e^p : ℝ) : ℂ))) v w) :
    ∃ z, Graph ((base c).F.energy.mult (fun e => ((e^p : ℝ) : ℂ))) ((P.colour i).run t v) z ∧
      ‖z‖ ≤ C * ‖w‖ :=
  homogeneousEnergyPower_interpolate (base c).F.energy ((P.colour i).run t)
    (P.colour_fixed_lowEnergy i t) hn hC hInteger hp hpN hw

end QG.Scalar.Scattering.ParticleCalibration
