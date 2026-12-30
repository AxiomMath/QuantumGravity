import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Recognition.Transfer
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Measurable momentum cuts on the Fourier-transformed original spatial read. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Recognition
open Canonical.SpatialInput (translate)
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
open private boundedAdd boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

private theorem lineOriginal_bounded {c : Constants} (x : Realized c)
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    (A : x.H.E →L[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure Space3)))
    (h : ∀ (Y : Space3) (v : x.H.E), ∀ᵐ q : Front.Fine × Space3 ∂μ.prod (volume : Measure Space3),
      A (translate x Y v) q = cis (-⟪Y, q.2⟫_ℝ) • A v q)
    (v : x.H.E) {f : Space3 → ℂ} (hf : IsBoundedBorel f) :
    ∀ᵐ q : Front.Fine × Space3 ∂μ.prod (volume : Measure Space3),
      A ((momentumSpectral x).bounded f v) q = f q.2 • A v q := by
  let ν := μ.prod (volume : Measure Space3)
  let E := momentumSpectral x
  obtain ⟨ν₀, hFinite, hν, _⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  let _ : IsFiniteMeasure ν₀ := hFinite
  let κ := ν₀.map (Prod.snd : Front.Fine × Space3 → Space3)
  let _ : IsFiniteMeasure κ := by dsimp [κ]; infer_instance
  let _ := E.finite v
  let ρ := E.law v + κ
  let J := ((fromSpectral E).repr v).iso
  have hMap : MeasurePreserving (Prod.snd : Front.Fine × Space3 → Space3) ν₀ κ :=
    ⟨measurable_snd, rfl⟩
  have hLift {p : Space3 → Prop} (hp : ∀ᵐ k ∂κ, p k) : ∀ᵐ q ∂ν, p q.2 :=
    hν.ae_le (hMap.quasiMeasurePreserving.ae hp)
  have hEval {g : Space3 → ℂ} (hg : IsBoundedBorel g) :
      E.bounded g v = J (sqRep (E.law v) g) := boundedEval E hg v
  let P (g : Space3 → ℂ) : Prop := ∀ᵐ q ∂ν, A (E.bounded g v) q = g q.2 • A v q
  change P f
  apply lineCharacters.induction ρ P
  · intro Y
    dsimp only [P, E]
    rw [lineCharacters_translate]
    exact h Y v
  · have hz : E.bounded 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      simpa only [zero_smul, zero_apply] using boundedSmul E 0 bbOne w
    dsimp only [P]
    rw [hz, zero_apply, map_zero]
    filter_upwards [Lp.coeFn_zero x.H.E 2 ν] with q hq
    simpa only [Pi.zero_apply, zero_smul] using hq
  · intro g k hg hk hgCov hkCov
    dsimp only [P] at hgCov hkCov ⊢
    rw [boundedAdd E hg hk, map_add]
    filter_upwards [Lp.coeFn_add (A (E.bounded g v)) (A (E.bounded k v)), hgCov, hkCov]
      with q hAdd hq hkq
    simp only [hAdd, Pi.add_apply, hq, hkq, add_smul]
  · intro z g hg hgCov
    dsimp only [P] at hgCov ⊢
    rw [boundedSmul E z hg, map_smul]
    filter_upwards [Lp.coeFn_smul z (A (E.bounded g v)), hgCov] with q hSmul hq
    simp only [hSmul, Pi.smul_apply, hq, smul_smul, smul_eq_mul]
  · intro u hu hCov hlim
    have hSpectral := sqMulLimit (μ := E.law v)
      (show E.law v ≤ ρ from Measure.le_add_right le_rfl) hu hf bbOne hlim
    have hMomentum := sqMulLimit (μ := κ)
      (show κ ≤ ρ from Measure.le_add_left le_rfl) hu hf bbOne hlim
    simp only [mul_one] at hSpectral hMomentum
    have hLeft : Tendsto (fun n => A (E.bounded (u n) v)) atTop (𝓝 (A (E.bounded f v))) := by
      rw [hEval hf]
      exact ((A.continuous.comp J.continuous).continuousAt.tendsto.comp hSpectral).congr
        fun n => congrArg A (hEval (hu n)).symm
    obtain ⟨m, hm, hLeft⟩ := (tendstoInMeasure_of_tendsto_Lp hLeft).exists_seq_tendsto_ae
    obtain ⟨n, hn, hRight⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hMomentum.comp hm.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hLeft, hLift hRight, hLift (sqCoe (bbLp κ hf)),
      hLift (ae_all_iff.mpr (fun i => sqCoe (bbLp κ (hu i)))), ae_all_iff.mpr hCov]
      with q hLeft hRight hF hU hq
    have hScalar : Tendsto (fun i => u (m (n i)) q.2) atTop (𝓝 (f q.2)) := by
      rw [← hF]
      exact hRight.congr fun i => hU (m (n i))
    exact tendsto_nhds_unique
      ((hLeft.comp hn.tendsto_atTop).congr fun i => hq (m (n i)))
      (hScalar.smul (tendsto_const_nhds (x := A v q)))

/-- Scalar translation covariance gives the spatial momentum indicator for
every measurable event in the units of the original row. -/
theorem lineOriginal_cut {c : Constants} (x : Realized c)
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    (A : x.H.E →L[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure Space3)))
    (h : ∀ (Y : Space3) (v : x.H.E), ∀ᵐ q : Front.Fine × Space3 ∂μ.prod (volume : Measure Space3),
      A (translate x Y v) q = cis (-⟪Y, q.2⟫_ℝ) • A v q)
    (U : Set Space3) (hU : MeasurableSet U) (v : x.H.E) :
    ∀ᵐ q : Front.Fine × Space3 ∂μ.prod (volume : Measure Space3),
      A (QG.Scalar.Binding.RowMomentum.cut x U v) q = if q.2 ∈ U then A v q else 0 := by
  have hCut := lineOriginal_bounded x A h v (indBB hU)
  rw [boundedInd _ hU] at hCut
  change ∀ᵐ q ∂μ.prod (volume : Measure Space3), A (QG.Scalar.Binding.RowMomentum.cut x U v) q = ind U q.2 • A v q at hCut
  filter_upwards [hCut] with q hq
  by_cases hmem : q.2 ∈ U <;> simpa only [ind, Set.indicator, hmem, ite_true, ite_false,
    Pi.one_apply, one_smul, zero_smul] using hq

end QG.Scalar.Integration.RegisteredClockBlocks
