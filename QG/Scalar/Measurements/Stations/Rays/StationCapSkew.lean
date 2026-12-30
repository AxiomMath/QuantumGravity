import QG.Scalar.Measurements.Stations.Waves.StationWaveBase
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Full skew cap pairing in the affine radius. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The signed Wronskian integrated over the complete cap. -/
def stationCapSkew (B : ℝ) (G W : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..B, -(G s * deriv W s - deriv G s * W s)

/-- The scalar skew pairing is invariant under the cap coordinate change. -/
theorem stationCapSkew_affine {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) (hd : 0 < d) {T Y : ℝ → ℝ}
    (hT : ∀ r ∈ Icc 0 d, ContDiffAt ℝ 1 T r)
    (hY : ∀ r ∈ Icc 0 d, ContDiffAt ℝ 1 Y r)
    {G W : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo 0 B, T (X s) = G s)
    (hw : ∀ s ∈ Ioo 0 B, Y (X s) = W s) :
    stationCapSkew d T Y = stationCapSkew B G W := by
  let F (r : ℝ) := -(T r * deriv Y r - deriv T r * Y r)
  change (∫ r in (0:ℝ)..d, F r) = ∫ s in (0:ℝ)..B, -(G s * deriv W s - deriv G s * W s)
  have hX : ContinuousOn X (Icc 0 B) := fun s hs =>
    (h.smooth s hs).continuousAt.continuousWithinAt
  have hImage : X '' Ioo 0 B = Ioo 0 d := by
    simpa only [h.tip, h.rim, sub_zero] using hX.image_Ioo_of_strictMonoOn h.length.le h.coord
  have hDeriv (s : ℝ) (hs : s ∈ Ioo 0 B) : HasDerivWithinAt X (deriv X s) (Ioo 0 B) s :=
    (h.smooth s (Ioo_subset_Icc_self hs)).differentiableAt_one.hasDerivAt.hasDerivWithinAt
  rw [intervalIntegral.integral_of_le hd.le, integral_Ioc_eq_integral_Ioo, ← hImage,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hDeriv
      (h.coord.monotoneOn.mono Ioo_subset_Icc_self) F,
    intervalIntegral.integral_of_le h.length.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hxs : X s ∈ Ioo 0 d := hImage ▸ mem_image_of_mem X hs
  have hChain {q Q : ℝ → ℝ} (hq : ContDiffAt ℝ 1 q (X s))
      (hRead : ∀ z ∈ Ioo 0 B, q (X z) = Q z) :
      deriv Q s = deriv q (X s) * deriv X s := by
    have he : Q =ᶠ[𝓝 s] q ∘ X := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
      exact (hRead z hz).symm
    exact he.deriv_eq.trans (hq.differentiableAt_one.hasDerivAt.comp s
      (h.smooth s (Ioo_subset_Icc_self hs)).differentiableAt_one.hasDerivAt).deriv
  change deriv X s * F (X s) = -(G s * deriv W s - deriv G s * W s)
  rw [hChain (hT _ (Ioo_subset_Icc_self hxs)) hg,
    hChain (hY _ (Ioo_subset_Icc_self hxs)) hw, ← hg s hs, ← hw s hs]
  unfold F
  ring

/-- With vanishing endpoint values, integration by parts puts the derivative on the other trace. -/
theorem stationCapSkew_parts {B : ℝ} (hB : 0 < B) {G W g w : ℝ → ℝ}
    (hg : ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 g s)
    (hw : ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 w s)
    (h₀ : g 0 = 0) (hB₀ : g B = 0)
    (hG : ∀ s ∈ Ioo 0 B, g s = G s) (hW : ∀ s ∈ Ioo 0 B, w s = W s) :
    stationCapSkew B G W = -2 * ∫ s in (0:ℝ)..B, G s * deriv W s := by
  have hContinuous {f : ℝ → ℝ} (hf : ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 f s) :
      ContinuousOn f (Icc 0 B) ∧ ContinuousOn (deriv f) (Icc 0 B) :=
    ⟨fun s hs => (hf s hs).continuousAt.continuousWithinAt,
      fun s hs => ((hf s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt⟩
  obtain ⟨hgc, hgd⟩ := hContinuous hg
  obtain ⟨hwc, hwd⟩ := hContinuous hw
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (u' := deriv g) (v := w) (v' := deriv w)
    (by rw [uIcc_of_le hB.le]; exact fun s hs => (hg s hs).differentiableAt_one.hasDerivAt)
    (by rw [uIcc_of_le hB.le]; exact fun s hs => (hw s hs).differentiableAt_one.hasDerivAt)
    (hgd.intervalIntegrable_of_Icc hB.le) (hwd.intervalIntegrable_of_Icc hB.le)
  simp only [h₀, hB₀, zero_mul, sub_self, zero_sub] at hParts
  have hDeriv {f F : ℝ → ℝ} (h : ∀ s ∈ Ioo 0 B, f s = F s)
      {s : ℝ} (hs : s ∈ Ioo 0 B) : deriv f s = deriv F s := by
    have hLocal : f =ᶠ[𝓝 s] F := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
      exact h z hz
    exact hLocal.deriv_eq
  calc
    stationCapSkew B G W = stationCapSkew B g w := by
      unfold stationCapSkew
      apply intervalIntegral.integral_congr_Ioo_of_le hB.le
      intro s hs
      dsimp only
      rw [hG s hs, hW s hs, hDeriv hG hs, hDeriv hW hs]
    _ = -2 * ∫ s in (0:ℝ)..B, g s * deriv w s := by
      have hLeft : IntervalIntegrable (fun s => g s * deriv w s) volume 0 B :=
        (hgc.mul hwd).intervalIntegrable_of_Icc hB.le
      have hRight : IntervalIntegrable (fun s => deriv g s * w s) volume 0 B :=
        (hgd.mul hwc).intervalIntegrable_of_Icc hB.le
      unfold stationCapSkew
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub hLeft hRight]
      linarith only [hParts]
    _ = _ := by
      apply congrArg (-2 * ·)
      apply intervalIntegral.integral_congr_Ioo_of_le hB.le
      intro s hs
      dsimp only
      rw [hG s hs, hDeriv hW hs]

/-- Transport the sum of component Wronskians to the affine cap. -/
theorem stationCapSkew_column {ι : Type} [Fintype ι] {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) (hd : 0 < d) {T Y : ℝ × ℝ → ι → ℝ}
    (hT : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 T p)
    (hY : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 Y p)
    {G W : ι → ℝ → ℝ}
    (hg : ∀ i, ∀ s ∈ Ioo 0 B, T (d-X s,X s) i = G i s)
    (hw : ∀ i, ∀ s ∈ Ioo 0 B, Y (d-X s,X s) i = W i s) :
    (∫ r in (0:ℝ)..d, -(T (d-r,r) ⬝ᵥ fderiv ℝ Y (d-r,r) (-1,1) -
      fderiv ℝ T (d-r,r) (-1,1) ⬝ᵥ Y (d-r,r))) =
      ∑ i, stationCapSkew B (G i) (W i) := by
  let cap (r : ℝ) : ℝ × ℝ := (d-r,r)
  let trace (F : ℝ × ℝ → ι → ℝ) (i : ι) (r : ℝ) := F (cap r) i
  let skew (i : ι) (r : ℝ) :=
    -(trace T i r * deriv (trace Y i) r - deriv (trace T i) r * trace Y i r)
  have hCap : ContDiff ℝ 1 cap := (contDiff_const.sub contDiff_id).prodMk contDiff_id
  have hCapMem (r : ℝ) (hs : r ∈ Icc 0 d) : cap r ∈ seedMasterGraphTriangle 1 d :=
    ⟨hs, sub_nonneg.mpr hs.2, by simp [cap]⟩
  have hTrace {F : ℝ × ℝ → ι → ℝ}
      (hF : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 F p)
      (i : ι) (r : ℝ) (hs : r ∈ Icc 0 d) : ContDiffAt ℝ 1 (trace F i) r :=
    contDiffAt_pi.mp ((hF (cap r) (hCapMem r hs)).comp r hCap.contDiffAt) i
  have hTraceDeriv {F : ℝ × ℝ → ι → ℝ}
      (hF : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 F p)
      (i : ι) (r : ℝ) (hs : r ∈ Icc 0 d) :
      deriv (trace F i) r = fderiv ℝ F (cap r) (-1,1) i := by
    have hCapDeriv : HasDerivAt cap ((-1:ℝ),(1:ℝ)) r :=
      ((hasDerivAt_id' r).const_sub d).prodMk (hasDerivAt_id' r)
    have hAlong := (hF (cap r) (hCapMem r hs)).differentiableAt_one.hasFDerivAt.comp_hasDerivAt
      r hCapDeriv
    exact (hasDerivAt_pi.mp hAlong i).deriv
  have hContinuous {f : ℝ → ℝ} (hf : ∀ r ∈ Icc 0 d, ContDiffAt ℝ 1 f r) :
      ContinuousOn f (Icc 0 d) ∧ ContinuousOn (deriv f) (Icc 0 d) :=
    ⟨fun r hs => (hf r hs).continuousAt.continuousWithinAt,
      fun r hs => ((hf r hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt⟩
  have hIntegrable (i : ι) : IntervalIntegrable (skew i) volume 0 d := by
    obtain ⟨hTc, hTd⟩ := hContinuous (hTrace hT i)
    obtain ⟨hYc, hYd⟩ := hContinuous (hTrace hY i)
    exact (((hTc.mul hYd).sub (hTd.mul hYc)).neg).intervalIntegrable_of_Icc hd.le
  have hIntegrand (r : ℝ) (hs : r ∈ Icc 0 d) :
      -(T (cap r) ⬝ᵥ fderiv ℝ Y (cap r) (-1,1) - fderiv ℝ T (cap r) (-1,1) ⬝ᵥ Y (cap r)) =
        ∑ i, skew i r := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [skew]
    rw [hTraceDeriv hY i r hs, hTraceDeriv hT i r hs]
  calc
    _ = ∫ r in (0:ℝ)..d, ∑ i, skew i r := by
      apply intervalIntegral.integral_congr
      intro r hs
      exact hIntegrand r (by simpa only [uIcc_of_le hd.le] using hs)
    _ = ∑ i, stationCapSkew d (trace T i) (trace Y i) :=
      intervalIntegral.integral_finsetSum (fun i _ => hIntegrable i)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact stationCapSkew_affine h hd (hTrace hT i) (hTrace hY i) (hg i) (hw i)

end QG.Scalar.Measurements.Stations
