import QG.Scalar.Fields.Flight.Time.FlightFrameTimeParts
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSumRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDivisor
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRapid

/-! Transfer a physical time derivative to the compactly supported test,
with one dial factor absorbed by the prescribed normalization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {n : ℕ}

theorem flight_frame_time_physical_derivative (hK : IsCompact K) (hq : ∀ x, q x ∈ K)
    {T : ℝ} (hT : 0 < T) (hl : ∀ x, 1 ≤ l x) (k : Ξ → ℤ)
    {J V : E × ℝ → ℝ × Space3}
    (hJ : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ J p)
    (hV : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ V p)
    (hpos : ∀ p ∈ K ×ˢ Icc 0 T, 0 < (V p).1)
    (hd : ∀ x, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => J (q x,s)) (V (q x,t)) t)
    (F : Ξ → ℝ × Space3 → ℂ)
    (hF : ∀ x, ∀ t ∈ Icc 0 T, ContDiffAt ℝ ∞ (F x) (J (q x,t))) :
    let φ := fun x t => (fourier (k x) (t : AddCircle T) : ℂ)
    FlightFrameTimeRate K q l T n (fun x t => φ x t * F x (J (q x,t))) →
    FlightFrameTimeRate K q l T n (fun x t => φ x t *
      fderiv ℝ (F x) (J (q x,t)) (0,(V (q x,t)).2)) →
    FlightFrameTimeRate K q l T n (fun x t =>
      (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹) * (φ x t * fderiv ℝ (F x) (J (q x,t)) (1,0))) := by
  intro φ hBase hSpace
  let w (x : Ξ) : ℂ := (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹)
  let c (x : Ξ) : ℂ := 2 * Real.pi * Complex.I * (k x : ℂ) / T
  let A := 2 * Real.pi / T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hφ (x : Ξ) (s : ℝ) : HasDerivAt (fun t : ℝ => φ x t) (c x * φ x s) s :=
    hasDerivAt_fourier T (k x) s
  have hφSmooth (x : Ξ) : ContDiff ℝ ∞ (fun t : ℝ => φ x t) := by
    dsimp only [φ]
    simp_rw [fourier_coe_apply]
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _)
  have hLine (x : Ξ) (s : ℝ) : ContDiffAt ℝ ∞ (fun t : ℝ => (q x,t)) s :=
    contDiffAt_const.prodMk contDiffAt_id
  have hJLine (x : Ξ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ContDiffAt ℝ ∞ (fun t => J (q x,t)) s :=
    (hJ (q x,s) ⟨hq x, hs⟩).comp s (hLine x s)
  have hwNorm (x : Ξ) : ‖w x‖ = (1+|(k x:ℝ)|)⁻¹ := by
    dsimp only [w]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw (x : Ξ) : ‖w x‖ ≤ 1 := by
    rw [hwNorm]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hc (x : Ξ) : ‖w x * c x‖ ≤ A := by
    have hNorm : ‖c x‖ = A * |(k x:ℝ)| := by
      rw [show c x = (A : ℂ) * (k x : ℂ) * Complex.I by
        push_cast [c, A]
        ring]
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_intCast,
        Real.norm_eq_abs, abs_of_nonneg hA]
    rw [norm_mul, hwNorm, hNorm, ← div_eq_inv_mul]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hA])
  have hBaseW := hBase.bounded_mul hl zero_le_one hw
  have hBaseC := hBase.bounded_mul hl hA hc
  have hSpaceW := hSpace.bounded_mul hl zero_le_one hw
  refine ⟨fun x s hs => ?_, ?_⟩
  · have hFDeriv :=
      ((hF x s hs).fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := ((1 : ℝ), (0 : Space3))))
    have hFLine := hFDeriv.comp s ((hJLine x s hs).of_le (by simp))
    exact (continuousAt_const.mul ((hφ x s).continuousAt.mul
      hFLine.continuousAt)).continuousWithinAt
  intro f hf hSupport
  let a (p : E × ℝ) := (Complex.I * f p) / (Complex.I * ((V p).1 : ℂ))
  let d (p : E × ℝ) := deriv (fun s => a (p.1,s)) p.2
  obtain ⟨ha, haSupp, hdSmooth, hdSupp, _, _, hCancel⟩ := flight_frame_time_divisor hK
    (f := fun p => Complex.I * f p) (fun p hp => contDiffAt_const.mul (hf p hp))
    (fun y hy => tsupport_mul_subset_right.trans (hSupport y hy))
    (H := fun p => (V p).1) (fun p hp => (hV p hp).fst) hpos
  have haV (x : Ξ) (s : ℝ) (hs : s ∈ Icc 0 T) : a (q x,s) * ((V (q x,s)).1 : ℂ) = f (q x,s) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      _ = a (q x,s) * (Complex.I * ((V (q x,s)).1 : ℂ)) := by ring
      _ = _ := (hCancel (q x) (hq x) s hs).2
  obtain ⟨D₁, hD₁, hBound₁⟩ := hBaseW.2 d hdSmooth hdSupp
  obtain ⟨D₂, hD₂, hBound₂⟩ := hBaseC.2 a ha haSupp
  obtain ⟨D₃, hD₃, hBound₃⟩ := hSpaceW.2 a ha haSupp
  refine ⟨D₁ + D₂ + D₃, add_nonneg (add_nonneg hD₁ hD₂) hD₃, fun x => ?_⟩
  let T₀ (s : ℝ) := (J (q x,s)).1
  let Y (s : ℝ) := (J (q x,s)).2
  let α (s : ℝ) := w x * (a (q x,s) * φ x s)
  let b (s : ℝ) := α s * ((deriv T₀ s : ℝ) : ℂ)
  let β (s : ℝ) := b s / ((deriv T₀ s : ℝ) : ℂ)
  let u₁ (s : ℝ) := d (q x,s) * (w x * (φ x s * F x (J (q x,s))))
  let u₂ (s : ℝ) := a (q x,s) * ((w x * c x) * (φ x s * F x (J (q x,s))))
  let u₃ (s : ℝ) := a (q x,s) * (w x * (φ x s *
    fderiv ℝ (F x) (J (q x,s)) (0,(V (q x,s)).2)))
  have hT₀ (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiffAt ℝ 2 T₀ s :=
    (hJLine x s hs).fst.of_le (by simp)
  have hY (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiffAt ℝ 1 Y s :=
    (hJLine x s hs).snd.of_le (by simp)
  have hTDeriv (s : ℝ) (hs : s ∈ Icc 0 T) : deriv T₀ s = (V (q x,s)).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt s (hd x s hs)).deriv
  have hYDeriv (s : ℝ) (hs : s ∈ Icc 0 T) : deriv Y s = (V (q x,s)).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt s (hd x s hs)).deriv
  have hTPos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < deriv T₀ s :=
    (hTDeriv s hs).symm ▸ hpos (q x,s) ⟨hq x, hs⟩
  have haLine (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiffAt ℝ 1 (fun t => a (q x,t)) s :=
    ((ha (q x,s) ⟨hq x, hs⟩).comp s (hLine x s)).of_le (by simp)
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiffAt ℝ 1 b s := by
    have hα : ContDiffAt ℝ 1 α s :=
      contDiffAt_const.mul ((haLine s hs).mul ((hφSmooth x).contDiffAt.of_le (by simp)))
    have hDen : ContDiffAt ℝ 1 (deriv T₀) s := (hT₀ s hs).derivWithin (by decide)
    exact hα.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp s hDen)
  have ha₀ : a (q x,0) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun s : ℝ => a (q x,s))
      (fun h => lt_irrefl _ (haSupp (q x) (hq x) h).1)
  have ha₁ : a (q x,T) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun s : ℝ => a (q x,s))
      (fun h => lt_irrefl _ (haSupp (q x) (hq x) h).2)
  have hParts := flight_frame_time_parts hT (a := b) (T := T₀) (Y := Y) (F := F x)
    hb (by simp only [b, α, ha₀, zero_mul, mul_zero]) (by simp only [b, α, ha₁, zero_mul, mul_zero])
    hT₀ hTPos hY (fun s hs => (hF x s hs).of_le (by simp))
  change (∫ s in (0:ℝ)..T, b s * fderiv ℝ (F x) (J (q x,s)) (1,0)) =
    -(∫ s in (0:ℝ)..T, deriv β s * F x (J (q x,s))) -
      (∫ s in (0:ℝ)..T, β s * fderiv ℝ (F x) (J (q x,s)) (0,deriv Y s)) at hParts
  have hβ (s : ℝ) (hs : s ∈ Icc 0 T) : β =ᶠ[𝓝 s] α := by
    have hCont : ContinuousAt (deriv T₀) s :=
      ((hT₀ s hs).derivWithin (m := 0) (by decide)).continuousAt
    filter_upwards [hCont.eventually_ne (hTPos s hs).ne'] with t ht
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ht)
  have hαDeriv (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt α
      (d (q x,s) * (w x * φ x s) + a (q x,s) * ((w x * c x) * φ x s)) s := by
    have hSlice := (haLine s hs).differentiableAt_one.hasDerivAt
    convert (hSlice.mul (hφ x s)).const_mul (w x) using 1
    dsimp only [d]
    ring
  have hLeft : (∫ s in (0:ℝ)..T, b s * fderiv ℝ (F x) (J (q x,s)) (1,0)) =
      ∫ s in (0:ℝ)..T, f (q x,s) * (w x * (φ x s * fderiv ℝ (F x) (J (q x,s)) (1,0))) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT.le] at hs
    dsimp only [b, α]
    rw [hTDeriv s hs]
    calc
      _ = (a (q x,s) * ((V (q x,s)).1 : ℂ)) *
          (w x * (φ x s * fderiv ℝ (F x) (J (q x,s)) (1,0))) := by ring
      _ = _ := by rw [haV x s hs]
  have hAmplitude : (∫ s in (0:ℝ)..T, deriv β s * F x (J (q x,s))) =
      ∫ s in (0:ℝ)..T, u₁ s + u₂ s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT.le] at hs
    change deriv β s * F x (J (q x,s)) = u₁ s + u₂ s
    rw [(hβ s hs).deriv_eq, (hαDeriv s hs).deriv]
    dsimp only [u₁, u₂]
    ring
  have hSpatial : (∫ s in (0:ℝ)..T, β s * fderiv ℝ (F x) (J (q x,s)) (0,deriv Y s)) =
      ∫ s in (0:ℝ)..T, u₃ s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT.le] at hs
    change β s * fderiv ℝ (F x) (J (q x,s)) (0,deriv Y s) = u₃ s
    rw [(hβ s hs).eq_of_nhds, hYDeriv s hs]
    dsimp only [α, u₃]
    ring
  have hTest (g : E × ℝ → ℂ) (hg : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ g p) :
      ContinuousOn (fun s => g (q x,s)) (Icc 0 T) := fun s hs =>
    ((hg (q x,s) ⟨hq x, hs⟩).comp s (hLine x s)).continuousAt.continuousWithinAt
  have hInt₁ : IntervalIntegrable u₁ volume 0 T :=
    ((hTest d hdSmooth).mul (hBaseW.1 x)).intervalIntegrable_of_Icc hT.le
  have hInt₂ : IntervalIntegrable u₂ volume 0 T :=
    ((hTest a ha).mul (hBaseC.1 x)).intervalIntegrable_of_Icc hT.le
  rw [hLeft, hAmplitude, hSpatial, intervalIntegral.integral_add hInt₁ hInt₂] at hParts
  change ‖∫ s in (0:ℝ)..T, f (q x,s) * (w x * (φ x s * fderiv ℝ (F x) (J (q x,s)) (1,0)))‖ ≤ _
  rw [hParts]
  calc
    _ ≤ ‖(∫ s in (0:ℝ)..T, u₁ s) + (∫ s in (0:ℝ)..T, u₂ s)‖ +
        ‖∫ s in (0:ℝ)..T, u₃ s‖ := by
      simpa only [norm_neg] using norm_sub_le
        (-((∫ s in (0:ℝ)..T, u₁ s) + (∫ s in (0:ℝ)..T, u₂ s))) (∫ s in (0:ℝ)..T, u₃ s)
    _ ≤ (‖∫ s in (0:ℝ)..T, u₁ s‖ + ‖∫ s in (0:ℝ)..T, u₂ s‖) +
        ‖∫ s in (0:ℝ)..T, u₃ s‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ D₁ * ((l x)⁻¹)^n + D₂ * ((l x)⁻¹)^n + D₃ * ((l x)⁻¹)^n :=
      add_le_add (add_le_add (hBound₁ x) (hBound₂ x)) (hBound₃ x)
    _ = _ := by simp only [add_mul]

end QG.Scalar.Fields
