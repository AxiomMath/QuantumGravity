import QG.Scalar.Measurements.NullFaces.Charts.SeedLowPolarConstraint

/-! The vertex-normalized inverse of the exact scalar cut read in Volume III. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel.Null (Dlow)

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- A smooth radial test on the original positive closed cut, with an
empty vertex collar. Smoothness at the marked rim is two-sided. -/
def LowCutTest (R : ℝ) (T : ℝ → ℝ) : Prop :=
  (T =ᶠ[𝓝 0] 0) ∧ ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ T r

private theorem lowCut_deriv_zero {T : ℝ → ℝ} (hT : T =ᶠ[𝓝 0] 0) :
    deriv T =ᶠ[𝓝 0] 0 := by
  simpa using hT.deriv

private theorem lowCut_integral_zero {G : ℝ → ℝ} (hG : G =ᶠ[𝓝 0] 0) :
    (fun r => ∫ s in (0 : ℝ)..r, G s) =ᶠ[𝓝 0] 0 := by
  obtain ⟨ε,hε,hB⟩ := Metric.eventually_nhds_iff.mp hG
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr
  have hSub := (convex_ball (0 : ℝ) ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hr
  have hEq := intervalIntegral.integral_congr (μ := volume)
    (show EqOn G (fun _ => (0 : ℝ)) (uIcc 0 r) from fun _ hs => hB (hSub hs))
  simpa using hEq

private theorem lowCut_integral_smooth {G : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hG : ∀ r ∈ Icc 0 R, ContDiffAt ℝ ∞ G r) :
    let P (r : ℝ) := ∫ s in (0 : ℝ)..r, G s
    ∀ r ∈ Icc 0 R, ContDiffAt ℝ ∞ P r ∧ HasDerivAt P (G r) r := by
  intro P
  have hFinite (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 R) :
      ContDiffAt ℝ n P r ∧ HasDerivAt P (G r) r := by
    let S := {r : ℝ | ContDiffAt ℝ n G r}
    have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
      (show ContDiffAt ℝ n G x from hx).eventually (by simp)
    have hSub : Icc 0 R ⊆ S := by
      intro s hs
      change ContDiffAt ℝ n G s
      exact (hG s hs).of_le (by simp)
    obtain ⟨l,hl,u,hu,hI⟩ := seedUpper_signedInterval hS hR hSub
    let I := Ioo l u
    have h0 : (0 : ℝ) ∈ I := ⟨hl,hR.trans hu⟩
    have hGt : ContDiffOn ℝ n G I := fun s hs =>
      (show ContDiffAt ℝ n G s from hI hs).contDiffWithinAt
    have hD (s : ℝ) (hs : s ∈ I) : HasDerivAt P (G s) s := by
      have hArc := (convex_Ioo l u).ordConnected.uIcc_subset h0 hs
      have hC := hGt.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs)
      exact intervalIntegral.integral_hasDerivAt_right
        (hGt.continuousOn.mono hArc).intervalIntegrable
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hGt.continuousOn s hs) hC
    have hP : ContDiffOn ℝ ((n : ℕ∞ω) + 1) P I :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
        ⟨fun s hs => (hD s hs).differentiableAt.differentiableWithinAt,
          by simp,hGt.congr fun s hs => (hD s hs).deriv⟩
    have hrI : r ∈ I := ⟨hl.trans_le hr.1,hr.2.trans_lt hu⟩
    exact ⟨(hP.contDiffAt (isOpen_Ioo.mem_nhds hrI)).of_le (by simp),hD r hrI⟩
  intro r hr
  exact ⟨contDiffAt_infty.mpr (fun n => (hFinite n r hr).1),(hFinite 0 r hr).2⟩

/-- Invert the original cut read `Dlow` with its primitive starting at
the vertex. The coefficient may vanish there. The empty target collar
makes the displayed quotient integrable with the original radial
Lebesgue measure, without any division at the vertex. -/
theorem lowCut_inverse {R : ℝ} (hR : 0 < R) {f T : ℝ → ℝ}
    (hf : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ f r ∧ f r ≠ 0)
    (hT : LowCutTest R T) :
    let Z (r : ℝ) := ∫ s in (0 : ℝ)..r, -2 * deriv T s / f s
    let Y (r : ℝ) := T r + f r * Z r
    LowCutTest R Z ∧ LowCutTest R Y ∧
      ∀ r ∈ Ioc 0 R, HasDerivAt Z (-2 * deriv T r / f r) r ∧ Dlow f Y r = T r := by
  intro Z Y
  let G (r : ℝ) := -2 * deriv T r / f r
  have hG₀ : G =ᶠ[𝓝 0] 0 := (lowCut_deriv_zero hT.1).mono fun r hr => by simp [G,hr]
  have hG (r : ℝ) (hr : r ∈ Icc 0 R) : ContDiffAt ℝ ∞ G r := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact contDiffAt_const.congr_of_eventuallyEq hG₀
    exact (contDiffAt_const.mul ((hT.2 r ⟨h,hr.2⟩).derivWithin (m := ∞) (by simp))).div
      (hf r ⟨h,hr.2⟩).1 (hf r ⟨h,hr.2⟩).2
  have hZ := lowCut_integral_smooth hR hG
  have hZ₀ : Z =ᶠ[𝓝 0] 0 := lowCut_integral_zero hG₀
  have hY₀ : Y =ᶠ[𝓝 0] 0 := (hT.1.and hZ₀).mono fun _ hr => by simp [Y,hr.1,hr.2]
  have hYC (r : ℝ) (hr : r ∈ Ioc 0 R) : ContDiffAt ℝ ∞ Y r :=
    (hT.2 r hr).add ((hf r hr).1.mul (hZ r (Ioc_subset_Icc_self hr)).1)
  refine ⟨⟨hZ₀,fun r hr => (hZ r (Ioc_subset_Icc_self hr)).1⟩,⟨hY₀,hYC⟩,?_⟩
  intro r hr
  refine ⟨(hZ r (Ioc_subset_Icc_self hr)).2,?_⟩
  let N (s : ℝ) := f s ^ 2 * Z s / 2
  have hN₀ : N =ᶠ[𝓝 0] 0 := hZ₀.mono fun _ hs => by simp [N,hs]
  have hN (s : ℝ) (hs : s ∈ Ioc 0 R) : HasDerivAt N (f s * deriv Y s) s := by
    have hFs := ((hf s hs).1.differentiableAt (by simp)).hasDerivAt
    have hTs := ((hT.2 s hs).differentiableAt (by simp)).hasDerivAt
    have hZs := (hZ s (Ioc_subset_Icc_self hs)).2
    have hYs := (hTs.add (hFs.mul hZs)).deriv
    have h := ((hFs.fun_pow 2).mul hZs).div_const 2
    apply h.congr_deriv
    change deriv Y s = _ at hYs
    rw [hYs]
    dsimp only [G]
    field_simp [(hf s hs).2]
    ring
  have hContN : ContinuousOn N (Icc 0 r) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      exact (continuousAt_const.congr_of_eventuallyEq hN₀).continuousWithinAt
    exact (hN s ⟨h,hs.2.trans hr.2⟩).continuousAt.continuousWithinAt
  have hContG : ContinuousOn (fun s => f s * deriv Y s) (Icc 0 r) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      apply ContinuousAt.continuousWithinAt
      apply (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 from continuousAt_const).congr_of_eventuallyEq
      exact (lowCut_deriv_zero hY₀).mono fun _ ht => by simp [ht]
    have hs' : s ∈ Ioc 0 R := ⟨h,hs.2.trans hr.2⟩
    exact ((hf s hs').1.continuousAt.mul
      ((hYC s hs').derivWithin (m := 0) (by simp)).continuousAt).continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hContN
    (fun s hs => hN s ⟨hs.1,hs.2.le.trans hr.2⟩)
    (hContG.intervalIntegrable_of_Icc hr.1.le)
  rw [hN₀.eq_of_nhds, Pi.zero_apply, sub_zero] at hI
  unfold Dlow
  rw [hI]
  dsimp [Y,N]
  field_simp [(hf r hr).2]
  ring

/-- Invert the composed dipole read and recover the two radial gauge
coordinates in the original basis. The identity for `w'` is the dipole
constraint on the actual face. -/
theorem lowCut_dipole_inverse {R : ℝ} (hR : 0 < R) {C G W m T : ℝ → ℝ}
    (hC : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ C r ∧ C r ≠ 0)
    (hG : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ G r)
    (hW : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ W r ∧ W r ≠ 0)
    (hLaw : ∀ r ∈ Ioc 0 R, HasDerivAt W
      (C r * deriv G r - deriv C r * G r + m r * C r ^ 2) r)
    (hT : LowCutTest R T) :
    let f := fun r => -W r / C r
    ∃ H ζ₁ ζ₂ : ℝ → ℝ, LowCutTest R H ∧ LowCutTest R ζ₁ ∧ LowCutTest R ζ₂ ∧
      ∀ r ∈ Ioc 0 R,
        Dlow f (Dlow C H) r = T r ∧ H r = T r + C r * ζ₁ r + G r * ζ₂ r ∧
        HasDerivAt ζ₁ (m r * ζ₂ r - G r / C r * (2 * C r * deriv T r / W r)) r ∧
        HasDerivAt ζ₂ (2 * C r * deriv T r / W r) r := by
  intro f
  have hf (r : ℝ) (hr : r ∈ Ioc 0 R) : ContDiffAt ℝ ∞ f r ∧ f r ≠ 0 :=
    ⟨(hW r hr).1.neg.div (hC r hr).1 (hC r hr).2,
      div_ne_zero (neg_ne_zero.mpr (hW r hr).2) (hC r hr).2⟩
  let ζ₂ (r : ℝ) := ∫ s in (0 : ℝ)..r, -2 * deriv T s / f s
  let Y (r : ℝ) := T r + f r * ζ₂ r
  let Z₁ (r : ℝ) := ∫ s in (0 : ℝ)..r, -2 * deriv Y s / C s
  let H (r : ℝ) := Y r + C r * Z₁ r
  let A (r : ℝ) := (f r - G r) / C r
  let ζ₁ (r : ℝ) := Z₁ r + A r * ζ₂ r
  obtain ⟨hζ₂,hY,hReadY⟩ := lowCut_inverse hR hf hT
  obtain ⟨hZ₁,hH,hReadH⟩ := lowCut_inverse hR hC hY
  have hA (r : ℝ) (hr : r ∈ Ioc 0 R) : ContDiffAt ℝ ∞ A r :=
    ((hf r hr).1.sub (hG r hr)).div (hC r hr).1 (hC r hr).2
  have hζ₁ : LowCutTest R ζ₁ :=
    ⟨(hZ₁.1.and hζ₂.1).mono (fun r hr => by
        change Z₁ r = 0 ∧ ζ₂ r = 0 at hr
        simp [ζ₁,hr.1,hr.2]),
      fun r hr => (hZ₁.2 r hr).add ((hA r hr).mul (hζ₂.2 r hr))⟩
  refine ⟨H,ζ₁,ζ₂,hH,hζ₁,hζ₂,?_⟩
  intro r hr
  have hc := (hC r hr).2
  have hw := (hW r hr).2
  have hfc := (hf r hr).2
  have hCr := ((hC r hr).1.differentiableAt (by simp)).hasDerivAt
  have hGr := ((hG r hr).differentiableAt (by simp)).hasDerivAt
  have hFr : HasDerivAt f (deriv f r) r := ((hf r hr).1.differentiableAt (by simp)).hasDerivAt
  have hT' := ((hT.2 r hr).differentiableAt (by simp)).hasDerivAt
  have hζ₂' : HasDerivAt ζ₂ (-2 * deriv T r / f r) r := (hReadY r hr).1
  have hY' : HasDerivAt Y (deriv T r + (deriv f r * ζ₂ r + f r * (-2 * deriv T r / f r))) r :=
    hT'.add (hFr.mul hζ₂')
  have hZ₁' : HasDerivAt Z₁ (-2 * deriv Y r / C r) r := (hReadH r hr).1
  have hFr' : deriv f r = (-(C r * deriv G r - deriv C r * G r + m r * C r ^ 2) * C r -
      (-W r) * deriv C r) / C r ^ 2 :=
    ((hLaw r hr).neg.div hCr hc).deriv
  have hAr : HasDerivAt A (2 * deriv f r / C r + m r) r := by
    apply ((hFr.sub hGr).div hCr hc).congr_deriv
    simp only [Pi.sub_apply]
    rw [hFr']
    dsimp only [f]
    field_simp [hc]
    ring
  have hYat : ∀ s ∈ Ioc 0 R, Dlow f Y s = T s := fun s hs => (hReadY s hs).2
  have hHat : ∀ s ∈ Ioc 0 R, Dlow C H s = Y s := fun s hs => (hReadH s hs).2
  refine ⟨?_,?_,?_,?_⟩
  · -- Only interior derivatives contribute to the outer read.
    have hI : (∫ s in (0 : ℝ)..r, f s * deriv (Dlow C H) s) =
        ∫ s in (0 : ℝ)..r, f s * deriv Y s := by
      refine intervalIntegral.integral_congr_Ioo_of_le hr.1.le ?_
      intro s hs
      have hEq : Dlow C H =ᶠ[𝓝 s] Y := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
        exact hHat y ⟨hy.1,hy.2.le.trans hr.2⟩
      exact congrArg (fun q : ℝ => f s * q) hEq.deriv_eq
    calc
      Dlow f (Dlow C H) r = Dlow f Y r := by
        change Dlow C H r - 2 / f r * (∫ s in (0 : ℝ)..r, f s * deriv (Dlow C H) s) =
          Y r - 2 / f r * (∫ s in (0 : ℝ)..r, f s * deriv Y s)
        rw [hHat r hr,hI]
      _ = T r := hYat r hr
  · dsimp only [H,Y,ζ₁,A]
    field_simp [hc]
    ring
  · apply (hZ₁'.add (hAr.mul hζ₂')).congr_deriv
    rw [hY'.deriv]
    have hζval : -2 * deriv T r / f r = 2 * C r * deriv T r / W r := by
      dsimp only [f]
      field_simp [hc,hw]
    rw [← hζval]
    dsimp only [A]
    field_simp [hc,hfc]
    ring
  · apply hζ₂'.congr_deriv
    dsimp only [f]
    field_simp [hc,hw]

end QG.Scalar.Laboratory
