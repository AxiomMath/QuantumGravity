import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial

/-! Time primitives for the covector that normalizes the flat observer axis. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def flatFaceAxisIntegral (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

private theorem flatFaceAxisIntegral_smooth {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {m : ℕ} {f : ℝ → ℝ} (h : ContDiffOn ℝ m f I) :
    ContDiffOn ℝ m (flatFaceAxisIntegral f) I :=
  QG.Scalar.Geometry.Dirichlet.contDiffOn_signedParameterIntegral hI hI hc
    (h.comp contDiffOn_snd (fun _ hp => hp.2)) contDiffOn_const contDiffOn_id (fun _ _ => h0)
    (mapsTo_id _)

private theorem flatFaceAxisIntegral_deriv {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {f : ℝ → ℝ} (h : ContinuousOn f I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (flatFaceAxisIntegral f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((h.mono (hc.uIcc_subset h0 ht)).intervalIntegrable)
    (h.stronglyMeasurableAtFilter hI t ht) (h.continuousAt (hI.mem_nhds ht))

private def flatFaceAxisSkew (S : Axis → ℝ → Tensor) (i j : Axis) (t : ℝ) : ℝ :=
  flatFaceAxisIntegral (fun t => (S i t 0 j.succ-S j t 0 i.succ)/2) t

private theorem flatFaceAxisSkew_swap (S : Axis → ℝ → Tensor) (i j : Axis) (t : ℝ) :
    flatFaceAxisSkew S j i t = -flatFaceAxisSkew S i j t := by
  unfold flatFaceAxisSkew flatFaceAxisIntegral
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s _
  ring

/-- Linear spatial coefficients of the Minkowski-lowered displacement. -/
def flatFaceAxisB (H : ℝ → Tensor) (S : Axis → ℝ → Tensor) (i : Index) (j : Axis) : ℝ → ℝ :=
  Fin.cases (flatFaceAxisIntegral (fun t => -S j t 0 0/2))
    (fun k t => -H t k.succ j.succ/2 + flatFaceAxisSkew S k j t) i

/-- Axis values of the Minkowski-lowered displacement. -/
def flatFaceAxisA (H : ℝ → Tensor) (S : Axis → ℝ → Tensor) (i : Index) : ℝ → ℝ :=
  Fin.cases (flatFaceAxisIntegral (fun t => -H t 0 0/2))
    (fun j => flatFaceAxisIntegral (fun t => -H t 0 j.succ-flatFaceAxisB H S 0 j t)) i

/-- Symmetric quadratic spatial coefficients of the lowered displacement. -/
def flatFaceAxisC (H : ℝ → Tensor) (S : Axis → ℝ → Tensor) (i : Index) (j k : Axis)
    (t : ℝ) : ℝ :=
  Fin.cases (-S k t 0 j.succ-deriv (flatFaceAxisB H S j.succ k) t)
    (fun l => -(S j t l.succ k.succ+S k t l.succ j.succ-S l t j.succ k.succ)/2) i

private theorem flatFaceAxisB_smooth {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {H : ℝ → Tensor} {S : Axis → ℝ → Tensor} {m : ℕ}
    (hH : ∀ i j, ContDiffOn ℝ m (fun t => H t i j) I)
    (hS : ∀ k i j, ContDiffOn ℝ m (fun t => S k t i j) I) (i : Index) (j : Axis) :
    ContDiffOn ℝ m (flatFaceAxisB H S i j) I := by
  cases i using Fin.cases with
  | zero => exact flatFaceAxisIntegral_smooth hI hc h0 ((hS j 0 0).neg.div_const 2)
  | succ i =>
    exact ((hH i.succ j.succ).neg.div_const 2).add
      (flatFaceAxisIntegral_smooth hI hc h0 (((hS i 0 j.succ).sub (hS j 0 i.succ)).div_const 2))

theorem flatFaceAxisCoefficients_smooth {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {H : ℝ → Tensor} {S : Axis → ℝ → Tensor} {m : ℕ}
    (hH : ∀ i j, ContDiffOn ℝ (m+1 : ℕ) (fun t => H t i j) I)
    (hS : ∀ k i j, ContDiffOn ℝ (m+1 : ℕ) (fun t => S k t i j) I)
    (i : Index) (j k : Axis) :
    ContDiffOn ℝ m (flatFaceAxisA H S i) I ∧
    ContDiffOn ℝ m (flatFaceAxisB H S i j) I ∧
    ContDiffOn ℝ m (flatFaceAxisC H S i j k) I := by
  have hn : (↑m : ℕ∞ω) ≤ (↑(m+1) : ℕ∞ω) := by norm_cast; omega
  have hH₀ (a b : Index) := (hH a b).of_le hn
  have hS₀ (l : Axis) (a b : Index) := (hS l a b).of_le hn
  have hB := flatFaceAxisB_smooth hI hc h0 hH₀ hS₀
  refine ⟨?_, hB i j,?_⟩
  · cases i using Fin.cases with
    | zero => exact flatFaceAxisIntegral_smooth hI hc h0 ((hH₀ 0 0).neg.div_const 2)
    | succ i => exact flatFaceAxisIntegral_smooth hI hc h0 ((hH₀ 0 i.succ).neg.sub (hB 0 i))
  · cases i using Fin.cases with
    | zero =>
      have hdb := (flatFaceAxisB_smooth hI hc h0 hH hS j.succ k).fderiv_of_isOpen hI
        (m := m) (by norm_cast)
      exact (hS₀ k 0 j.succ).neg.sub (hdb.clm_apply contDiffOn_const)
    | succ i =>
      exact ((((hS₀ j i.succ k.succ).add (hS₀ k i.succ j.succ)).sub
        (hS₀ i j.succ k.succ)).neg.div_const 2)

private theorem flatFaceAxisB_deriv {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {H : ℝ → Tensor} {S : Axis → ℝ → Tensor} {t : ℝ} (ht : t ∈ I)
    (hH : ∀ i j, ContDiffOn ℝ 1 (fun t => H t i j) I)
    (hS : ∀ a i j, ContinuousOn (fun t => S a t i j) I) (j k : Axis) :
    deriv (flatFaceAxisB H S j.succ k) t =
      -(deriv (fun t => H t j.succ k.succ) t)/2+(S j t 0 k.succ-S k t 0 j.succ)/2 := by
  have hHD := ((hH j.succ k.succ).contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero
  have hSd := flatFaceAxisIntegral_deriv hI hc h0
    (((hS j 0 k.succ).sub (hS k 0 j.succ)).div_const 2) ht
  exact ((hHD.hasDerivAt.neg.div_const 2).add hSd).deriv

/-- The time primitives solve the axis cancellation equations, including
the mixed quadratic coefficient symmetry. Here H is the Cartesian
axis value and S stores its three first spatial derivatives. -/
theorem flatFaceAxisCoefficients_cancel {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {H : ℝ → Tensor} {S : Axis → ℝ → Tensor} {t : ℝ} (ht : t ∈ I)
    (hH : ∀ i j, ContDiffOn ℝ 1 (fun t => H t i j) I)
    (hS : ∀ a i j, ContDiffOn ℝ 1 (fun t => S a t i j) I)
    (hsH : ∀ t ∈ I, (H t).IsSymm) (hsS : ∀ k, (S k t).IsSymm)
    (i j k : Axis) :
    H t 0 0+2*deriv (flatFaceAxisA H S 0) t = 0 ∧
    H t 0 i.succ+deriv (flatFaceAxisA H S i.succ) t+flatFaceAxisB H S 0 i t = 0 ∧
    H t i.succ j.succ+flatFaceAxisB H S i.succ j t+flatFaceAxisB H S j.succ i t = 0 ∧
    S k t 0 0+2*deriv (flatFaceAxisB H S 0 k) t = 0 ∧
    S k t 0 i.succ+deriv (flatFaceAxisB H S i.succ k) t+flatFaceAxisC H S 0 i k t = 0 ∧
    S k t i.succ j.succ+flatFaceAxisC H S i.succ j k t+flatFaceAxisC H S j.succ i k t = 0 ∧
    ∀ a, flatFaceAxisC H S a j k t = flatFaceAxisC H S a k j t := by
  have hd := @flatFaceAxisIntegral_deriv I hI hc h0
  have hB := flatFaceAxisB_smooth hI hc h0 hH hS
  have h0A : HasDerivAt (flatFaceAxisA H S 0) (-H t 0 0/2) t := hd ((hH 0 0).continuousOn.neg.div_const 2) ht
  have hiA : HasDerivAt (flatFaceAxisA H S i.succ) (-H t 0 i.succ-flatFaceAxisB H S 0 i t) t := hd ((hH 0 i.succ).continuousOn.neg.sub (hB 0 i).continuousOn) ht
  have hkB : HasDerivAt (flatFaceAxisB H S 0 k) (-S k t 0 0/2) t := hd ((hS k 0 0).continuousOn.neg.div_const 2) ht
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h0A.deriv]
    ring
  · rw [hiA.deriv]
    ring
  · simp only [flatFaceAxisB, Fin.cases_succ, flatFaceAxisSkew_swap S i j t,
      (hsH t ht).apply j.succ i.succ]
    ring
  · rw [hkB.deriv]
    ring
  · simp only [flatFaceAxisC, Fin.cases_zero]
    ring
  · simp only [flatFaceAxisC, Fin.cases_succ, (hsS k).apply j.succ i.succ]
    ring
  · intro a
    cases a using Fin.cases with
    | zero =>
      have he : (fun s => H s j.succ k.succ) =ᶠ[𝓝 t] fun s => H s k.succ j.succ := by
        filter_upwards [hI.mem_nhds ht] with s hs
        exact (hsH s hs).apply k.succ j.succ
      simp only [flatFaceAxisC, Fin.cases_zero,
        flatFaceAxisB_deriv hI hc h0 ht hH (fun a i j => (hS a i j).continuousOn), he.deriv_eq]
      ring
    | succ a =>
      simp only [flatFaceAxisC, Fin.cases_succ, (hsS a).apply k.succ j.succ]
      ring

end QG.Scalar.Laboratory
