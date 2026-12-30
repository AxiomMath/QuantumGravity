import QG.Scalar.Geometry.Flow.ScaleGradient

/-! Smoothness of the physical Hessian acting on smooth parameter families. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

private theorem contDiff_linearization_translate {y v : Amp} (hy : inBall G.radius y)
    (hs : SmoothEnergy y) (hv : SmoothEnergy v) (n : ℕ) :
    ContDiff ℝ n (fun x : Space3 => coordinates 2 (DS.translate x (G.linearization y v))) := by
  let P := physicalRiesz ∘ G.load
  let Y (x : Space3) := coordinates 2 (DS.translate x y)
  let V (x : Space3) := coordinates 2 (DS.translate x v)
  have hb (x : Space3) : inBall G.radius (DS.translate x y) :=
    ⟨X_translate hy.1 x, by rw [xNorm_translate]; exact hy.2⟩
  have he : (fun x : Space3 => coordinates 2 (DS.translate x (G.linearization y v))) =
      fun x => fderiv ℝ P (Y x) (V x) := by
    funext x
    change coordinates 2 (DS.translate x (G.linearization y v)) =
      fderiv ℝ P (coordinates 2 (DS.translate x y)) (coordinates 2 (DS.translate x v))
    rw [← G.coordinates_linearization (hb x)]
    exact (SmallBranch.coordinates_congr (G.linearization_X _ _) (X_translate (G.linearization_X _ _) _)
      (G.linearization_translate hy (hv 2) x)).symm
  rw [he]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have ha : AnalyticAt ℝ P (Y x) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem (hb x)))
  exact (ha.fderiv.contDiffAt.comp x (contDiff_coordinates_translate hs 2 n).contDiffAt).clm_apply
    (contDiff_coordinates_translate hv 2 n).contDiffAt

/-- The physical linearization maps smooth energy directions to smooth
energy at every base point of the small smooth ball. -/
theorem linearization_smoothEnergy {y v : Amp} (hy : inBall G.radius y)
    (hs : SmoothEnergy y) (hv : SmoothEnergy v) : SmoothEnergy (G.linearization y v) :=
  smoothEnergy_of_spatialWord (fun _ a =>
    (spatialWord_of_contDiff (G.linearization_X _ _) (G.contDiff_linearization_translate hy hs hv) a).1)

theorem linearization_coordinates_succ (m : ℕ) {y v : Amp} (hy : inBall G.radius y)
    (hs : SmoothEnergy y) (hv : SmoothEnergy v) :
    coordinates (2 + m) (G.linearization y v) =
      fderiv ℝ (G.gradScale m) (coordinates (2 + m) y) (coordinates (2 + m) v) := by
  let q := 2 + m
  let L := scaleDrop m
  let P := physicalRiesz ∘ G.load
  have hq : AnalyticAt ℝ (G.gradScale m) (coordinates q y) := by
    apply G.gradScale_analyticAt
    change L (coordinates q y) ∈ _
    rw [scaleDrop_coordinates m hs]
    exact G.coordinates_mem hy
  have hP : AnalyticAt ℝ P (coordinates 2 y) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hline (p : ℕ) : HasDerivAt (fun t : ℝ => coordinates p y + t • coordinates p v)
      (coordinates p v) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates p v)).const_add (coordinates p y)
  have hdq := hq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline q) (by simp)
  have hD : HasDerivAt
      (fun t : ℝ => L (G.gradScale m (coordinates q y + t • coordinates q v)))
      (L (fderiv ℝ (G.gradScale m) (coordinates q y) (coordinates q v))) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hdq
  have hd₂ : HasDerivAt (fun t : ℝ => P (coordinates 2 y + t • coordinates 2 v))
      (coordinates 2 (G.linearization y v)) 0 := by
    rw [G.coordinates_linearization hy]
    exact hP.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 2) (by simp)
  have hsame : (fun t : ℝ => L (G.gradScale m (coordinates q y + t • coordinates q v))) =ᶠ[𝓝 0]
      (fun t => P (coordinates 2 y + t • coordinates 2 v)) := by
    filter_upwards [energy_ray_ball hy (hv 2)] with t ht
    have hlineS : SmoothEnergy (y + t • v) := fun p => x_add (hs p) (x_smul t (hv p))
    have he (p : ℕ) : coordinates p (y + t • v) = coordinates p y + t • coordinates p v := by
      rw [coordinates_add (hs p) (x_smul t (hv p)), coordinates_smul t (hv p)]
    rw [← he q, G.gradScale_coordinates m ht hlineS,
      scaleDrop_coordinates m (G.grad_smoothEnergy ht hlineS), ← he 2]
    exact coordinates_loadAmplitude _
  apply scaleDrop_injective m
  rw [scaleDrop_coordinates m (G.linearization_smoothEnergy hy hs hv)]
  exact (hD.unique (hd₂.congr_of_eventuallyEq hsame)).symm

/-- The physical linearization preserves the common parameter regularity of
the base and direction in all weighted Fourier coordinates. -/
theorem contDiffOn_linearization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {l : ℕ∞ω} {y v : E → Amp}
    (hy : ∀ x ∈ U, inBall G.radius (y x) ∧ SmoothEnergy (y x))
    (hv : ∀ x ∈ U, SmoothEnergy (v x))
    (hd : ∀ m : ℕ, ContDiffOn ℝ l (coordinates m ∘ y) U)
    (he : ∀ m : ℕ, ContDiffOn ℝ l (coordinates m ∘ v) U) (m : ℕ) :
    ContDiffOn ℝ l (fun x => coordinates m (G.linearization (y x) (v x))) U := by
  let q := 2 + m
  let Y : E → Phase := coordinates q ∘ y
  let V : E → Phase := coordinates q ∘ v
  let O : Set Phase := (scaleDrop m) ⁻¹' Metric.ball 0 G.radius
  let D : Phase → Phase →L[ℝ] Phase := fderiv ℝ (G.gradScale m)
  have hA : AnalyticOnNhd ℝ D O := fun z hz => (G.gradScale_analyticAt m hz).fderiv
  have hmap : Set.MapsTo Y U O := by
    intro x hx
    have hcoord : scaleDrop m (Y x) = coordinates 2 (y x) :=
      scaleDrop_coordinates m (hy x hx).2
    have hxball : scaleDrop m (Y x) ∈ Metric.ball (0 : Phase) G.radius := by
      rw [hcoord]
      exact G.coordinates_mem (hy x hx).1
    exact hxball
  have hY : ContDiffOn ℝ l Y U := hd q
  have hV : ContDiffOn ℝ l V U := he q
  have hD : ContDiffOn ℝ l (D ∘ Y) U := hA.contDiffOn_of_completeSpace.comp hY hmap
  have hh : ContDiffOn ℝ l (fun x => coordinates q (G.linearization (y x) (v x))) U :=
    (hD.clm_apply hV).congr
      (fun x hx => G.linearization_coordinates_succ m (hy x hx).1 (hy x hx).2 (hv x hx))
  let lower := scaleBase ∘L scaleBase
  apply (lower.contDiff.comp_contDiffOn hh).congr
  intro x hx
  let L := G.linearization (y x) (v x)
  have hS := G.linearization_smoothEnergy (hy x hx).1 (hy x hx).2 (hv x hx)
  change coordinates m L = scaleBase (scaleBase (coordinates (2 + m) L))
  rw [Nat.add_comm 2 m, ← coordinates_lower (hS (m + 2)), ← coordinates_lower (hS (m + 1))]

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
