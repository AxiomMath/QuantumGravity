import QG.Canonical.Stations
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform derivative bounds and transfer of fixed compact powered footprints. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology NNReal

namespace QG.Scalar.Measurements.Stations

open QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

/-- Any compact convex subset of a jointly smooth open chart has a single
Lipschitz constant for the original map. -/
theorem pilotCompact_lipschitzOnWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X U : Set E} (hX : IsCompact X) (hConv : Convex ℝ X) (hU : IsOpen U) (hIn : X ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ 1 f U) :
    ∃ L : ℝ≥0, LipschitzOnWith L f X := by
  have hD := hf.continuousOn_fderivWithin hU.uniqueDiffOn (by norm_num)
  obtain ⟨M,hM⟩ := hX.bddAbove_image (hD.norm.mono hIn)
  let L : ℝ≥0 := ⟨max 0 M,le_max_left _ _⟩
  refine ⟨L,Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hIn hx))).differentiableAt one_ne_zero) ?_ hConv⟩
  intro x hx
  change ‖fderiv ℝ f x‖ ≤ max 0 M
  rw [← fderivWithin_of_isOpen hU (hIn hx)]
  exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)

/-- A Lipschitz radius comparison spends at most one eighth of the launch
depth when the predictions are within a small multiple of the inverse resolution. -/
theorem pilotGrazing_faceError {X : Set (Param × ℝ)} {R : Param × ℝ → ℝ} {A : ℝ≥0}
    (hLip : LipschitzOnWith A R X) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ a > 0, ∀ {N : ℕ} {β θ : Param} {t : ℝ}, (β,t) ∈ X → (θ,t) ∈ X →
      dist β θ ≤ a / N → |R (β,t) - R (θ,t)| ≤ depth / (8*N) := by
  let a := depth / (8 * ((A : ℝ) + 1))
  have hDen : 0 < (A : ℝ) + 1 := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : (A : ℝ) * a ≤ depth / 8 := by
    have hEq : ((A : ℝ) + 1) * a = depth / 8 := by dsimp [a]; field_simp
    linarith
  refine ⟨a,ha,?_⟩
  intro N β θ t hβ hθ hDist
  have h := hLip.dist_le_mul (β,t) hβ (θ,t) hθ
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
  calc
    _ ≤ (A : ℝ) * (a / N) := h.trans (mul_le_mul_of_nonneg_left hDist A.coe_nonneg)
    _ = ((A : ℝ) * a) / N := by ring
    _ ≤ (depth / 8) / N := div_le_div_of_nonneg_right hA (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A footprint fitting the actual diamond fits the actual prior collar
with the same clearance, disk and radial face data. -/
theorem pilotGrazing_fit_collar {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H} (β : P.box)
    (i : Fin 5) {width : ℝ} {dates : Set ℝ} {Y : ℝ → Set Space3}
    (hFit : StationPlacement.fits (P.D β.val) (P.D β.val).domain (Ioc 0 (P.D β.val).rim)
      (P.disks i) width dates Y) :
    StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim)
      (P.disks i) width dates Y := by
  have hDomain : (P.D β.val).domain ⊆ P.collar :=
    subset_closure.trans (P.common.choose_spec.choose_spec.2.2 β.val β.property).2.2.1
  obtain ⟨ε,hε,hBody⟩ := hFit
  refine ⟨ε,hε,?_⟩
  intro t ht
  refine ⟨(hBody t ht).1,?_⟩
  intro q hq
  obtain ⟨hIn,hRest⟩ := (hBody t ht).2 hq
  exact ⟨hIn.trans hDomain,hRest⟩

end QG.Scalar.Measurements.Stations
