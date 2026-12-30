import QG.Scalar.Fields.Flight.Ward.FlightFrameWardHarmonic

/-! Spherical derivatives are smooth-coefficient combinations of ambient harmonic jets. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory Barriers

set_option autoImplicit false

def FlightFrameWardMultiplier (f : ModeIndex → Function3) : Prop :=
  ∃ g : Option (Axis × Option Axis) → Function3, (∀ d, ContDiff ℝ ∞ (g d)) ∧
    ∀ (j : ModeIndex) (n : Angle), f j n.val =
      ∑ d, g d n.val * flightFrameWardHarmonic j d n.val

private theorem wardMultiplier_congr {f g : ModeIndex → Function3}
    (hf : FlightFrameWardMultiplier f) (he : ∀ (j : ModeIndex) (n : Angle), g j n.val = f j n.val) :
    FlightFrameWardMultiplier g := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨a, ha, fun j n => (he j n).trans (h j n)⟩

private theorem wardMultiplier_sum {ι : Type} [Fintype ι] {f : ι → ModeIndex → Function3}
    (hf : ∀ i, FlightFrameWardMultiplier (f i)) :
    FlightFrameWardMultiplier (fun j x => ∑ i, f i j x) := by
  choose g hg he using hf
  refine ⟨fun d x => ∑ i, g i d x, fun d => ContDiff.sum fun i _ => hg i d, ?_⟩
  intro j n
  simp_rw [he, Finset.sum_mul]
  exact Finset.sum_comm

private theorem wardMultiplier_mul {f : ModeIndex → Function3} {g : Function3}
    (hg : ContDiff ℝ ∞ g) (hf : FlightFrameWardMultiplier f) :
    FlightFrameWardMultiplier (fun j x => g x * f j x) := by
  obtain ⟨a, ha, h⟩ := hf
  refine ⟨fun d x => g x * a d x, fun d => hg.mul (ha d), ?_⟩
  intro j n
  change g n.val * f j n.val =
    ∑ d, (g n.val * a d n.val) * flightFrameWardHarmonic j d n.val
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _).symm

private theorem wardMultiplier_sub {f g : ModeIndex → Function3}
    (hf : FlightFrameWardMultiplier f) (hg : FlightFrameWardMultiplier g) :
    FlightFrameWardMultiplier (fun j x => f j x - g j x) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, k⟩ := hg
  refine ⟨fun d x => a d x - b d x, fun d => (ha d).sub (hb d), ?_⟩
  intro j n
  simp only [h, k, sub_mul, Finset.sum_sub_distrib]

private theorem wardMultiplier_jet (d : Option (Axis × Option Axis)) :
    FlightFrameWardMultiplier (fun j => flightFrameWardHarmonic j d) := by
  classical
  refine ⟨fun e _ => if e = d then 1 else 0, fun _ => contDiff_const, ?_⟩
  intro j n
  simp

private def wardProject (i k : Axis) (x : Space3) : ℝ := kr i k - x i * x k

private theorem wardCoordinate_smooth (i : Axis) : ContDiff ℝ ∞ (fun x : Space3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem wardProject_smooth (i k : Axis) : ContDiff ℝ ∞ (wardProject i k) :=
  contDiff_const.sub ((wardCoordinate_smooth i).mul (wardCoordinate_smooth k))

private theorem wardProject_on_angle (n : Angle) (i k : Axis) :
    Project n.val i k = wardProject i k n.val := by
  simp [Project, wardProject, mem_sphere_zero_iff_norm.mp n.property]

private theorem wardCross_smooth (i k : Axis) : ContDiff ℝ ∞ (fun x : Space3 => crossMatrix x i k) := by
  fin_cases i <;> fin_cases k <;> simp [crossMatrix] <;>
    first | exact contDiff_const | exact wardCoordinate_smooth _ | exact (wardCoordinate_smooth _).neg

theorem flight_frame_ward_multiplier :
    FlightFrameWardMultiplier (fun j => modes.atMode j) ∧
    (∀ i : Axis, FlightFrameWardMultiplier (fun j n => sphereGradient (modes.atMode j) n i)) ∧
    (∀ i : Axis, FlightFrameWardMultiplier (fun j n => oddCurl (modes.atMode j) n i)) ∧
    (∀ i k : Axis, FlightFrameWardMultiplier (fun j n => sphereHess (modes.atMode j) n i k)) := by
  have hGradient (i : Axis) :
      FlightFrameWardMultiplier (fun j n => sphereGradient (modes.atMode j) n i) := by
    apply wardMultiplier_congr (wardMultiplier_sum fun a : Axis =>
      wardMultiplier_mul (wardProject_smooth i a) (wardMultiplier_jet (some (a,none))))
    intro j n
    change (∑ a : Axis, Project n.val i a * partialD (modes.atMode j) a n.val) = _
    simp only [wardProject_on_angle, flightFrameWardHarmonic]
  refine ⟨wardMultiplier_jet none, hGradient, ?_, ?_⟩
  · intro i
    apply wardMultiplier_congr (wardMultiplier_sum fun a : Axis =>
      wardMultiplier_mul (wardCross_smooth i a).neg (hGradient a))
    intro j n
    change (∑ a : Axis, (-crossMatrix n.val) i a * sphereGradient (modes.atMode j) n.val a) = _
    simp only [Matrix.neg_apply]
  · intro i k
    have hLeft (a b : Axis) : FlightFrameWardMultiplier (fun j n =>
        ∑ c : Axis, wardProject a c n * flightFrameWardHarmonic j (some (c,some b)) n) :=
      wardMultiplier_sum fun c : Axis =>
        wardMultiplier_mul (wardProject_smooth a c) (wardMultiplier_jet (some (c,some b)))
    have hBlock := wardMultiplier_sum fun b : Axis =>
      wardMultiplier_mul (wardProject_smooth b k) (hLeft i b)
    have hTrace := wardMultiplier_sum fun b : Axis => hLeft b b
    have hHalf := wardMultiplier_mul (g := fun _ => (1/2:ℝ)) contDiff_const hTrace
    have hProjection := wardMultiplier_sub hBlock (wardMultiplier_mul (wardProject_smooth i k) hHalf)
    apply wardMultiplier_congr hProjection
    intro j n
    simp only [sphereHess, TTproject, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.of_apply, smul_eq_mul, wardProject_on_angle,
      flightFrameWardHarmonic]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    · ring

end QG.Scalar.Fields
