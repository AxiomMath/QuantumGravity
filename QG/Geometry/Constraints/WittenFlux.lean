import QG.Geometry.Constraints.SpinEnd
import QG.Geometry.Constraints.SpinIdentity
import QG.Geometry.Constraints.FluxLimit

/-! The ADM limit of the densitized current. All correction terms
are compared on the original Euclidean spheres. -/

noncomputable section
open Matrix Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

theorem FluxLimit.sum {ι : Type*} {f : ι → Vector3} {L : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, FluxLimit (f i) (L i)) : FluxLimit (∑ i ∈ s, f i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => contDiff_const, surface_zero fun _ => Falls.zero _⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem FluxLimit.replace {v w : Vector3} {L : ℝ} (hv : FluxLimit v L) (hw : Current w)
    (he : ∀ i, Falls 10 (fun x => w i x - v i x)) : FluxLimit w L := by
  have h : FluxLimit (w-v) 0 := ⟨hw.sub hv.smooth, surface_zero he⟩
  simpa only [sub_add_cancel, zero_add] using h.add hv

variable {c : Constants} {z : Label} {p : Potentials} {F e : Metric3}
  {ψ : SpinField} {u : Spinor}

theorem adm_limit (c : Constants) (z : Label) (hp : RegularPotential p) :
    FluxLimit (admVector (metric c z p)) (c.gamma * adm c p) := by
  have hu := (hp.1 1).differentiable (by simp)
  have hv (i : Axis) : ContDiff ℝ 1 (admVector (metric c z p) i) := by
    rw [show admVector (metric c z p) i = fun x => -2 * partialD p.u i x from
      funext fun x => admVector_metric c z p x (hu x) i]
    exact contDiff_const.mul (partialD_smooth (m := 1) (hp.1 2) i)
  refine ⟨hv, ((adm_surface c z hp).const_mul c.gamma).congr fun _ => ?_⟩
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (gamma_pos c).ne']

theorem momentum_limit (hc : Constraints c z p) (hp : RegularPotential p)
    (hn : potentialNorm p < ∞) (hP : MatSmooth 1 (piTensor c z p)) (i : Axis) :
    FluxLimit (momentumVector (metric c z p) (piTensor c z p) i) (-momentum3 z i / 2) := by
  have hu : ContDiff ℝ 2 p.u := by simpa using hp.1 2
  have hh : MatSmooth 2 (metric c z p) := metric_smooth₂ c z hu
  have hs : Current (momentumVector (metric c z p) (piTensor c z p) i) :=
    fun k => ContDiff.sum fun j _ => (hh.of_le (by decide : 1 ≤ 2) i j).mul (hP j k)
  obtain ⟨hi, he⟩ := momentum_volume hc hp hn i
  refine ⟨hs, ?_⟩
  rw [← he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact surface_limit hs hi

structure FrameAtEnd (h F e P : Metric3) : Prop extends OrthoFrame h F e where
  symmetric (x : Space3) : (F x).IsSymm
  metricEnd : MetricEnd h
  inverseEnd : MetricEnd (fun x => (h x)⁻¹)
  coframeEnd : MetricEnd F
  frameEnd : MetricEnd e
  volumeEnd : EndApprox 0 (fun x => Real.sqrt (h x).det) (fun _ => 1)
  volumeSmooth : ContDiff ℝ 1 (fun x => Real.sqrt (h x).det)
  momentumSmooth : MatSmooth 1 P
  momentumEnd (i j : Axis) : Falls 7 (fun x => P x i j)

theorem grav_limit (c : Constants) (z : Label) (hp : RegularPotential p)
    (H : FrameAtEnd (metric c z p) F e (piTensor c z p)) (hu : SpinEnd ψ u) :
    let h := metric c z p
    FluxLimit (gravCurrent (fun x => Real.sqrt (h x).det) e (omega h F e) ψ)
      (0 + (u ⬝ᵥ u) / 4 * (c.gamma * adm c p)) := by
  have hw := gravCurrent_smooth H.volumeSmooth (H.frame.of_le (by decide : 1 ≤ 2))
    H.smooth_omega hu.smooth
  apply ((flatSpinCurrent_limit u hu.smooth).add
    ((adm_limit c z hp).scale ((u ⬝ᵥ u) / 4))).replace hw
  exact fun i => (grav_leading H.toOrthoFrame H.symmetric H.metricEnd H.inverseEnd
    H.coframeEnd H.frameEnd H.volumeEnd hu i).error

theorem mom_limit (hc : Constraints c z p) (hp : RegularPotential p)
    (hn : potentialNorm p < ∞)
    (H : FrameAtEnd (metric c z p) F e (piTensor c z p)) (hu : SpinEnd ψ u) :
    FluxLimit (momCurrent (piTensor c z p) F ψ)
      (∑ a, spinPair u (pauli a) u * (-momentum3 z a / 2)) := by
  have hf := FluxLimit.sum Finset.univ fun a _ =>
    (momentum_limit hc hp hn H.momentumSmooth a).scale (spinPair u (pauli a) u)
  have hw : Current (momCurrent (piTensor c z p) F ψ) :=
    momCurrent_smooth H.momentumSmooth (H.coframe.of_le (by decide)) (hu.smooth.of_le (by decide))
  apply hf.replace hw
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (mom_leading H.metricEnd H.coframeEnd H.momentumEnd (tensor_symm c z p) hu i).error

theorem wit_limit (hc : Constraints c z p) (hp : RegularPotential p)
    (hn : potentialNorm p < ∞)
    (H : FrameAtEnd (metric c z p) F e (piTensor c z p)) (hu : SpinEnd ψ u) :
    FluxLimit (witCurrent c (metric c z p) F e (piTensor c z p) ψ)
      (c.gamma / 4 * (adm c p * (u ⬝ᵥ u) - ∑ i, momentum3 z i * spinPair u (pauli i) u)) := by
  have h := (grav_limit c z hp H hu).add ((mom_limit hc hp hn H hu).scale (c.gamma/2))
  have he : (∑ a, spinPair u (pauli a) u * (-momentum3 z a / 2)) =
      -(∑ a, momentum3 z a * spinPair u (pauli a) u) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at h
  convert! h using 1
  ring

theorem wit_cone (hc : Constraints c z p) (hp : RegularPotential p)
    (hn : potentialNorm p < ∞)
    (H : FrameAtEnd (metric c z p) F e (piTensor c z p))
    (hw : ∀ v : Spinor, ∃ ψ : SpinField, SpinEnd ψ v ∧
      ∀ x, pauliSum (witDerivative e (omega (metric c z p) F e)
        (frameStress c (metric c z p) (piTensor c z p) F) ψ x) = 0) :
    ‖momentum3 z‖ ≤ adm c p := by
  apply pauli_cone
  intro v
  obtain ⟨ψ, hu, he⟩ := hw v
  have h := (wit_limit hc hp hn H hu).nonneg (wit_nonneg hc H.toOrthoFrame H.volumeSmooth
    H.momentumSmooth hu.smooth he)
  exact nonneg_of_mul_nonneg_right h (div_pos (gamma_pos c) (by norm_num))

end QG.Geometry
