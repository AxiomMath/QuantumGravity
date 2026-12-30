import QG.Spectral.PowerLimits

/-! Families continuous in every integer graph power of a fixed spectrum. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Boson
open ScalarModel
open QG.Spectral (powerZero powerMono fixedPowerLimit)
open QG.Recognition (graphMem)

/-- A family with a continuous graph output at every nonnegative integer order. -/
def SmoothFamily {H : Hilbert} (A : Spectrum H) {ι : Type} [TopologicalSpace ι]
    (x : ι → H.E) : Prop :=
  ∀ m : ℕ, ∃ y : ι → H.E, Continuous y ∧ ∀ i, Graph (A.power m) (x i) (y i)

variable {H : Hilbert} {A : Spectrum H} {ι : Type} [TopologicalSpace ι] {x y : ι → H.E}

theorem SmoothFamily.continuous (hx : SmoothFamily A x) : Continuous x := by
  obtain ⟨u, hu, hg⟩ := hx 0
  have he : x = u := funext fun i => (powerZero A _ _).mp (by simpa only [Nat.cast_zero] using hg i)
  rw [he]
  exact hu

/-- A continuous family with locally bounded higher graph outputs is continuous
in each lower graph power. Continuous bounds supply the needed local bounds. -/
theorem smooth_of_bounds (ha : A.nonnegative) (hx : Continuous x)
    (hb : ∀ m : ℕ, ∃ C : ι → ℝ, Continuous C ∧ ∀ i, A.graphBound m (x i) (C i)) :
    SmoothFamily A x := by
  intro m
  obtain ⟨C, hC, hbC⟩ := hb (m + 1)
  have hpq : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hdom (i : ι) : ∃ u, Graph (A.power m) (x i) u := by
    obtain ⟨v, hv, _⟩ := hbC i
    obtain ⟨u, hu, _⟩ := powerMono ha hpq.le hv
    exact ⟨u, hu⟩
  choose u hu using hdom
  refine ⟨u, continuous_iff_continuousAt.mpr fun i => ?_, hu⟩
  have hbLocal : ∀ᶠ j in 𝓝 i, A.graphBound (↑(m + 1 : ℕ)) (x j) (C i + 1) := by
    filter_upwards [(hC.tendsto i).eventually_le_const (lt_add_one (C i))] with j hj
    obtain ⟨v, hv, hb⟩ := hbC j
    exact ⟨v, hv, hb.trans hj⟩
  exact fixedPowerLimit ha (Nat.cast_nonneg m) hpq (hx.tendsto i) hbLocal
    (Eventually.of_forall hu) (hu i)

theorem SmoothFamily.add (hx : SmoothFamily A x) (hy : SmoothFamily A y) :
    SmoothFamily A (fun i => x i + y i) := by
  intro m
  obtain ⟨u, hu, hxu⟩ := hx m
  obtain ⟨v, hv, hyv⟩ := hy m
  exact ⟨fun i => u i + v i, hu.add hv, fun i =>
    graphMem.mpr ((A.power m).graph.add_mem (graphMem.mp (hxu i)) (graphMem.mp (hyv i)))⟩

theorem SmoothFamily.const_smul (hx : SmoothFamily A x) (c : ℂ) :
    SmoothFamily A (fun i => c • x i) := by
  intro m
  obtain ⟨u, hu, hxu⟩ := hx m
  exact ⟨fun i => c • u i, hu.const_smul c, fun i =>
    graphMem.mpr ((A.power m).graph.smul_mem c (graphMem.mp (hxu i)))⟩

end QG.Boson
