import QG.Geometry.Constraints.FluxCalc

/-! Leading terms at the end. All weights in the indices count quarters
of a power of the Euclidean bracket. A discarded factor gains three. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {d k : ℕ} {f g u v : Function3}

theorem Falls.weaken (hf : Falls d f) (hk : k ≤ d) : Falls k f :=
  Decay.weaken hf hk

theorem Falls.sub (hf : Falls d f) (hg : Falls d g) : Falls d (fun x => f x - g x) :=
  Decay.sub hf hg

theorem Falls.const (r : ℝ) : Falls 0 (fun _ => r) := Decay.const r

theorem Falls.zero (d : ℕ) : Falls d (fun _ => 0) := Decay.zero d

theorem Falls.mul_const (hf : Falls d f) (r : ℝ) : Falls d (fun x => f x * r) :=
  by simpa only [mul_comm r] using hf.scale r

theorem Falls.div_const (hf : Falls d f) (r : ℝ) : Falls d (fun x => f x / r) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

theorem Decay.eventually_falls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Function3} (hf : Decay d f) : ∀ᶠ y in 𝓝 0, Falls d (f y) := by
  obtain ⟨F, _, h⟩ := hf
  filter_upwards [h] with y hy
  exact ⟨fun _ => F y, analyticAt_const, .of_forall fun _ => hy⟩

structure EndApprox (d : ℕ) (f u : Function3) : Prop where
  bound : Falls d f
  error : Falls (d+3) (fun x => f x - u x)

namespace EndApprox

theorem leading (h : EndApprox d f u) : Falls d u := by
  have h' := h.bound.sub (h.error.weaken (Nat.le_add_right _ _))
  simpa only [sub_sub_cancel] using h'

theorem refl (h : Falls d f) : EndApprox d f f :=
  ⟨h, by simp only [sub_self]; exact Falls.zero _⟩

theorem const (r : ℝ) : EndApprox 0 (fun _ => r) (fun _ => r) := refl (Falls.const r)

theorem of_sub {r : ℝ} (h : Falls 3 (fun x => f x - r)) :
    EndApprox 0 f (fun _ => r) := by
  refine ⟨?_, h⟩
  simpa only [sub_add_cancel] using (h.weaken (Nat.zero_le _)).add (Falls.const r)

theorem trans (h : EndApprox d f g) (h' : EndApprox d g u) : EndApprox d f u :=
  ⟨h.bound, by simpa only [sub_add_sub_cancel] using h.error.add h'.error⟩

theorem congr {f' u' : Function3} (h : EndApprox d f u)
    (he : ∀ x, f x = f' x) (he' : ∀ x, u x = u' x) : EndApprox d f' u' :=
  funext he ▸ funext he' ▸ h

theorem add (h : EndApprox d f u) (h' : EndApprox d g v) :
    EndApprox d (fun x => f x + g x) (fun x => u x + v x) := by
  refine ⟨h.bound.add h'.bound, ?_⟩
  simp only [add_sub_add_comm (f _) (g _)]
  exact h.error.add h'.error

theorem sub (h : EndApprox d f u) (h' : EndApprox d g v) :
    EndApprox d (fun x => f x - g x) (fun x => u x - v x) := by
  refine ⟨h.bound.sub h'.bound, ?_⟩
  have he (x : Space3) : f x - g x - (u x - v x) = f x - u x - (g x - v x) := by ring
  simp only [he]
  exact h.error.sub h'.error

theorem mul (h : EndApprox d f u) (h' : EndApprox k g v) :
    EndApprox (d+k) (fun x => f x * g x) (fun x => u x * v x) := by
  refine ⟨h.bound.mul h'.bound, ?_⟩
  have he (x : Space3) :
      f x * g x - u x * v x = (f x - u x) * g x + u x * (g x - v x) := by ring
  simp only [he]
  have h₁ := h.error.mul h'.bound
  have h₂ := h.leading.mul h'.error
  rw [show d+3+k = d+k+3 by omega] at h₁
  rw [← Nat.add_assoc] at h₂
  exact h₁.add h₂

theorem scale (h : EndApprox d f u) (r : ℝ) :
    EndApprox d (fun x => r * f x) (fun x => r * u x) := by
  simpa only [Nat.zero_add] using (const r).mul h

theorem mul_const (h : EndApprox d f u) (r : ℝ) :
    EndApprox d (fun x => f x * r) (fun x => u x * r) := h.mul (const r)

theorem sum {ι : Type*} {F U : ι → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, EndApprox d (F i) (U i)) :
    EndApprox d (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, U i x) := by
  refine ⟨Falls.sum _ (fun i hi => (h i hi).bound), ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact Falls.sum _ fun i hi => (h i hi).error

end EndApprox

structure MetricEnd (h : Metric3) : Prop where
  value (i j : Axis) : EndApprox 0 (fun x => h x i j) (fun _ => kr i j)
  gradient (i a b : Axis) : Falls 7 (entryD h i a b)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {h : E → Metric3}

theorem MetricGerm.end_estimates (H : MetricGerm s h) : ∀ᶠ y in 𝓝 0, MetricEnd (h y) := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (H.delta i j).decay.eventually_falls, eventually_all.mpr fun i =>
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      ((H.entry a b).diff i).decay.eventually_falls] with y hv hd
  exact ⟨fun i j => EndApprox.of_sub (hv i j), hd⟩

theorem MetricGerm.volume_end (H : MetricGerm s h) :
    ∀ᶠ y in 𝓝 0, EndApprox 0 (fun x => Real.sqrt (h y x).det) (fun _ => 1) :=
  H.density_delta.decay.eventually_falls.mono fun _ hy => EndApprox.of_sub hy

end QG.Geometry
