import QG.Scalar.Fields.Flight.Columns.FlightFrameSepHomogeneous

/-! Homogeneous rows on a common signed chart. The flat value is
kept separately for the principal inverse. Every Taylor coefficient
of positive order has flat value zero. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

structure FlightFrameDegree (I : Set E) (d : ℝ) (F : E → Symbol) (a : Space3 → ℂ) : Prop where
  sep : FlightFrameSeparable I F a
  hom : ∀ t ∈ I, ∀ x, FlightFrameHomogeneous d (F t x)
  flat : FlightFrameHomogeneous d a

namespace FlightFrameDegree

theorem congr (h : FlightFrameDegree I d F a)
    (hF : ∀ t ∈ I, ∀ x k, k ≠ 0 → G t x k = F t x k)
    (ha : ∀ k, k ≠ 0 → b k = a k) : FlightFrameDegree I d G b := by
  refine ⟨h.sep.congr hF ha,?_,?_⟩
  · intro t ht x r hr k hk
    rw [hF t ht x _ (smul_ne_zero hr.ne' hk),hF t ht x k hk,h.hom t ht x r hr k hk]
  intro r hr k hk
  rw [ha _ (smul_ne_zero hr.ne' hk),ha k hk,h.flat r hr k hk]

theorem zero : FlightFrameDegree I d 0 0 :=
  ⟨.momentum contDiffOn_const,fun _ _ _ _ _ _ _ => (smul_zero _).symm,
    fun _ _ _ _ => (smul_zero _).symm⟩

theorem momentum (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (h : FlightFrameHomogeneous d a) :
    FlightFrameDegree I d (fun _ _ => a) a :=
  ⟨.momentum ha,fun _ _ _ => h,h⟩

theorem position {p : E → Function3} {c : ℝ} (hp : FlightFrameAtInfinity I p c) :
    FlightFrameDegree I 0 (fun t x _ => (p t x : ℂ)) (fun _ => (c:ℂ)) := by
  refine ⟨.spatial hp,?_,?_⟩
  · intro t ht x r hr k hk
    rw [Real.rpow_zero,one_smul]
  intro r hr k hk
  rw [Real.rpow_zero,one_smul]

theorem add (h : FlightFrameDegree I d F a) (g : FlightFrameDegree I d G b) :
    FlightFrameDegree I d (fun t x k => F t x k + G t x k) (fun k => a k + b k) := by
  refine ⟨h.sep.add g.sep,?_,?_⟩
  · intro t ht x r hr k hk
    dsimp only
    rw [h.hom t ht x r hr k hk,g.hom t ht x r hr k hk,smul_add]
  intro r hr k hk
  dsimp only
  rw [h.flat r hr k hk,g.flat r hr k hk,smul_add]

theorem mul (h : FlightFrameDegree I d F a) (g : FlightFrameDegree I e G b) :
    FlightFrameDegree I (d+e) (fun t x k => F t x k * G t x k) (fun k => a k * b k) := by
  refine ⟨h.sep.mul g.sep,?_,?_⟩
  · intro t ht x r hr k hk
    dsimp only
    rw [h.hom t ht x r hr k hk,g.hom t ht x r hr k hk,
      smul_mul_assoc,mul_smul_comm,smul_smul,Real.rpow_add hr]
  intro r hr k hk
  dsimp only
  rw [h.flat r hr k hk,g.flat r hr k hk,smul_mul_assoc,mul_smul_comm,smul_smul,Real.rpow_add hr]

theorem sum {ι : Type*} (s : Finset ι) {H : ι → E → Symbol} {u : ι → Space3 → ℂ}
    (h : ∀ i ∈ s, FlightFrameDegree I d (H i) (u i)) :
    FlightFrameDegree I d (fun t x k => ∑ i ∈ s, H i t x k) (fun k => ∑ i ∈ s, u i k) := by
  refine ⟨FlightFrameSeparable.sum s fun i hi => (h i hi).sep,?_,?_⟩
  · intro t ht x r hr k hk
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).hom t ht x r hr k hk
  intro r hr k hk
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).flat r hr k hk

theorem single {p : E → Function3} {c : ℝ} (hp : FlightFrameAtInfinity I p c)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (h : FlightFrameHomogeneous d a) :
    FlightFrameDegree I d (fun t x k => (p t x : ℂ) * a k) (fun k => (c:ℂ) * a k) := by
  simpa only [zero_add] using (position hp).mul (momentum ha h)

end FlightFrameDegree

end QG.Scalar.Fields
