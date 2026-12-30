import QG.Cutoffs.Mixed
import QG.Recognition.Letters
import QG.Recognition.Positive

/-! Measurability of columns along an earlier record. For an
unbounded insertion the actual successive graph is required.
Positive slope limits then recover its output measurably. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition

variable {Y : Type} [MeasurableSpace Y] {H : Hilbert} {hbar : ℝ}
    {D : Y → Dynamics H hbar} {u v : Y → H.E}

theorem measuredStone {A : Y → Spectrum H} {U : Y → ℝ → Unitary H H}
    (hs : ∀ y, Stone (A y) (U y))
    (hm : ∀ t, StronglyMeasurable fun y => U y t (u y))
    (hg : ∀ y, Graph (A y).operator (u y) (v y)) : StronglyMeasurable v := by
  let a (n : ℕ) := 1 / ((n:ℝ) + 1)
  have ha : Tendsto a atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact .of_forall fun n => show 0 < 1 / ((n:ℝ) + 1) by positivity
  apply (stronglyMeasurable_const_smul_iff₀ Complex.I_ne_zero).mp
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n y => (a n)⁻¹ • (U y (0 + a n) (u y) - U y 0 (u y)))
    (fun n => ((hm _).sub (hm _)).const_smul _) (tendsto_pi_nhds.mpr ?_)
  exact fun y => (((hs y).2 _ _).mpr (hg y)).tendsto_slope_zero_right.comp ha

structure MeasuredModel (D : Y → Dynamics H hbar) : Prop where
  ground : StronglyMeasurable fun y => (D y).S.vacuum
  kick : ∀ {z : Y → Label} {x : Y → H.E}, StronglyMeasurable z → StronglyMeasurable x →
    StronglyMeasurable fun y => (D y).S.act (.disp (z y)) (x y)
  heat : ∀ {t : Y → Date × ℝ} {x : Y → H.E}, StronglyMeasurable t → StronglyMeasurable x →
    StronglyMeasurable fun y => flight (D y) (t y).1 (t y).2 (x y)
  energy : ∀ {f : ℝ → ℂ} {x : Y → H.E}, Continuous f → IsBoundedBorel f → StronglyMeasurable x →
    StronglyMeasurable fun y => (D y).energy.bounded f (x y)
  field : ∀ (z : Label) {f : ℝ → ℂ} {x : Y → H.E}, Continuous f → IsBoundedBorel f →
    StronglyMeasurable x → StronglyMeasurable fun y => ((D y).field z).bounded f (x y)

namespace MeasuredModel
variable (h : MeasuredModel D)
include h

theorem wait {t : Y → ℝ} (ht : StronglyMeasurable t) (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => (D y).S.act (.wait (t y)) (u y) := by
  have hw (y : Y) : (D y).S.act (.wait (t y)) (u y) =
      flight (D y) ⟨0,le_rfl⟩ (t y) (u y) := by
    rw [← zero_add (t y),flightAdd,flightZero,zero_add]
  simp only [hw]
  have he := h.heat ((stronglyMeasurable_const (b := (⟨0,le_rfl⟩ : Date))).prodMk ht) hu
  exact he

theorem energyGraph (hu : StronglyMeasurable u)
    (hg : ∀ y, Graph (D y).energy.operator (u y) (v y)) : StronglyMeasurable v :=
  measuredStone (fun y => energyStone (D y))
    (fun t => h.wait (t := fun _ => -t * hbar) stronglyMeasurable_const hu) hg

theorem fieldGraph {z : Y → Label} (hz : StronglyMeasurable z) (hu : StronglyMeasurable u)
    (hg : ∀ y, Graph ((D y).field (z y)).operator (u y) (v y)) : StronglyMeasurable v :=
  measuredStone (fun y => (D y).stone (z y))
    (fun a => h.kick (hz.const_smul a) hu) hg

variable {n : ℕ} {z : Y → Sample n} {X : Y → Values H}

theorem mixedFrom (hu : StronglyMeasurable u) (hx : ∀ y, Runs (D y) (X y) (u y))
    (hz : StronglyMeasurable z) (w : Mixed n) :
    StronglyMeasurable fun y => X y n w (z y) := by
  have hl (i : Fin n) : StronglyMeasurable fun y => labelAt (z y) i := by
    have hc : Continuous fun a : Sample n => labelAt a i := by unfold labelAt; fun_prop
    exact hc.comp_stronglyMeasurable hz
  induction w with
  | nil =>
    simp only [fun y => (hx y).start n (z y)]
    exact hu
  | cons a w ih =>
    cases a with
    | energy => exact h.energyGraph ih (fun y => (hx y).step n .energy w (z y))
    | gen i => exact h.fieldGraph (hl i) ih (fun y => (hx y).step n (.gen i) w (z y))
    | dir i =>
      have hc : Continuous fun a : Sample n => (a.1 i).2.1 := by fun_prop
      exact h.fieldGraph (hc.comp_stronglyMeasurable hz) ih
        (fun y => (hx y).step n (.dir i) w (z y))
    | heat i =>
      simp only [fun y => (hx y).heat i w (z y)]
      have hc : Continuous fun a : Sample n => ((a.1 i).2.2,a.2 i) := by fun_prop
      have he := h.heat (hc.comp_stronglyMeasurable hz) ih
      exact he
    | disp i =>
      simp only [fun y => (hx y).disp i w (z y)]
      exact h.kick (hl i) ih

theorem mixed (hx : ∀ y, Runs (D y) (X y)) (hz : StronglyMeasurable z) (w : Mixed n) :
    StronglyMeasurable fun y => X y n w (z y) :=
  h.mixedFrom h.ground hx hz w

theorem terms (hx : ∀ y, Runs (D y) (X y)) (hz : StronglyMeasurable z) (d : Terms n) :
    StronglyMeasurable fun y => combine (X y) d (z y) := by
  induction d with
  | nil => exact stronglyMeasurable_const
  | cons a d ih => exact ((h.mixed hx hz a.2).const_smul a.1).add ih

end MeasuredModel
end QG.Witness
