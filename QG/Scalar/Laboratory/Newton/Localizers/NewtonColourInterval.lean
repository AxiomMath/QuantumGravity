import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourCount
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourCut
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourMeet
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourPair
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

/-! Comparison on an enlargement of the incident energy band. The
crossed form identity uses only the registered series on finite counts.
It also applies at the sharp common endpoint of two compressions. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

def newtonColourBand (d k : ℝ) := Icc (d - k * (d/1000)) (d + k * (d/1000))

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C d t : ℝ} {A B : Set ℝ}

private def countTail (c : Constants) (C R : ℝ) : Prop :=
  ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {A : Set ℝ}
    (g : Interval c s visible first stage K near T C A) (t : ℝ), |t| ≤ c.hbar⁻¹ →
    ∀ (a n : ℕ) (v : completedHilbert.E), finiteCount (base c) a v →
      let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
      ‖g.flow t v - P (g.flow t v)‖ ≤
        R * ((1 + (a : ℝ))/(1 + (n : ℝ)))^12 * ‖v‖

private theorem truncate_colour {R : ℝ} (count : countTail c C R)
    (D : Interval c s visible first stage K near T C A)
    (hd : 0 < d) (form : NewtonColourForm c D.generator d)
    (ht : |t| ≤ c.hbar⁻¹) {k : ℝ} (hk : k ∈ Icc (1 : ℝ) 2)
    {n : ℕ} (m : ℕ) {v : completedHilbert.E}
    (hv : (base c).F.energy.P (newtonColourBand d k) v = v)
    (hn : finiteCount (base c) n v) :
    ∃ w : completedHilbert.E, w ∈ collisionCore (base c) ∧ finiteCount (base c) m w ∧
      (base c).F.energy.P (newtonColourBand d (k + 1)) w = w ∧ ‖w‖ ≤ ‖v‖ ∧
      ‖D.flow t v - w‖ ≤ (2 * Real.exp (-d/2000) +
        R * ((1 + (n : ℝ))/(1 + (m : ℝ)))^12) * ‖v‖ := by
  let a := d - k * (d/1000)
  let b := d + k * (d/1000)
  have hk₀ := mul_le_mul_of_nonneg_right hk.1 hd.le
  have hk₁ := mul_le_mul_of_nonneg_right hk.2 hd.le
  have energy := newton_colour_energy D hd ht form (a := a) (b := b)
    (by unfold a; linarith) (by unfold a b; linarith) (by unfold b; linarith) hv
  obtain ⟨hw,hm,hE,hN,herr⟩ := newton_colour_cut c (a - d/1000) (b + d/1000) m (D.flow t v)
  refine ⟨_,hw,hm,?_,hN.trans_eq ((D.flow t).norm_map v),?_⟩
  · rw [show newtonColourBand d (k + 1) = Icc (a - d/1000) (b + d/1000) by
      unfold newtonColourBand a b; congr 1 <;> ring]
    exact hE
  · rw [add_mul]
    exact herr.trans (add_le_add energy (count D t ht n m v hn))

private theorem compare_colour {R : ℝ} (count : countTail c C R) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hd : 1 ≤ d) {n m : ℕ} (hnm : n ≤ m)
    (rate : 8 * (5 * C * ((m : ℝ) + 1)) *
      (2 * Real.exp (-d/2000) + R * ((1 + (n : ℝ))/(1 + (m : ℝ)))^12) * c.hbar⁻¹ ≤
      ((d^8)⁻¹)^2)
    (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T C B)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (formD : NewtonColourForm c D.generator d) (formF : NewtonColourForm c F.generator d)
    (agree : newtonColourBand d 3 ∩ A = newtonColourBand d 3 ∩ B)
    (ht : |t| ≤ c.hbar⁻¹) {v : completedHilbert.E}
    (hv : (base c).F.energy.P (newtonColourBand d 2) v = v)
    (hn : finiteCount (base c) n v) :
    ‖D.flow t v - F.flow t v‖ ≤ (d^8)⁻¹ * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := 5 * C * ((m : ℝ) + 1)
  let ε := 2 * Real.exp (-d/2000) + R * ((1 + (n : ℝ))/(1 + (m : ℝ)))^12
  have hP : 0 ≤ P := by unfold P; positivity
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hd₀ := zero_lt_one.trans_le hd
  have hvb : boundedEnergy (base c) (d + 2 * (d/1000)) v := by
    have h := outer_projection_of_subset E (I := newtonColourBand d 2)
      measurableSet_Icc measurableSet_Iic Icc_subset_Iic_self v
    rwa [show E.P (newtonColourBand d 2) v = v from hv] at h
  have hcore : v ∈ collisionCore (base c) := ⟨n,_,hvb,hn⟩
  obtain ⟨u, hu, _, huN⟩ := D.step m v hcore (finiteCount_mono hnm hn)
  obtain ⟨w, hw, _, hwN⟩ := F.step m v hcore (finiteCount_mono hnm hn)
  apply le_of_sq_le_sq _ (by positivity)
  refine (newton_colour_pair D.stone F.stone hu hw huN hwN
    (mul_nonneg hε (norm_nonneg v)) t ?_).trans ?_
  · intro r hr
    have hr' : |r| ≤ c.hbar⁻¹ := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp ht
      rcases mem_uIcc.mp hr with hr | hr <;> exact abs_le.mpr
        ⟨by linarith [hr.1,hr.2], by linarith [hr.1,hr.2]⟩
    obtain ⟨x,hx,hxm,hxE,hxN,hxδ⟩ := truncate_colour count D hd₀ formD hr'
      (k := 2) (by norm_num) m hv hn
    obtain ⟨y,hy,hym,hyE,hyN,hyδ⟩ := truncate_colour count F hd₀ formF hr'
      (k := 2) (by norm_num) m hv hn
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at hxE hyE
    obtain ⟨a,ha,_,haN⟩ := D.step m y hy hym
    obtain ⟨b,hb,_,hbN⟩ := F.step m x hx hxm
    have hEq {z : completedHilbert.E} (hz : E.P (newtonColourBand d 3) z = z) :=
      newton_colour_agree E measurableSet_Icc hB hA agree.symm hz
    exact ⟨x,y,a,b,hxδ,hyδ,ha,hb,haN.trans (mul_le_mul_of_nonneg_left hyN hP),
      hbN.trans (mul_le_mul_of_nonneg_left hxN hP),
      (newton_colour_meet F D hB hA hx hy (hEq hxE) (hEq hyE) hb ha).symm⟩
  · calc
      _ = 8 * P * ε * |t| * ‖v‖^2 := by unfold P; ring
      _ ≤ 8 * P * ε * c.hbar⁻¹ * ‖v‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (sq_nonneg _)
      _ ≤ ((d^8)⁻¹)^2 * ‖v‖^2 := mul_le_mul_of_nonneg_right rate (sq_nonneg _)
      _ = _ := (mul_pow _ _ 2).symm

/-- Both estimates are uniform over the physical intervals, all
registered choices at price C and both signs of the time parameter. -/
structure NewtonColourBounds (c : Constants) (C d : ℝ) : Prop where
  move : ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {A : Set ℝ}
    (D : Interval c s visible first stage K near T C A),
    NewtonColourForm c D.generator d → ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
    ∀ {v : completedHilbert.E}, (base c).F.energy.P (newtonColourBand d 1) v = v →
    finiteCount (base c) ⌈d^4⌉₊ v →
    ∃ w : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 2) w = w ∧
      finiteCount (base c) ⌈d^8⌉₊ w ∧ ‖w‖ ≤ ‖v‖ ∧ ‖D.flow t v - w‖ ≤ (d^8)⁻¹ * ‖v‖
  compare : ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {A B : Set ℝ}
    (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T C B),
    MeasurableSet A → MeasurableSet B →
    NewtonColourForm c D.generator d → NewtonColourForm c F.generator d →
    newtonColourBand d 3 ∩ A = newtonColourBand d 3 ∩ B →
    ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ → ∀ {v : completedHilbert.E},
    (base c).F.energy.P (newtonColourBand d 2) v = v → finiteCount (base c) ⌈d^8⌉₊ v →
    ‖D.flow t v - F.flow t v‖ ≤ (d^8)⁻¹ * ‖v‖

/-- No time or number cutoff is chosen using the incident vector. -/
theorem newton_colour_interval (c : Constants) (hC : 0 ≤ C) :
    ∀ᶠ d : ℝ in atTop, NewtonColourBounds c C d := by
  obtain ⟨R,hR,count⟩ := newton_colour_count c hC 12 c.hbar⁻¹
  have hR₀ := zero_le_one.trans hR
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    newton_colour_rates hC hR₀ (inv_nonneg.mpr c.quantum.le)] with d hd rates
  constructor
  · intro s visible first stage K near T A D form t ht v hv hn
    obtain ⟨w,_,hwN,hwE,hw,err⟩ := truncate_colour count D (zero_lt_one.trans_le hd)
      form ht (k := 1) (by norm_num) ⌈d^8⌉₊ hv hn
    rw [one_add_one_eq_two] at hwE
    exact ⟨w,hwE,hwN,hw,err.trans (mul_le_mul_of_nonneg_right rates.1 (norm_nonneg _))⟩
  · intro s visible first stage K near T A B D F hA hB formD formF agree t ht v hv hn
    have hnm : ⌈d^8⌉₊ ≤ ⌈d^16⌉₊ := Nat.ceil_mono (pow_le_pow_right₀ hd (by decide))
    exact compare_colour count hR₀ hC hd hnm rates.2 D F hA hB formD formF agree ht hv hn

end QG.Scalar.Laboratory
