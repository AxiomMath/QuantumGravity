import QG.Scalar.Measurements.Stations.Ward.StationWardWave
import QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

/-! Initial energy from the two temporal orders on a positive open strip. -/

noncomputable section

open MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Observation at times s through l. The inner ball has radius a.
The lateral line b lies in the open part of the radial window of size d. -/
structure StationWardStrip (s l a b d R : ℝ) : Prop where
  start : 0 < s
  window : s < l
  inner : 0 < a
  expand : a + l < b
  margin : b + l < d
  cone : l + d ≤ R

variable {ι : Type} [Fintype ι] {R s l a b d C : ℝ}
  {W : ℝ × ℝ → ℝ} {Y : ι → ℝ × ℝ → ℝ}

namespace StationWardStrip

variable (U : StationWardStrip s l a b d R)

theorem standard (ha : 0 < a) : StationWardStrip (a/4) (a/2) a (2*a) (3*a) (4*a) := by
  constructor <;> linarith

include U

theorem geometry :
    0 < l ∧ a < b ∧ b < d ∧ d ≤ R ∧ l ≤ R ∧ 0 < b ∧ 0 < d := by
  have hl := U.start.trans U.window
  have hab := (lt_add_of_pos_right a hl).trans U.expand
  have hbd := (lt_add_of_pos_right b hl).trans U.margin
  have hb := U.inner.trans hab
  have hd := hb.trans hbd
  exact ⟨hl,hab,hbd,(le_add_of_nonneg_left hl.le).trans U.cone,
    (le_add_of_nonneg_right hd.le).trans U.cone,hb,hd⟩

/-- The price is common to all angular orders, coefficients, and finite columns. -/
theorem observe (hC : 1 ≤ C) :
    ∃ K > (0:ℝ), ∀ {ι : Type} [Fintype ι] {W : ℝ × ℝ → ℝ} {Y : ι → ℝ × ℝ → ℝ},
      StationWardWave R C W Y → stationWardInitial W Y a ≤ K * stationWardTimeNormSq Y s l d := by
  obtain ⟨hl,hab,hbd,hdR,hlR,hb,hd⟩ := U.geometry
  let L := 2*C+1
  have hL : 0 ≤ L := by dsimp only [L]; linarith
  obtain ⟨A,hA,hCost⟩ := stationWardWindowCost U.window hb hbd (Real.exp_pos (L*l))
  obtain ⟨B,hB,hVirial⟩ := stationWardVirialCost U.window hd hC
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro ι _ W Y H
  obtain ⟨E,F,J⟩ := H.current hd U.cone
  have h₀ : (0:ℝ) ∈ Icc 0 l := ⟨le_rfl,hl.le⟩
  have inside : Icc s l ×ˢ Icc (0:ℝ) d ⊆ Icc 0 l ×ˢ Icc 0 d :=
    prod_mono (Icc_subset_Icc_left U.start.le) Subset.rfl
  have sub := inside.trans (stationWardSubset U.cone)
  have hE := J.energy.mono inside
  have had := hab.le.trans hbd.le
  rw [H.initial_eq U.inner (had.trans hdR) (E := E) (fun r hr =>
    (J.rep (0,r) ⟨h₀,Icc_subset_Icc_right had (Ioo_subset_Icc_self hr)⟩ hr.1).1)]
  apply (hCost E hE (fun _ hp => J.density (inside hp)) _
    (fun t ht => J.inner hL U.inner U.expand hbd.le ⟨U.start.trans_le ht.1,ht.2⟩)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  refine hVirial W E Y hE (fun i _ hp => H.regular i (sub hp))
    (fun i t ht => (H.axis i t ⟨U.start.le.trans ht.1,ht.2.trans hlR⟩).2) ?_
  intro p hp hx
  have eq := (J.rep p (inside hp) hx).1
  exact ⟨(H.mass p (sub hp) hx).2.1,eq,fun i => H.wave i p (sub hp) hx,
    by rw [eq]; exact H.residual p (sub hp) hx⟩

/-- Bound the propagated test by its initial energy, even when its support
approaches the inner rim. The entire first jet vanishes on the lateral line. -/
theorem test (H : StationWardWave R C W Y)
    (supp : ∀ i, ∀ r ∈ Ioo a R, Y i (0,r) = 0 ∧ angularSliceDeriv (Y i) (0,r) = 0) :
    ∃ E : ℝ × ℝ → ℝ, ContinuousOn E (Icc 0 l ×ˢ Icc 0 b) ∧
      (∀ p ∈ Icc 0 l ×ˢ Icc 0 b, 0 < p.2 →
        E p = ∑ i, stationWaveDensity W (Y i) p) ∧
      (∀ t ∈ Icc s l, (∫ r in (0:ℝ)..b, E (t,r)) ≤
        Real.exp ((2*C+1)*l) * stationWardInitial W Y R) ∧
      (∀ t ∈ Icc 0 l, ∀ i, Y i (t,b) = 0 ∧ radialSliceDeriv (Y i) (t,b) = 0) := by
  obtain ⟨hl,hab,hbd,hdR,_,hb,hd⟩ := U.geometry
  obtain ⟨E,F,J⟩ := H.current hd U.cone
  have h₀ : (0:ℝ) ∈ Icc 0 l := ⟨le_rfl,hl.le⟩
  have inside : Icc (0:ℝ) l ×ˢ Icc (0:ℝ) b ⊆ Icc 0 l ×ˢ Icc 0 d :=
    prod_mono Subset.rfl (Icc_subset_Icc_right hbd.le)
  refine ⟨E,J.energy.mono inside,fun p hp hx => (J.rep p (inside hp) hx).1,?_,?_⟩
  · intro t ht
    have hC : 0 ≤ 2*C+1 := by linarith only [H.constant]
    apply (J.outer hC hb U.margin ⟨U.start.trans_le ht.1,ht.2⟩).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← H.initial_eq hd hdR (E := E) (fun r hr =>
      (J.rep (0,r) ⟨h₀,Ioo_subset_Icc_self hr⟩ hr.1).1)]
    apply Finset.sum_le_sum
    intro i _
    refine intervalIntegral.integral_mono_interval le_rfl hd.le hdR ?_
      ((H.initial H.radius le_rfl).1 i)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hm := zero_le_one.trans (H.mass (0,r)
      ⟨⟨hr.1.le,hr.2⟩,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩ hr.1).2.1
    unfold stationWaveDensity
    positivity
  · intro t ht i
    have off (x : ℝ) (hx : x ∈ Ioo a d) :
        (∑ j, stationWaveDensity W (Y j) (0,x)) = 0 := by
      have hxR : x ∈ Ioo a R := Ioo_subset_Ioo_right hdR hx
      refine Finset.sum_eq_zero fun j _ => ?_
      have van : (fun r => Y j (0,r)) =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxR) (fun r hr => (supp j r hr).1)
      have dx : radialSliceDeriv (Y j) (0,x) = 0 := by
        unfold radialSliceDeriv
        exact van.deriv_eq.trans (deriv_const _ _)
      simp only [stationWaveDensity,(supp j x hxR).1,(supp j x hxR).2,dx,
        zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    have hzero := J.quiet U.inner U.expand U.margin off ht
    have hp := stationWardSubset U.cone (show (t,b) ∈ Icc 0 l ×ˢ Icc 0 d from
      ⟨ht,hb.le,hbd.le⟩)
    have hm := (H.mass (t,b) hp hb).2.1
    have bound (j : ι) : (Y j (t,b))^2 + (radialSliceDeriv (Y j) (t,b))^2 ≤
        stationWaveDensity W (Y j) (t,b) := by
      unfold stationWaveDensity
      nlinarith only [sq_nonneg (angularSliceDeriv (Y j) (t,b)),
        mul_le_mul_of_nonneg_right hm (sq_nonneg (Y j (t,b)))]
    have hi := (bound i).trans (Finset.single_le_sum
      (fun j _ => (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (bound j)) (Finset.mem_univ i))
    exact ⟨by nlinarith only [hi,hzero,sq_nonneg (radialSliceDeriv (Y i) (t,b))],
      by nlinarith only [hi,hzero,sq_nonneg (Y i (t,b))]⟩

end StationWardStrip

end QG.Scalar.Measurements.Stations
