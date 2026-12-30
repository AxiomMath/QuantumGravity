import QG.Scalar.Scattering.LateTime.Angles.LatePairFrame
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-! Local dominated Cartesian differentiation of the actual quartic.
The dominating function is the radial price on the fixed axes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding Canonical LogMass ActiveBands

open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

variable {u v q : Shell 2} {A : CollisionData} {c : Constants} {d : Data}
    {k : ℕ} {R : Shell 2 → VacancyRotation} {δ e G B : ℝ}

private theorem late_pair_near {V : Set (Shell 2)} (hq : q ∈ interior V)
    (hδ : 0 < δ) (hz : LateLabRegion δ e q) (he : e < 1) :
    ∀ᶠ z in 𝓝 q, z ∈ V ∧ total z ∈ futureCone ∧
      (total z).1 ≤ 1 ∧ δ/2 ≤ invariantMass (total z) := by
  have ht : ContinuousAt total q := by unfold total nullVec; fun_prop
  have hm := (show Continuous invariantMass by unfold invariantMass minkowski; fun_prop).continuousAt.comp ht
  filter_upwards [mem_interior_iff_mem_nhds.mp hq,
    ht.preimage_mem_nhds (isOpen_futureCone.mem_nhds (hz.future hδ)),
    ht.fst.eventually_lt continuousAt_const (hz.energy.trans_lt he),
    continuousAt_const.eventually_lt hm ((half_lt_self hδ).trans_le hz.mass)]
    with z hv hT h₁ h₂
  exact ⟨hv,hT,h₁.le,h₂.le⟩

/-- The axis and the motions of all rest pairs are retained to
estimate a chord between two nearby incoming shapes. -/
def LatePairPatch (K : KernelRS 2 2) (δ e J : ℝ) : Prop :=
  ∀ q : Shell 2, LateLabRegion δ e q →
    ∃ V ∈ 𝓝 q, ∃ R : Shell 2 → VacancyRotation,
      (∀ z ∈ V, LateLabRegion δ e z →
        (∀ᶠ y in 𝓝 z, total y ∈ futureCone ∧ (R y).val ∘ restShape q = restShape y) ∧
        ∀ w : Shell 2, total w = (1,0) → LateMotion (latePairShell R w) z J) ∧
      ∃ g : Shell 2 → ℝ, Integrable g (occupationRestMeasure 0) ∧
        (∫ u, g u ∂occupationRestMeasure 0) ≤ J ∧
        ∀ᵐ u ∂occupationRestMeasure 0, total u = (1,0) ∧ 0 ≤ g u ∧
          ∀ z ∈ V, LateLabRegion δ e z → LateLabTrack (m:=0) (l:=0) K δ J (g u) (latePairShell R u) z

theorem LatePairPatch.chart {K : KernelRS 2 2} {J : ℝ} (h : LatePairPatch K δ e J) :
    LateLabChart (m:=0) (l:=0) K δ e J := by
  intro q hq
  obtain ⟨V,hV,R,hR,g,hg,hJ,ht⟩ := h q hq
  refine ⟨V,hV,latePairShell R,?_,?_,g,hg,hJ,ht.mono fun _ hu => hu.2⟩
  · intro z
    exact (measurable_shellAt_fixed _ _).comp (AnnularFrame.occupationRestMeasure_rotation
      (R z) 0).measurable
  · intro z hz hr
    exact late_lab_measure (hR z hz hr).1.self_of_nhds.1
      (AnnularFrame.occupationRestMeasure_rotation (R z) 0)

set_option maxHeartbeats 1100000 in
theorem late_pair_patch :
    ∃ a : ℕ, ∃ C ≥ (1 : ℝ), ∀ {δ e J B : ℝ} {A : CollisionData} {c : Constants}
      {d : Data} {k : ℕ}, δ ∈ Ioc (0 : ℝ) 1 → e < 1 → C/δ^a ≤ B → J ≤ B →
      LateRestRow (m:=0) (l:=0) (block d A c k 2 2) δ e J →
      LatePairPatch (block d A c k 2 2) δ e
        ((1+latePullCost 2 2 ^ 2)*B^8) := by
  obtain ⟨a,C,hC,haxis⟩ := late_axis_chart
  obtain ⟨b,I,hI,hmove⟩ := late_shell_motion 2 2
  obtain ⟨f,L,hL,hlog⟩ := late_lab_spin_jet 2
  obtain ⟨g,P,hP,hpull⟩ := late_lab_pull_jet 2 2
  let H := C*2^a+I+L+P
  let N := a+b+f+g
  have hC₂ : 0 ≤ C*2^a := by positivity
  have hH : 1 ≤ H := by unfold H; linarith
  refine ⟨N,H,hH,?_⟩
  intro δ e J B A c d k hδ he hB hJ hr q hq
  have hB₁ := (late_one_le_price hδ hH).trans hB
  have hB₀ := zero_le_one.trans hB₁
  have haxisB : C/(δ/2)^a ≤ B := by
    rw [div_pow,div_div_eq_mul_div]
    exact (late_lab_enlarge hδ hC₂ (show C*2^a ≤ H by unfold H; linarith)
      (by unfold N; omega : a ≤ N)).trans hB
  have hIB : I/δ^b ≤ B := (late_lab_enlarge hδ (zero_le_one.trans hI)
    (show I ≤ H by unfold H; linarith) (by unfold N; omega : b ≤ N)).trans hB
  have hLB : L/δ^f ≤ B := (late_lab_enlarge hδ hL (show L ≤ H by unfold H; linarith)
    (by unfold N; omega : f ≤ N)).trans hB
  have hPB : P/δ^g ≤ B := (late_lab_enlarge hδ (zero_le_one.trans hP)
    (show P ≤ H by unfold H; linarith) (by unfold N; omega : g ≤ N)).trans hB
  let v := restShape q
  have hv := total_restShape q (hq.future hδ.1)
  have hh := half_le_self hδ.1.le
  obtain ⟨R,V,hV,hR⟩ := haxis (δ/2) ⟨half_pos hδ.1,hh.trans hδ.2⟩ q (hq.future hδ.1)
    (hq.energy.trans he.le) (hh.trans hq.mass)
  obtain ⟨F,hF,hFJ,hrow⟩ := hr.2 v hv (late_pair_nonzero hv)
  let U := latePullCost 2 2
  have hbig : B^2 ≤ (1+U^2)*B^8 :=
    (pow_le_pow_right₀ hB₁ (by decide : 2 ≤ 8)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  have hmotion (z : Shell 2) (hz : z ∈ interior V) (hr : LateLabRegion δ e z)
      (w : Shell 2) (hw : total w = (1,0)) :
      total (latePairShell R w z) = total z ∧ LateMotion (latePairShell R w) z (B^2) := by
    have hrot : LateMotion (fun y => (R y).val ∘ w) z (C/(δ/2)^a) :=
      ((hR z (interior_subset hz) (hr.future hδ.1) (hr.energy.trans he.le)
        (hh.trans hr.mass)).2 w hw).1
    exact hmove (u:=fun y => (R y).val ∘ w) hδ he.le hIB hr
      (late_pair_total _ hw) (late_pair_nonzero (late_pair_total _ hw)) (hrot.mono haxisB)
  refine ⟨interior V,interior_mem_nhds.mpr hV,R,?_,
    fun y => U^2*B^7*F y,hF.const_mul _,?_,?_⟩
  · intro z hz hr
    refine ⟨?_,fun w hw => (hmotion z hz hr w hw).2.mono hbig⟩
    filter_upwards [late_pair_near hz hδ.1 hr he] with y hy
    exact ⟨hy.2.1,(hR y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).1⟩
  · rw [integral_const_mul]
    calc
      _ ≤ U^2*B^7*B := mul_le_mul_of_nonneg_left (hFJ.trans hJ) (by positivity)
      _ = U^2 * B^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  filter_upwards [hrow,ae_occupationRestMeasure_total 0] with u hu hu₁
  refine ⟨hu₁,by positivity [hu.1],?_⟩
  intro z hz hreg
  have hT := hreg.future hδ.1
  have h₁ := hreg.energy.trans he.le
  have hax := (hR z (interior_subset hz) hT h₁ (hh.trans hreg.mass)).2
  obtain ⟨hp,hd⟩ := hmotion z hz hreg u hu₁
  refine ⟨hp,(hd.pair_id (one_le_pow₀ hB₁)).mono hbig,?_⟩
  intro hleg i j
  have hspin {w : Shell 2} (hw : total w = (1,0)) (r s : Spins 2) :
      LateLabJet (fun y => lateAxisSpin (R y) w r s) z B :=
    LateLabJet.mono ((hax _ hw).2 r s) haxisB
  have hm : LateMotion (fun y : Shell 2 => Real.log (invariantMass (total y))) z B :=
    LateMotion.mono (hlog _ hδ _ hT h₁ hreg.mass hreg.leg).1 hLB
  have hme : invariantMass (total z) ∈ Icc δ e :=
    ⟨hreg.mass,(invariantMass_le_lab_energy hT).trans hreg.energy⟩
  let K := block d A c k 2 2
  have hframe := late_pair_frame_jet (R:=R) (K:=K) hB₁ hme hδ.1 hm (hspin hu₁)
    (hspin hv) hu.2.2
  have hj := hpull hδ he.le hPB hreg hp hd hleg (latePairFrame R K u v) hframe i j
  refine (hj.mono (show U * B^4 * (U * B^3 * F u) ≤ U^2*B^7*F u from le_of_eq (by ring))).congr ?_
  filter_upwards [late_pair_near hz hδ.1 hreg he] with y hy
  exact late_pair_frame_eq A c d k hu₁ hv hu.2.1 hy.2.1
    (hR y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).1 i j

theorem late_pair_chart :
    ∃ a : ℕ, ∃ C ≥ (1 : ℝ), ∀ {δ e J B : ℝ} {A : CollisionData} {c : Constants}
      {d : Data} {k : ℕ}, δ ∈ Ioc (0 : ℝ) 1 → e < 1 → C/δ^a ≤ B → J ≤ B →
      LateRestRow (m:=0) (l:=0) (block d A c k 2 2) δ e J →
      LateLabChart (m:=0) (l:=0) (block d A c k 2 2) δ e
        ((1+latePullCost 2 2 ^ 2)*B^8) := by
  obtain ⟨a,C,hC,h⟩ := late_pair_patch
  exact ⟨a,C,hC,fun hδ he hB hJ hr => (h hδ he hB hJ hr).chart⟩

end QG.Scalar.Scattering
