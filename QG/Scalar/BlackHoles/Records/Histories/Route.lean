import QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture
import QG.Scalar.BlackHoles.Records.Histories.DelayedMean
import QG.Scalar.BlackHoles.Records.Histories.JointEvent
import QG.Scalar.BlackHoles.Records.Histories.Paths
import QG.Scalar.BlackHoles.Records.Histories.Packet
import QG.Scalar.BlackHoles.Records.Histories.GuidePositive
import QG.Scalar.BlackHoles.Records.Histories.Receive

/-! A single route for all words, once the stationary aperture eigensystem is installed. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)
open Canonical.AppliedControls (delayKernel)

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}

theorem aperture_scales (d : Mesh) :
    ∀ᶠ R in atTop, 0 < R ∧ gap d R ≤ bandwidth R := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_jMax_pos d] with R hr h
  have ha := Nat.le_floor_iff (n := 1) (div_nonneg (sq_nonneg (Real.log R)) d.positive.2.1.le)
  have hb : (1:ℝ) ≤ (Real.log R)^2 / d.δ := by exact_mod_cast ha.mp h
  exact ⟨hr,div_le_div_of_nonneg_right ((one_le_div d.positive.2.1).mp hb) hr.le⟩

variable (t : Schedule F d R s₀) (U : Refinement)

def delayedEnergy (q : ℝ) := ∫ s, delayKernel U.delayDensity R s * meanEnergy t (q-s)

theorem delayedEnergy_law (hR : 0 < R) :
    Continuous (delayedEnergy t U) ∧ Antitone (delayedEnergy t U) ∧
      ∀ q, delayedEnergy t U q ∈ Set.Icc 0 (massLevel d R s₀) :=
  delayedMean_properties (meanEnergy_antitone t hR) (fun x => (meanEnergy_bounds t hR x).1)
    (fun x => (meanEnergy_bounds t hR x).2) (delayKernel_unit U hR)

theorem route_dates (hR : 0 < R) (a : Aperture d R) :
    ∃ recv : t.Port → ℝ, StrictMono recv ∧
      ∀ u, recv u - portTime t u = a.G (delayedEnergy t U (recv u)) (4*Lw d R) - Lw d R :=
  let hm := delayedEnergy_law t U hR
  exists_routeReceive t hR a _ hm.1 hm.2.1 (fun q => (hm.2.2 q).1)

def drivenRoute (hR : 0 < R) {a : Aperture d R} (optics : Optics a) : Route t where
  slit := a
  light := optics
  packet := translatePacket d.v
  shape := translatePacket_shape d.positive.2.2.2.2.1.1 d.positive.2.2.2.2.1.2
  delay := delayKernel U.delayDensity R
  kernel := delayKernel_unit U hR
  m := delayedEnergy t U
  smooth _ := rfl
  recv := (route_dates t U hR a).choose
  delivered := (route_dates t U hR a).choose_spec
  g := nonnegativeGuide
  guide := nonnegativeGuide_spec.1

theorem drivenRoute_positive (hR : 0 < R) {a : Aperture d R} (optics : Optics a)
    (l : t.Port) :
    0 < ∫ s, windowedGuide (routeSmooth (drivenRoute t U hR optics)) l s :=
  windowedGuide_integral_pos _ l hR nonnegativeGuide_spec.2.1 nonnegativeGuide_spec.2.2

end QG.Scalar.Records
