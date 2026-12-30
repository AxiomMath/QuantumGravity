import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLocalFlow

/-! The common short annulus and the literal ray from the Bondi upper face. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel QG.Canonical

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {b : ℝ} {z : Label}
variable {G : Canonical.Null.Diamond e b z}

theorem PilotRadialADM.lightSpeed_smooth (A : PilotRadialADM G) :
    ContDiffOn ℝ 2 A.lightSpeed A.region :=
  A.lapse_smooth.div (A.ψ_smooth.pow 2) (fun a ha => pow_ne_zero _ (A.ψ_pos a ha).ne')

private theorem uprightCone (A : PilotRadialADM G) {t : ℝ} {y p : Space3}
    (ha : (t,‖y‖) ∈ A.region) (hy : 0 < ‖y‖) :
    ScalarModel.Stations.coneFrequency G.g t y p = pilotRadialCone
      (fun t r => A.lightSpeed (t,r)) (fun t r => A.shift (t,r)) t y p :=
  pilotGrazing_coneFrequency_of_ADM (A.ψ_pos _ ha) (A.lapse_pos _ ha) (A.metric t y ha hy)

/-- A signed ADM germ gives the required joint regularity of the original
cone at the inward unit rim carrier in every unit disk direction. -/
theorem PilotRadialADM.smoothConeAtRim (A : PilotRadialADM G) {n : Space3} (hn : ‖n‖ = 1) :
    ∃ U : Set (ℝ × Space3 × Space3), IsOpen U ∧ (0,b • n,-n) ∈ U ∧
      ContDiffOn ℝ 2 (fun a : ℝ × Space3 × Space3 =>
        ScalarModel.Stations.coneFrequency G.g a.1 a.2.1 a.2.2) U := by
  let f (a : ℝ × Space3 × Space3) := (a.1,‖a.2.1‖)
  let U : Set (ℝ × Space3 × Space3) :=
    f ⁻¹' A.region ∩ {a | 0 < ‖a.2.1‖} ∩ {a | 0 < ‖a.2.2‖}
  have hb := G.regular.2.2.2.2.1
  have hnorm : ‖b • n‖ = b := by rw [norm_smul, Real.norm_of_nonneg hb.le, hn, mul_one]
  refine ⟨U,?_,?_,?_⟩
  · exact ((A.open_region.preimage (by unfold f; fun_prop)).inter
      (isOpen_Ioi.preimage (by fun_prop : Continuous (fun a : ℝ × Space3 × Space3 => ‖a.2.1‖)))).inter
        (isOpen_Ioi.preimage (by fun_prop : Continuous (fun a : ℝ × Space3 × Space3 => ‖a.2.2‖)))
  · refine ⟨⟨?_,?_⟩,?_⟩
    · change (0,‖b • n‖) ∈ A.region
      rw [hnorm]
      exact A.rim_mem
    · change 0 < ‖b • n‖
      rwa [hnorm]
    · change 0 < ‖-n‖
      rw [norm_neg,hn]
      exact zero_lt_one
  · apply pilotGrazing_coneFrequency_contDiffOn (v := fun t r => A.lightSpeed (t,r))
      (V := fun t r => A.shift (t,r)) (fun _ ha => ha.1.1)
      (fun _ ha => norm_pos_iff.mp ha.1.2) (fun _ ha => norm_pos_iff.mp ha.2)
      A.lightSpeed_smooth A.shift_smooth
    exact fun _ ha => uprightCone A ha.1.1 ha.1.2

/-- Local bounds on the assembled radial coefficients produces the pilot
chart, with the radius from the actual Bondi inverse. -/
theorem exists_pilotGrazingChart_of_bondiFace (A : PilotRadialADM G) (F : PilotBondiFace A) :
    ∃ J : PilotGrazingChart G, b ∈ Ioo J.lo J.hi ∧ J.R = F.radius ∧
      J.v = (fun t r => A.lightSpeed (t,r)) ∧ J.V = (fun t r => A.shift (t,r)) := by
  let S (p : ℝ × ℝ) := A.lightSpeed p + A.shift p
  have hCenter : (0,b) ∈ A.region := A.rim_mem
  have hVa := A.lightSpeed_smooth.contDiffAt (A.open_region.mem_nhds hCenter)
  have hSa : ContDiffAt ℝ 1 S (0,b) := by
    exact (hVa.add (A.shift_smooth.contDiffAt (A.open_region.mem_nhds hCenter))).of_le (by norm_num)
  obtain ⟨L,U,hU,hLip⟩ := hSa.exists_lipschitzOnWith
  let M := |A.lightSpeed (0,b)| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hVa' : ∀ᶠ p in 𝓝 (0,b), |A.lightSpeed p| < M :=
    hVa.continuousAt.abs.preimage_mem_nhds (Iio_mem_nhds (by dsimp only [M]; linarith))
  have hGood : ∀ᶠ p in 𝓝 (0,b), p ∈ A.region ∧ p ∈ U ∧ |A.lightSpeed p| < M := by
    filter_upwards [A.open_region.mem_nhds hCenter,hU,hVa'] with p h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨ε,hε,hGood⟩ := Metric.eventually_nhds_iff.mp hGood
  have hb : 0 < b := G.regular.2.2.2.2.1
  let a := min (ε / 2) (b / 2)
  have ha : 0 < a := lt_min (half_pos hε) (half_pos hb)
  have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hab : a < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  have h0 : (0 : ℝ) ∈ Ioo (-F.time) F.time := ⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have hF : ContinuousAt F.radius 0 := (F.deriv_radius 0 h0).continuousAt
  obtain ⟨δ,hδ,hR⟩ := Metric.eventually_nhds_iff.mp (hF.preimage_mem_nhds
    (show ball b a ∈ 𝓝 (F.radius 0) by rw [F.initial_radius]; exact ball_mem_nhds _ ha))
  let T := min (F.time / 2) (min (a / 2) (δ / 2))
  have hT : 0 < T := lt_min (half_pos F.time_pos) (lt_min (half_pos ha) (half_pos hδ))
  have hTF : T < F.time := (min_le_left _ _).trans_lt (half_lt_self F.time_pos)
  have hTa : T < a := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ha)
  have hTδ : T < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hRad (t : ℝ) (ht : t ∈ Icc 0 T) : F.radius t ∈ Ioo (b-a) (b+a) := by
    have hv := hR (show dist t 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
                                        exact ht.2.trans_lt hTδ)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hv
    exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  have hBox (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr : r ∈ Ioo (b-a) (b+a)) :
      (t,r) ∈ A.region ∧ (t,r) ∈ U ∧ |A.lightSpeed (t,r)| < M := by
    apply hGood
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1,abs_lt]
    exact ⟨ht.2.trans_lt (hTa.trans haε),by
      have hl := hr.1
      have hu := hr.2
      constructor <;> linarith only [hl,hu,haε]⟩
  let J : PilotGrazingChart G :=
    { T := T
      lo := b-a
      hi := b+a
      A := L
      M := M
      v := fun t r => A.lightSpeed (t,r)
      V := fun t r => A.shift (t,r)
      R := F.radius
      time_pos := hT
      radius_pos := sub_pos.mpr hab
      lip_nonneg := L.coe_nonneg
      speed_nonneg := hM.le
      initial_face := F.initial_radius
      face := fun t ht => ⟨F.parameter t,F.original_face t ⟨ht.1,ht.2.trans_lt hTF⟩,
        F.graph t ⟨(neg_lt_zero.mpr F.time_pos).trans_le ht.1,ht.2.trans_lt hTF⟩⟩
      face_ode := fun t ht => F.deriv_radius t
        ⟨(neg_lt_zero.mpr F.time_pos).trans_le ht.1,ht.2.trans_lt hTF⟩
      radial_symbol := fun t ht y hy p =>
        uprightCone A (hBox t ht ‖y‖ hy).1 ((sub_pos.mpr hab).trans hy.1)
      radial_smooth := by
        intro t ht r hr
        have htr := A.open_region.mem_nhds (hBox t ht r hr).1
        have hPair : ContDiffAt ℝ 2 (fun r : ℝ => (t,r)) r := by fun_prop
        exact ⟨((A.lightSpeed_smooth.contDiffAt htr).comp r hPair).differentiableAt (by norm_num),
          ((A.shift_smooth.contDiffAt htr).comp r hPair).differentiableAt (by norm_num)⟩
      speed := fun t ht r hr => (hBox t ht r hr).2.2.le
      inward_lip := by
        intro t ht r hr
        have h := hLip.dist_le_mul _ (hBox t ht r hr).2.1 _ (hBox t ht _ (hRad t ht)).2.1
        rw [Prod.dist_eq] at h
        simpa [S,Real.dist_eq,abs_sub_comm r (F.radius t)] using h }
  exact ⟨J,⟨by dsimp only [J]; linarith,by dsimp only [J]; linarith⟩,rfl,rfl,rfl⟩

/-- One actual predicted diamond supplies the entire chart and its signed unit-carrier germ
from the radial ADM coefficients and the inward rim tangent. -/
theorem exists_pilotGrazingChart_of_ADM (A : PilotRadialADM G)
    (hin : 0 < deriv (pilotBondiRadius G) G.rim + A.shift (0,b) *
      deriv (pilotBondiTime G) G.rim) (O : ScalarModel.Null.Disk) :
    ∃ J : PilotGrazingChart G, b ∈ Ioo J.lo J.hi ∧
      ∃ U : Set (ℝ × Space3 × Space3), IsOpen U ∧ (0,b • O.center,-O.center) ∈ U ∧
        ContDiffOn ℝ 2 (fun a : ℝ × Space3 × Space3 =>
          ScalarModel.Stations.coneFrequency G.g a.1 a.2.1 a.2.2) U := by
  obtain ⟨F⟩ := exists_pilotBondiFace A hin
  obtain ⟨J,hb,_,_,_⟩ := exists_pilotGrazingChart_of_bondiFace A F
  exact ⟨J,hb,A.smoothConeAtRim O.unit⟩

/-- The radial ADM representative and inward Bondi tangent give the
canonical launch and fixed-time margins on the original predicted diamond. -/
theorem exists_pilotGrazing_predictedRay_of_ADM (A : PilotRadialADM G)
    (hin : 0 < deriv (pilotBondiRadius G) G.rim + A.shift (0,b) *
      deriv (pilotBondiTime G) G.rim) (D : PilotSettings.Design) (O : ScalarModel.Null.Disk) :
    ∃ J : PilotGrazingChart G, ∃ τ > 0, τ ≤ J.T ∧ ∀ᶠ N : ℕ in atTop,
      ∀ K > 0, ∃ y p : ℝ → Space3,
        ScalarModel.Stations.ray G.g 0 τ y p ∧
        y 0 = (b - D.depth / N) • O.center ∧
        b - ‖y 0‖ = D.depth / N ∧ ‖p 0‖ = K ∧
        1 - (⟪y 0,p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N ∧
        StationPlacement.direction (y 0) = O.center ∧
        ∀ t ∈ Icc 0 τ,
          ‖y t‖ ∈ Ioo J.lo J.hi ∧ K / 2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 * K ∧
          D.depth / (2 * N) ≤ J.R t - ‖y t‖ ∧ J.R t - ‖y t‖ ≤ 2 * D.depth / N ∧
          ⟪y t,p t⟫_ℝ < 0 ∧
          Metric.ball (StationPlacement.direction (y t)) (O.radius / 2) ⊆ O.region := by
  obtain ⟨J,hb,U,hU,hRim,hSmooth⟩ := exists_pilotGrazingChart_of_ADM A hin O
  exact ⟨J,exists_pilotGrazing_predictedRay J D O hb hU hRim hSmooth⟩

end QG.Scalar.Laboratory.NativePilotAdmission
