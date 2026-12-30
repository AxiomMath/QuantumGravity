import QG.Scalar.Measurements.Stations.Rays.StationCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCutProjections
import QG.Scalar.Measurements.Stations.Rays.StationCutRegularity

/-! The same equatorial Cauchy profiles on the two physical cuts. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

open private polarOrder from QG.Scalar.Measurements.Stations.Rays.StationCutProjections
open private cut_time_one from QG.Scalar.Measurements.Stations.Rays.StationCutRegularity

set_option autoImplicit false

private theorem stationShiftCuts_time {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : QuotientPoint → F} {x d : ℝ} (hx : x < d)
    (hu : DifferentiableAt ℝ U (0,x)) (hv : DifferentiableAt ℝ V (0,x))
    (h : EqOn (fun t : ℝ => U (t,x)) (fun t : ℝ => V (t,x)) (Icc 0 (d-x))) :
    fderiv ℝ U (0,x) (1,0) = fderiv ℝ V (0,x) (1,0) := by
  have hLine := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  have hLeft := hu.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLine
  have hRight := hv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLine
  have hPos : 0 < d-x := sub_pos.mpr hx
  have hZero : (0 : ℝ) ∈ Icc 0 (d-x) := ⟨le_rfl,hPos.le⟩
  have hUnique := uniqueDiffOn_Icc hPos 0 hZero
  exact (hLeft.hasDerivWithinAt.derivWithin hUnique).symm.trans
    ((hRight.hasDerivWithinAt.congr h (h hZero)).derivWithin hUnique)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.matchFields (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {d : ℝ} {Z : SeedBox e hχ d τ p} {T : Amp → FaceAffineL2 (Z.D θ).B}
    (R₀ : StationRankBox D Z) (hθ₀ : θ ∈ closedBall p Z.r)
    (C₀ : StationRankCone D Z θ (fun q => R₀.u (θ,q)) (fun q => R₀.v (θ,q)) T)
    (hd : d ≤ b) {W W₀ : Profile} (Y : StationCapField C W) (Y₀ : StationCapField C₀ W₀)
    (waves : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ d → 0 < q.2 →
      (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 → Y₀.scalar j q = Y.scalar j q) ∧
      (∀ m, Y₀.polar m q = Y.polar m q))
    (con : ∀ x ∈ Ioo 0 d, ∀ m : StationPolarIndex,
      stationPolarConnection C₀.P (D.bondi θ d) m.eigen (0,x) =
      stationPolarConnection C.P (D.bondi θ b) m.eigen (0,x))
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    ∃ q r : StationCutSlot S P → ℝ → ℝ,
      (∀ i, StationCutRegular b (q i) (r i)) ∧
      Y.cut S P = stationCauchyCut b true q r ∧
      Y₀.cut S P = stationCauchyCut d true q r := by
  let q : StationCutSlot S P → ℝ → ℝ :=
    Sum.elim (fun j x => Y.scalar j.val (0,x)) (fun m x => Y.polar m.1.val (0,x) m.2)
  let r : StationCutSlot S P → ℝ → ℝ :=
    Sum.elim (fun j x => stationWaveTime (Y.scalar j.val) 1 (0,x))
      (fun m x => Y.polarMomentum m.1.val x m.2)
  have hb := C.P.radius_pos
  have hd₀ := C₀.P.radius_pos
  have hOuter (i : StationCutSlot S P) : StationCutRegular b (q i) (r i) := by
    rcases i with j | ⟨m,i⟩
    · exact (Y.ordinary j.val (ho j.val j.property)).1.equator hb
    · exact R.polarEquator hθ C Y m.val i
  have hInner (i : StationCutSlot S P) : StationCutRegular d (q i) (r i) :=
    ⟨fun x hx => (hOuter i).1 x (Icc_subset_Icc_right hd hx),
      (hOuter i).2.1, (hOuter i).2.2.mono (Icc_subset_Icc_right hd)⟩
  refine ⟨q,r,hOuter,PiLp.ext ?_,PiLp.ext ?_⟩
  · rintro (j | ⟨m,i⟩)
    · rfl
    · simp only [StationCapField.cut, stationCutJoin, stationCauchyCut, PiLp.toLp_apply,
        stationCutIndex, Sum.elim_inr, polarOrder, q, r]
  · rintro (j | ⟨m,i⟩)
    · have hj := ho j.val j.property
      apply stationCutMode_congr hd₀ (order true j.val)
        ((Y₀.ordinary j.val hj).1.equator hd₀) (hInner (Sum.inl j))
      intro x hx
      have hAt : (0 : ℝ)+x ≤ d := by simpa only [zero_add] using hx.2.le
      have hLeft := ((Y₀.ordinary j.val hj).1.regular (0,x) le_rfl hAt hx.1).differentiableAt (by decide)
      have hRight := ((Y.ordinary j.val hj).1.regular (0,x) le_rfl (hAt.trans hd) hx.1).differentiableAt (by decide)
      refine ⟨(waves (0,x) le_rfl hAt hx.1).1 j.val hj, ?_⟩
      change stationWaveTime (Y₀.scalar j.val) 1 (0,x) =
        stationWaveTime (Y.scalar j.val) 1 (0,x)
      rw [cut_time_one hLeft, cut_time_one hRight]
      exact stationShiftCuts_time hx.2 hLeft hRight fun u hu =>
        (waves (u,x) hu.1 (by linarith [hu.2]) hx.1).1 j.val hj
    · simp only [StationCapField.cut, stationCutJoin, stationCauchyCut, PiLp.toLp_apply,
        stationCutIndex, Sum.elim_inr, polarOrder]
      apply stationCutMode_congr hd₀ m.val.1.val
        (R₀.polarEquator hθ₀ C₀ Y₀ m.val i) (hInner (Sum.inr (m,i)))
      intro x hx
      have hAt : (0 : ℝ)+x ≤ d := by simpa only [zero_add] using hx.2.le
      have hLeft := ((Y₀.coupled m.val).1.wave (0,x) le_rfl hAt hx.1).1.differentiableAt (by decide)
      have hRight := ((Y.coupled m.val).1.wave (0,x) le_rfl (hAt.trans hd) hx.1).1.differentiableAt (by decide)
      have hValue := (waves (0,x) le_rfl hAt hx.1).2 m.val
      have hTime := stationShiftCuts_time hx.2 hLeft hRight fun u hu =>
        (waves (u,x) hu.1 (by linarith [hu.2]) hx.1).2 m.val
      refine ⟨congrFun hValue i, ?_⟩
      change Y₀.polarMomentum m.val x i = Y.polarMomentum m.val x i
      simp only [StationCapField.polarMomentum, con x hx m.val, hValue, hTime]

end QG.Scalar.Measurements.Stations
