import QG.Scalar.Measurements.Stations.Writing.StationSwitchCommand
import QG.Scalar.Measurements.Stations.Writing.StationCopyMotion
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow

/-! Local pulse time and off-pulse constancy for an enabled ordinary command. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Canonical QG.Canonical.Stations
open QG.Canonical.StationFlags QG.Boson QG.Recognition Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationAppliedCommand {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {Q : Prior e χ b H} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis) (β : Q.box)
    {L σ : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hp : pulse h σ)
    {ι : Type} [Fintype ι] (lab : Apparatus x)
    (T : OscFrame w ι) (I : Finset ι) (A : Op lab.H) (t b₀ t₀ : ℝ)
    (hl : 0 ≤ t-σ) (hr : t+σ ≤ Q.time) (hs : t₀ ≤ t-σ)
    {D Y : Hilbert} (P : Split lab.H D Y) (U : ℝ → Unitary Y Y) :
    let g := returnedGroup w S (Q.z β.val) L t T I
    let R := stationDateReturn a F basis hx lab S (Q.z β.val) hL t T I
    let G := stationOrdinaryCommand lab L b₀ t h A (fun s => (R s).identify) True
    (∀ s, StationMatrixOn lab.split (g (s-t)) (pullOp (R s).identify A)) →
    StationSolution (fun s => P.left.pull (G s)) t₀ U →
    ∃ R' : ∀ s, Return lab T I (fun _ => g s),
      (∀ s, (R' s).identify = (R (t+s)).identify) ∧
      (∀ v, ContinuousOn (fun s => pullOp (R' s).identify A v) (Icc (-σ) σ)) ∧
      (∀ s ≤ t-σ, ∀ v, U s v = v) ∧
      (∀ s ≥ t+σ, U s = U (t+σ)) ∧
      ∀ s ∈ Icc (-σ) σ, ∀ v, HasDerivAt (fun r => U (t+r) v)
        ((-Complex.I*(h s:ℂ)) • (U (t+s) v + stationWaitedCut P (R' s) A L b₀ (t+s)
          (U (t+s) v))) s := by
  intro g R G hMatrix hSolution
  have hTranslate (s : ℝ) : t+s-t = s := by ring
  let R' (s : ℝ) : Return lab T I (fun _ => g s) :=
    { identify := (R (t+s)).identify
      equipment := (R (t+s)).equipment
      axes := by
        simpa only [g, R, hTranslate] using (R (t+s)).axes }
  have hContinuous := stationReturnContinuous hΦ β hL t T I A R hMatrix
  have hDate : MapsTo (fun s : ℝ => t+s) (Icc (-σ) σ) (Icc 0 Q.time) := by
    intro s hmem
    exact ⟨hl.trans (by linarith [hmem.1]), (by linarith [hmem.2] : t+s ≤ t+σ).trans hr⟩
  have hOff (s : ℝ) (hs : s-t ∉ Icc (-σ) σ) : h (s-t) = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun hmem => hs (hp.2.2.1 hmem))).eq_of_nhds
  have hProfile : Continuous (fun s : ℝ => h (s-t)) :=
    (hp.2.1 0).continuous.comp (continuous_id.sub continuous_const)
  have hLeftOpen : EqOn (fun s : ℝ => h (s-t)) (fun _ => 0) (Iio (t-σ)) := by
    intro s hs
    exact hOff s (fun hm => by linarith [mem_Iio.mp hs, hm.1])
  have hRightOpen : EqOn (fun s : ℝ => h (s-t)) (fun _ => 0) (Ioi (t+σ)) := by
    intro s hs
    exact hOff s (fun hm => by linarith [mem_Ioi.mp hs, hm.2])
  have hLeft : EqOn (fun s : ℝ => h (s-t)) (fun _ => 0) (Iic (t-σ)) := by
    simpa only [closure_Iio] using hLeftOpen.closure hProfile continuous_const
  have hRight : EqOn (fun s : ℝ => h (s-t)) (fun _ => 0) (Ici (t+σ)) := by
    simpa only [closure_Ioi] using hRightOpen.closure hProfile continuous_const
  have hZero (s : ℝ) (v : Y.E) (hz : h (s-t) = 0) :
      HasDerivAt (fun r => U r v) 0 s := by
    simpa [G, stationOrdinaryCommand, hz] using hSolution.2 s v
  have hConst {V : Set ℝ} (hV : Convex ℝ V)
      (hOutside : EqOn (fun s : ℝ => h (s-t)) (fun _ => 0) V)
      {s u : ℝ} (hs : s ∈ V) (hu : u ∈ V) (v : Y.E) : U u v = U s v := by
    have hNorm := hV.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hZero r v (hOutside hr)).hasDerivWithinAt)
      (fun _ _ => norm_zero.le) hs hu
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hNorm
  refine ⟨R', fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (hContinuous v).comp
      ((continuous_const.add continuous_id).continuousOn) hDate
  · intro s hDateLeft v
    exact (hConst (convex_Iic _) hLeft (mem_Iic.mpr hs) hDateLeft v).trans (hSolution.1 v)
  · intro s hs
    apply LinearIsometryEquiv.ext
    intro v
    exact hConst (convex_Ici _) hRight (mem_Ici.mpr le_rfl) hs v
  · intro s _ v
    have hAt := (hSolution.2 (t+s) v).scomp s ((hasDerivAt_id' s).const_add t)
    simpa [Function.comp_def, G, stationOrdinaryCommand, stationWaitedCut, R', hTranslate, P.left.total] using hAt

end QG.Scalar.Measurements.Stations
