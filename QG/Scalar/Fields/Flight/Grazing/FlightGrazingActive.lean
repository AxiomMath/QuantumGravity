import QG.Scalar.Fields.Flight.Instruments.FlightAxisMatrix
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingOn
import QG.Scalar.Fields.Flight.Instruments.FlightWaitedMatrix

/-! Uniform physical transfer of the two endpoint banks, including
the switched coefficient vectors, their explicit jets and squares. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition
open Canonical.StationFlags Canonical.StationSources Canonical.Stations QG.Scalar.Measurements.Stations
open QG.Scalar.Laboratory.NativePilotAdmission
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private stationReturnInverse_valid stationReturnInverse_pair
  from QG.Scalar.Measurements.Stations.Readout.StationReturnFrame
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private flight_pull_mul from QG.Scalar.Fields.Flight.Instruments.FlightWaitedMatrix

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem flight_grazing_shift {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b l C : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} (T : PilotPlan w P N l C)
    (hL : 0 < l) (i : Fin 6) (r : ScalarModel.Stations.Record) {y p u date E}
    (hs : T.sites i r = .grazing y p u date E) (side : Bool) (U : Tangent)
    (hq : ∀ j, Amplitude ((E side).q (T.K i) j))
    (hp : ∀ j, Amplitude ((E side).p (T.K i) j)) :
    let g := pilotBandAxes U (E side) (T.K i)
    Shift (fun j => g (j,false)) (fun j => g (j,true)) := by
  intro g
  have hAxes := ((grazingWindow_data T i r hs).1 side).2.2.2.2.1
  change Shift (fun j => U.inverse ((E side).q (T.K i) j))
    (fun j => U.inverse ((E side).p (T.K i) j))
  refine ⟨fun j => ⟨stationReturnInverse_valid U (hq j),
    stationReturnInverse_valid U (hp j)⟩, fun j k => ?_⟩
  rw [stationReturnInverse_pair U (hq j) (hq k), stationReturnInverse_pair U (hp j) (hp k),
    stationReturnInverse_pair U (hq j) (hp k)]
  simpa only [(hAxes j).1, (hAxes k).1, (hAxes j).2, (hAxes k).2, dilate_pair hL]
    using (E side).frame.skew.2 j k

/-- Only the undilated tensor axes are tested for compactness. The
occupation cut can change with the scale. The coefficient bound may
be chosen after the array size and before any of the settings. -/
theorem flight_grazing_active {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ} {H : Harmonics}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    {J Y : Hilbert} (Q : Split x.H J Y)
    (N : ℕ) (C₀ M : ℝ) {V Z : Set Y.E} (hV : IsCompact V) (hZ : IsCompact Z) :
    let P := B.prior hτ A I hI
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ (T : PilotPlan w P N l C₀)
      (β : P.box) (i : Fin 6) (r : ScalarModel.Stations.Record) {y p u date E},
      T.sites i r = .grazing y p u date E →
      ∀ (side : Bool) (s : ℝ), s ∈ bumpDates u (date side) →
      let a := T.arms i r
      let F := E side
      let cap := C₀ * (a.P : ℝ)
      let X := fun d => grazingCompression F.frame F.cut cap d
      let g := pilotBandAxes (S [(P.z β.val,s)]) F (T.K i)
      (∀ j, F.q (T.K i) j ∈ K ∧ F.p (T.K i) j ∈ K) →
      ∀ R : Unitary x.H x.H, (∀ j (t : ℝ) v, w.W (t • axis F.frame j) (R v) =
        R (x.F.D (t • g j) v)) →
      Shift (fun j => g (j,false)) (fun j => g (j,true)) ∧
      a.cut s * a.generator s * a.cut s = X (F.coefficients s) ∧
      ∀ d, 2 * ‖grazingQuadratureVector d‖ * Real.sqrt cap ≤ M →
        ‖X d‖ ≤ M ∧ ∀ v ∈ V,
        let U := (entrance w (P.z β.val) l).trans (x.wait (l*s))
        let D := Q.left.pull (pullOp U (X d))
        let G := Q.left.pull (pullOp R (X d))
        (G v ∈ Z → ‖D v - G v‖ ≤ ε) ∧ ((G^2) v ∈ Z → ‖(D^2) v - (G^2) v‖ ≤ ε) := by
  intro P ε hε
  let count := ⌊C₀ * (N:ℝ)^(3/4:ℝ)⌋₊
  have hAll := eventually_all.mpr fun n : Fin (count+1) =>
    flight_axis_matrix h hv Q n.val hV hZ (max M (M^2)) ε hε
  filter_upwards [hAll, eventually_gt_atTop (0 : ℝ)] with l hl hL T β i r y p₀ u date E
    hs side s ht a F cap X g hK R hR
  have hEnd := (grazingWindow_data T i r hs).1 side
  have hAxes := hEnd.2.2.2.2.1
  have hCount : F.n ≤ count := Nat.le_floor hEnd.2.2.2.1
  have hDate := T.limits.2.2 i r
  have hTime := hEnd.2.1 ht
  have hStop : s ≤ τ/2 := (hTime.2.trans hDate.2.1).trans T.limits.2.1.le
  have hTime' : s ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans ((T.limits.1.trans hDate.1).trans hTime.1),
      hStop.trans (half_le_self hτ.le)⟩
  let f (j : AxisIndex (Fin F.n)) := if j.2 then F.p (T.K i) j.1 else F.q (T.K i) j.1
  have hTensor := (flight_pilot_tensor T i r).2
  rw [hs] at hTensor
  have hf (j : AxisIndex (Fin F.n)) : f j ∈ K ∧ TensorOnly (f j) := by
    rcases j with ⟨j,b⟩
    cases b
    · exact ⟨(hK j).1,Eventually.of_forall (fun k => (hTensor side j k).1)⟩
    · exact ⟨(hK j).2,Eventually.of_forall (fun k => (hTensor side j k).2)⟩
  have hDilate (j : AxisIndex (Fin F.n)) : dilate l (f j) = axis F.frame j := by
    rcases j with ⟨j,b⟩
    cases b
    · exact (hAxes j).1.symm
    · exact (hAxes j).2.symm
  let U := S [(P.z β.val,s)]
  have hq (j : Fin F.n) := hv _ (hK j).1
  have hp (j : Fin F.n) := hv _ (hK j).2
  have hShift := flight_grazing_shift T hL i r hs side U hq hp
  have hLift := hl ⟨F.n,Nat.lt_succ_of_le hCount⟩ β.val β.property s hTime' f hf hShift R
    (fun j t v => by rw [hDilate]; exact hR j t v)
  obtain ⟨hEq,hOn⟩ := flight_grazing_on T i r hs side Q U R hR
  refine ⟨hShift,hEq s ht,?_⟩
  intro d hM
  obtain ⟨_,hNorm,hLocal,hSquare⟩ := hOn d
  have hBound : ‖X d‖ ≤ M := hNorm.trans hM
  refine ⟨hBound,?_⟩
  intro v hInput W D G
  have hPower (Y₀ : Unitary x.H x.H) :
      Q.left.pull (pullOp Y₀ (X d ^ 2)) = (Q.left.pull (pullOp Y₀ (X d)))^2 := by
    rw [pow_two,flight_pull_mul,← stationLeft_mul,pow_two]
  refine ⟨hLift (X d) hLocal (hBound.trans (le_max_left ..)) v hInput,?_⟩
  have hBound' : ‖X d ^ 2‖ ≤ max M (M^2) := by
    rw [pow_two]
    exact (norm_mul_le _ _).trans ((pow_two (‖X d‖)).symm.le.trans
      ((pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans (le_max_right ..)))
  have hSquare' := hLift (X d ^ 2) (by rw [hPower]; exact hSquare) hBound' v hInput
  dsimp only at hSquare'
  rw [hPower,hPower] at hSquare'
  exact hSquare'

end QG.Scalar.Fields
