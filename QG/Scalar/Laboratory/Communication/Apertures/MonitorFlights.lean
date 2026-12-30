import QG.Scalar.Laboratory.Communication.Controllers.FrameDilationFlow
import QG.Scalar.Laboratory.Communication.Apertures.CompactFlights
import QG.Scalar.Laboratory.Communication.Apertures.BandCost
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightMonitor
import QG.Scalar.Laboratory.Communication.Offers.FailureTransfer
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders

/-! The same failure factor measures a full flight in the normalized frame
and the corresponding physical lift. The signed costs pay for the difference
between that lift and the supplied physical columns. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q : ℕ} {δ : ℝ} {U : Canonical.Timing.StockBand A j δ}
  {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H} {H : Hilbert}

theorem dilateFrame_flight (hF : x.F = S.fock c.hbar)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) {E : Envelopes} (hE : U.E = E)
    {d : Op x.H} (hd : U.d = carry (S.scaling (physicalS j)) d)
    {τ σ : State x.H} (hσ : ∀ i, σ.vec i = S.scaling (physicalS j) (τ.vec i))
    (Q : Op x.H) (t h : ℝ) (i : ℕ) :
    ⇑(dilateFrame S j (unitFlightColumn E d (τ.vec i)
      (Q, t / physicalS j, h / physicalS j))) =ᵐ[volume]
      afterRow U σ (carry (S.scaling (physicalS j)) Q) t h i := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have ha : t / physicalS j + 1 = (t + physicalS j) / physicalS j := by
    rw [add_div, div_self hS.ne']
  simp only [unitFlightColumn, ha, dilateFrame_dialFlow hF, dilateFrame_row,
    dilateFrame_packetMap, ← hd, ← hσ, ← hE]
  let v := packetMap x U.E j (σ.vec i)
  let u := dialFlow x j U.d (t + physicalS j) v
  let R := carry (S.scaling (physicalS j)) Q
  let r := R.compLp u
  filter_upwards [dialFlow_eq_lowWait U hB h r, R.coeFn_compLp u,
    dialFlow_eq_lowWait U hB (t + physicalS j) v, packetMap_ae U.E j (σ.vec i)]
      with X hy hr hu hv
  change v X = _ at hv
  change u X = _ at hu
  change r X = _ at hr
  change dialFlow x j U.d h r X = _
  rw [hy, hr, hu, hv, map_smul]
  rfl

def monitorMap (S : Sectors x.H) (j : ℕ) (T : x.H.E →L[ℂ] FrameSpace x.H)
    (V : x.H.E →L[ℂ] H.E) : FrameSpace x.H →L[ℂ] H.E :=
  V.comp ((unitaryOp x.J).comp (T.adjoint.comp (dilateFrame S j).toContinuousLinearMap))

theorem monitorMap_bound (hT : BandReader x S j T)
    {V : x.H.E →L[ℂ] H.E} (hV : ‖V‖ ≤ 2) (u : FrameSpace x.H) :
    ‖monitorMap S j T V u‖ ≤ 2 * ‖u‖ := by
  change ‖V (x.J (T.adjoint (dilateFrame S j u)))‖ ≤ _
  refine (V.le_of_opNorm_le hV _).trans ?_
  rw [x.J.norm_map]
  exact mul_le_mul_of_nonneg_left ((hT.adjoint_bound _).trans_eq
    ((dilateFrame S j).norm_map _)) zero_le_two

theorem flightMonitor_of_unit (hF : x.F = S.fock c.hbar) (hT : BandReader x S j T)
    {V : x.H.E →L[ℂ] H.E} (hV : ‖V‖ ≤ 2)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) {E : Envelopes} (hE : U.E = E)
    {d : Op x.H} (hd : U.d = carry (S.scaling (physicalS j)) d)
    {τ σ : State x.H} (hσ : ∀ i, σ.vec i = S.scaling (physicalS j) (τ.vec i))
    {rows₀ rows : Set (Op x.H)} (hRows : carry (S.scaling (physicalS j)) '' rows₀ = rows)
    (hf : ∀ Q ∈ returns rows, ∀ t ∈ Icc (-physicalS j) (4 * physicalS j),
      ∀ h : ℝ, |h| ≤ 5 * physicalS j →
        FrameEstimate U.labels U.P (afterRow U σ Q t h) (rapidCost j 1))
    {B : ℝ} (hPos : 0 < B)
    (hCost : 2 * (ENNReal.ofReal ((j : ℝ)^(-2 * (q : ℤ))) + bandLoss j (rapidCost j 1)) ≤
      ENNReal.ofReal (B / 10))
    (hUnit : ∀ Q ∈ returns rows₀, ∀ t ∈ Icc (-1 : ℝ) 4, ∀ h : ℝ, |h| ≤ 5 →
      (∑' i, ENNReal.ofReal
        (‖monitorMap S j T V (unitFlightColumn E d (τ.vec i) (Q,t,h))‖ ^ 2)) ≤
          ENNReal.ofReal (B / 10)) :
    FlightMonitor U q rows σ V B := by
  intro Q hQ t ht h hh a v hc
  have hFrame := hf Q hQ t ht h hh
  rw [← hRows, returns_carry] at hQ
  obtain ⟨Q, hQ, rfl⟩ := hQ
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have ht' : t / physicalS j ∈ Icc (-1 : ℝ) 4 :=
    ⟨(le_div_iff₀ hS).mpr (by simpa only [neg_one_mul] using ht.1),
      (div_le_iff₀ hS).mpr ht.2⟩
  have hh' : |h / physicalS j| ≤ 5 := by
    rw [abs_div, abs_of_pos hS]
    exact (div_le_iff₀ hS).mpr hh
  let z := physicalLift x T a j hFrame.finite
  have hz : (∑' i, ENNReal.ofReal (‖V (z i)‖ ^ 2)) ≤ ENNReal.ofReal (B / 10) := by
    refine le_of_eq_of_le (tsum_congr fun i => ?_) (hUnit Q hQ _ ht' _ hh')
    have he := Lp.ext ((hFrame.finite i).coeFn_toLp.trans
      (dilateFrame_flight hF hB hE hd hσ Q t h i).symm)
    simp only [z, physicalLift, bandLift, he, map_smul, norm_smul, cis,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    rfl
  refine (aperture_failure_columns_le V hV v z hz
    ((hT.costThrough_lift hFrame hc).trans hCost)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

end QG.Scalar.Measurements.Laboratory
