import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
import QG.Scalar.Fields.Returns.Sharp.SharpAnnularPrice

/-! Composition on growing comoving energy cuts. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic

variable {c : Constants} {x : Realized c} {L : ℕ → ℝ}

/-- On every slightly smaller growing ball the graph transfer can
use arbitrarily little positive slack. -/
def CappedOrders (x : Realized c) (L : ℕ → ℝ) (U : ℕ → Op x.H) : Prop :=
  ∀ m p : ℝ, 0 < m → m < p → ∀ ρ : ℝ, 0 < ρ → ρ < 9/10 →
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (x.F.energy.power p) v z →
      x.F.energy.graphBound m (U n (x.F.energy.P (Iic ((L n)^ρ-1)) v)) (C*‖z‖)

/-- The full input price, including the unrestricted tail. -/
def OutgoingOrders (x : Realized c) (U : ℕ → Op x.H) : Prop :=
  ∀ m > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
    Graph (x.F.energy.power (5*m/3)) v z → x.F.energy.graphBound m (U n v) (C*‖z‖)

private theorem outgoing_cut_high {k q R : ℝ} (hq : q ≤ k) (hR : 1 ≤ R)
    {v z : x.H.E} (hz : Graph (x.F.energy.power k) v z) :
    x.F.energy.graphBound q (x.F.energy.P (Ioi (R-1)) v) (R^(-(k-q))*‖z‖) := by
  let E := x.F.energy
  let P := E.P (Ioi (R-1))
  have hAE : ∀ᵐ e ∂E.law (P z), R-1 ≤ e :=
    (response_projection_supported E measurableSet_Ioi z).mono fun _ he =>
      (mem_Ioi.mp he).le
  obtain ⟨y, hy, hyn⟩ := inversePower_price_of_lower_support E
    (sub_nonneg.mpr hq) (sub_nonneg.mpr hR) hAE
  have he := (powerProduct (freeOrbit x.F c.quantum).positive
    (projectionGraph (measurableSet_Ioi (a := R-1)) (powerMeas _) hz) _ _).mp hy
  rw [show k + -(k-q) = q by ring] at he
  rw [show 1+(R-1) = R by ring] at hyn
  have hR₀ := zero_lt_one.trans_le hR
  exact ⟨_, he, hyn.trans (mul_le_mul_of_nonneg_left
    (response_projection_contract E measurableSet_Ioi z) (by positivity))⟩

variable {U V : ℕ → Op x.H}

/-- For the high intermediate projection, spend a larger order on the
first factor. The gap between the input and intermediate cutoffs pays
the entire unrestricted tail cost of the second factor. -/
theorem CappedOrders.comp_with_order (hU : CappedOrders x L U) (hV : CappedOrders x L V)
    (hL : Tendsto L atTop atTop)
    (hFull : ∀ m > (0:ℝ), ∃ q > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      ∀ v z : x.H.E, Graph (x.F.energy.power q) v z →
        x.F.energy.graphBound m (V n v) (C*‖z‖)) :
    CappedOrders x L (fun n => V n * U n) := by
  intro m p hm hp ρ hρ hρ'
  obtain ⟨r, hmr, hrp⟩ := exists_between hp
  obtain ⟨τ, hρτ, hτ⟩ := exists_between hρ'
  obtain ⟨q,hq,D,hD,d⟩ := hFull m hm
  let k := q + ρ*(q+1)/(τ-ρ)
  have hGap := sub_pos.mpr hρτ
  have hqk : q ≤ k := le_add_of_nonneg_right (by positivity)
  have hk := hq.trans_le hqk
  have hPrice : τ * (-(k-q)) + ρ * (k+1) = 0 := by
    dsimp only [k]
    field_simp
    ring
  obtain ⟨A,hA,u⟩ := hU r p (hm.trans hmr) hrp ρ hρ hρ'
  obtain ⟨B,hB,t⟩ := hU k (k+1) hk (by linarith) ρ hρ hρ'
  obtain ⟨C,hC,w⟩ := hV m r hm hmr τ (hρ.trans hρτ) hτ
  refine ⟨C*A+D*B, by positivity, ?_⟩
  filter_upwards [u,t,w,d,hL.eventually (eventually_ge_atTop 1)] with n hu ht hw hd hn
  intro v z hz
  let E := x.F.energy
  let R := (L n)^ρ
  let T := (L n)^τ
  let P := E.P (Iic (R-1))
  let a := U n (P v)
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hLp := zero_lt_one.trans_le hn
  have hR : 1 ≤ R := Real.one_le_rpow hn hρ.le
  have hT : 1 ≤ T := Real.one_le_rpow hn (hρ.trans hρτ).le
  have hLo : E.graphBound m (V n (E.P (Iic (T-1)) a)) (C*A*‖z‖) := by
    obtain ⟨y,hy,hyn⟩ := hu v z hz
    obtain ⟨b,hb,hbn⟩ := hw a y hy
    exact ⟨b,hb,hbn.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hyn hC)⟩
  have hUp : E.graphBound k a (B * R^(k+1) * ‖z‖) := by
    have hAE : ∀ᵐ e ∂E.law (P v), e ≤ R-1 :=
      response_projection_supported E measurableSet_Iic v
    obtain ⟨y,hy,hyn⟩ := positivePower_of_upper_support E hE
      (by positivity : 0 ≤ k+1) (sub_nonneg.mpr hR) hAE
    rw [show 1+(R-1) = R by ring] at hyn
    have hP : P (P v) = P v := by
      change (P * P) v = P v
      rw [show P * P = P by
        dsimp only [P]
        rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]]
    have htn : E.graphBound k (U n (P (P v))) (B * ‖y‖) := ht (P v) y hy
    rw [hP] at htn
    obtain ⟨b,hb,hbn⟩ := htn
    have hPz : ‖P v‖ ≤ ‖z‖ := (response_projection_contract E measurableSet_Iic v).trans
      (powerExpansive hE (hm.trans hp).le hz)
    refine ⟨b,hb,hbn.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hyn.trans (mul_le_mul_of_nonneg_left hPz (by dsimp [R]; positivity))) hB
  have hHi : E.graphBound m (V n (E.P (Ioi (T-1)) a)) (D*B*‖z‖) := by
    obtain ⟨y,hy,hyn⟩ := hUp
    obtain ⟨b,hb,hbn⟩ := outgoing_cut_high hqk hT hy
    obtain ⟨g,hg,hgn⟩ := hd _ _ hb
    have hScale : T^(-(k-q))*R^(k+1) = 1 := by
      dsimp only [T,R]
      rw [← Real.rpow_mul hLp.le, ← Real.rpow_mul hLp.le, ← Real.rpow_add hLp, hPrice,
        Real.rpow_zero]
    have hbz : ‖b‖ ≤ B * ‖z‖ := by
      apply hbn.trans
      calc
        _ ≤ T^(-(k-q))*(B * R^(k+1) * ‖z‖) :=
          mul_le_mul_of_nonneg_left hyn (by dsimp [T]; positivity)
        _ = T^(-(k-q))*R^(k+1)*(B * ‖z‖) := by ring
        _ = _ := by rw [hScale, one_mul]
    exact ⟨g,hg,hgn.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbz hD)⟩
  have hSplit : E.P (Iic (T-1)) a + E.P (Ioi (T-1)) a = a := by
    simpa only [compl_Iic] using response_projection_complement (x := x)
      (Iic (T-1)) measurableSet_Iic a
  have hSum := outgoing_graph_add E hLo hHi
  rw [← map_add, hSplit, ← add_mul] at hSum
  exact hSum

theorem CappedOrders.comp (hU : CappedOrders x L U) (hV : CappedOrders x L V)
    (hL : Tendsto L atTop atTop) (hFull : OutgoingOrders x V) :
    CappedOrders x L (fun n => V n * U n) :=
  hU.comp_with_order hV hL fun m hm => ⟨5*m/3, by positivity, hFull m hm⟩

end QG.Scalar.Dynamics.Radiation
