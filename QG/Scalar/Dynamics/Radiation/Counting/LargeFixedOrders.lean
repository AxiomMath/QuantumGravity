import QG.Scalar.Dynamics.Radiation.Shifts.CappedShift
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

/-! The complement of the comoving cap absorbs polynomial loss by a fixed input order. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral
open private outgoing_cut_high from QG.Scalar.Dynamics.Radiation.Shifts.CappedOrders
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

/-- A fixed higher input order pays the polynomial physical exit price off the cap. -/
theorem closingList_prices_of_polynomial (w : Field x) (d : History) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hL : Tendsto L atTop atTop)
    (cap : CappedOrders x L (comovingExit w d L b))
    (price : ∀ p ≥ (0:ℝ), ∃ k ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (x.F.energy.power k) v z →
        x.F.energy.graphBound p (exitRun w d (L n) (b n) v) (C * (L n)^D * ‖z‖)) :
    ClosingListLowPrices x.F.energy (comovingExit w d L b) L ∧
    ClosingListGlobalPrices x.F.energy (comovingExit w d L b) := by
  have hE := (freeOrbit x.F c.quantum).positive
  constructor
  · intro p q hp hpq _
    let m := (p+q)/2
    have hpm : p < m := by dsimp [m]; linarith
    have hmq : m < q := by dsimp [m]; linarith
    obtain ⟨C, hC, onCap⟩ := cap m q (hp.trans_lt hpm) hmq (1/100) (by norm_num) (by norm_num)
    refine ⟨C, hC, ?_⟩
    filter_upwards [onCap] with n hn v z hz
    obtain ⟨y, hy, hyN⟩ := hn v z hz
    obtain ⟨u, hu, huN⟩ := powerMono hE hpm.le hy
    exact ⟨u, hu, huN.trans hyN⟩
  · intro p hp
    let m := p+1
    have hm : 0 < m := by dsimp [m]; linarith
    obtain ⟨k, hk, D, hD, C, hC, physical⟩ := price m hm.le
    let K := max (m+1) (k + 100*(m+D))
    have hKTail : k + 100*(m+D) ≤ K := le_max_right _ _
    have hkK : k ≤ K := by linarith
    obtain ⟨A, hA, onCap⟩ := cap m (m+1) hm (lt_add_of_pos_right _ zero_lt_one) (1/100)
      (by norm_num) (by norm_num)
    refine ⟨K, A+C, add_nonneg hA hC, ?_⟩
    filter_upwards [onCap, physical, hL.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hLow hPhysical hn
    intro v z hz
    let E := x.F.energy
    let R := (L n)^(1/100 : ℝ)
    let U := comovingExit w d L b n
    have hLn := zero_lt_one.trans_le hn
    have hR : 1 ≤ R := Real.one_le_rpow hn (by norm_num)
    obtain ⟨a, ha, haN⟩ := powerMono hE (le_max_left (m+1) (k + 100*(m+D))) hz
    obtain ⟨u, hu, huN⟩ := hLow v a ha
    have hlo : E.graphBound m (U (E.P (Iic (R-1)) v)) (A*‖z‖) :=
      ⟨u, hu, huN.trans (mul_le_mul_of_nonneg_left haN hA)⟩
    obtain ⟨zHigh, hHigh, hzHigh⟩ := outgoing_cut_high hkK hR hz
    have incident : x.F.energy.graphBound k
        (x.F.scaling (L n) (x.F.energy.P (Ioi (R-1)) v)) ‖zHigh‖ := by
      rw [hF] at hHigh ⊢
      have h := sharpReturn_scaling_power c S hLn hk hHigh
      rw [max_eq_left (inv_le_one_of_one_le₀ hn), Real.one_rpow, one_mul] at h
      exact h
    obtain ⟨zScaled, hzScaled, hzScaledN⟩ := incident
    obtain ⟨y, hy, hyN⟩ := hPhysical _ _ hzScaled
    have output : E.graphBound m (U (E.P (Ioi (R-1)) v)) ((L n)^m * ‖y‖) := by
      change x.F.energy.graphBound m ((x.F.scaling (L n)).symm
        (exitRun w d (L n) (b n) (x.F.scaling (L n) (x.F.energy.P (Ioi (R-1)) v)))) _
      rw [hF] at hy ⊢
      have h := sharpReturn_inverseScaling_power c S hLn hm.le hy
      rw [max_eq_right hn] at h
      exact h
    have hDecay : (L n)^m * (L n)^D * R^(-(K-k)) ≤ 1 := by
      dsimp only [R]
      rw [← Real.rpow_mul hLn.le, ← Real.rpow_add hLn, ← Real.rpow_add hLn]
      calc
        _ ≤ (L n)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
        _ = 1 := Real.rpow_zero _
    have hhi : E.graphBound m (U (E.P (Ioi (R-1)) v)) (C*‖z‖) := by
      obtain ⟨u, hu, huN⟩ := output
      refine ⟨u, hu, huN.trans ?_⟩
      calc
        _ ≤ (L n)^m * (C * (L n)^D * ‖zScaled‖) :=
          mul_le_mul_of_nonneg_left hyN (by positivity)
        _ ≤ (L n)^m * (C * (L n)^D * (R^(-(K-k)) * ‖z‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hzScaledN.trans hzHigh) (by positivity)) (by positivity)
        _ = ((L n)^m * (L n)^D * R^(-(K-k))) * (C*‖z‖) := by ring
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hDecay (mul_nonneg hC (norm_nonneg z))
    have hSum := outgoing_graph_add E hlo hhi
    rw [← map_add, rareReturn_spectral_compl E (R-1) v, ← add_mul] at hSum
    obtain ⟨u, hu, huN⟩ := hSum
    obtain ⟨t, ht, htN⟩ := powerMono hE (le_add_of_nonneg_right zero_le_one : p ≤ m) hu
    exact ⟨t, ht, htN.trans huN⟩

end QG.Scalar.Dynamics.Radiation
