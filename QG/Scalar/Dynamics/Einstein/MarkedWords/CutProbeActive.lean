import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbe
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalCappedTail
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial

/-! Rapid active-energy tails of the cut probe on each region where it is local. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Integration (cutWeyl_powerPolynomial)

namespace QG.Scalar.Dynamics.Radiation

open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private impulse_active_graph_of_cap from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalCappedTail

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

theorem probePiece_weight {c : Constants} (z : Label) (m : ℕ) (a : ProbePoint)
    {H : Set Space3} (hH : MeasurableSet H) :
    Amplitude (weightAmp (labelWeight m) (H.indicator (probeLeg c z a))) ∧
      normAmp (weightAmp (labelWeight m) (H.indicator (probeLeg c z a))) ≤
        normAmp (weightAmp (labelWeight m) (amplitude c.hbar z)) := by
  let w := H.indicator (labelWeight m)
  have hL := zero_lt_one.trans_le a.hL
  obtain ⟨hf, hfW, hfN⟩ := response_scaled_label_weight (c := c) z hL a.b m
  simp only [max_eq_left (inv_le_one_of_one_le₀ a.hL), max_eq_right a.hL, one_pow, one_mul] at hfN
  have hPow : a.L^(3/4 : ℝ) ≤ a.L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le a.hL
      (by norm_num : (3/4 : ℝ) ≤ 1)
  have hScale : |a.b| * a.L^(3/4 : ℝ) ≤ 1 :=
    (mul_le_mul a.hb hPow (Real.rpow_nonneg hL.le _) (inv_nonneg.mpr hL.le)).trans_eq
      (inv_mul_cancel₀ hL.ne')
  have hEq : weightAmp (labelWeight m) (H.indicator (probeLeg c z a)) = weightAmp w (probeLeg c z a) := by
    funext k
    by_cases hk : k ∈ H <;> simp [w, weightAmp, hk]
  rw [hEq]
  obtain ⟨hw, hwN⟩ := weightAmp_budget (w := w) hf
    ((LabelBounds.measurable_labelWeight m).indicator hH) hfW zero_le_one (fun k => by
      by_cases hk : k ∈ H <;> simp [w, hk])
  exact ⟨hw, (hwN.trans_eq (one_mul _)).trans
    (hfN.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hScale))⟩

/-- An incident active cap at a strictly smaller power gives arbitrary
decay of the upper active-energy tail, uniformly over probe points. -/
theorem probePiece_active_tail {c : Constants} (z : Label) {α β N : ℝ}
    (hα : 0 < α) (hGap : α < β) (hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint, ∀ {H : Set Space3}, MeasurableSet H →
      let U := (lateShear c).W completedSectors whiteBasis (H.indicator (probeLeg c z a))
      ∀ {V : Set Space3} (hV : MeasurableSet V),
      (∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
        U (completedSectors.displacement f v) =
          completedSectors.displacement f (U v)) →
      let E := impulseActiveEnergy completedSectors c.hbar hV
      ∀ v, E.P (Iic (d^α)) v = v → ‖E.P (Ioi (d^β)) (U v)‖ ≤ d^(-N)*‖v‖ := by
  have hGap₀ := sub_pos.mpr hGap
  obtain ⟨m, hm⟩ := exists_nat_ge ((N+1)/(β-α))
  let q : ℝ := m
  have hq : 0 ≤ q :=
    ((div_pos (by linarith : 0 < N+1) hGap₀).trans_le hm).le
  have hOrder : N+1 ≤ (β-α)*q := by
    rw [mul_comm]
    exact (div_le_iff₀ hGap₀).mp hm
  have hExponent : 1+(α-β)*q ≤ -N := by
    rw [show (α-β)*q = -((β-α)*q) by ring]
    linarith
  obtain ⟨D, hD, hPower⟩ := cutWeyl_powerPolynomial (lateShear c) completedSectors whiteBasis m
  let M := normAmp (weightAmp (labelWeight (m+2)) (amplitude c.hbar z))
  let C := D * (1+M)^(7*m)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C*2^q)] with d hd hdC
  intro a H hH U V hV hComm E v hv
  let P := (completedSectors.fock c.hbar).energy
  let G (e : ℝ) := powerSymbol q (max e 0)
  have hG : Measurable G := (powerMeas q).comp (measurable_id.max measurable_const)
  have hG₁ (e : ℝ) : 1 ≤ ‖G e‖ := by
    have hBase : 1 ≤ 1 + max e 0 := le_add_of_nonneg_right (le_max_right _ _)
    simpa only [G, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hBase) q)] using Real.one_le_rpow hBase hq
  have hAgree (S : Spectrum completedHilbert) (hS : S.nonnegative) (x : completedHilbert.E) :
      powerSymbol q =ᵐ[S.law x] G := by
    filter_upwards [positiveAE hS x] with e he
    simp only [G, max_eq_left he]
  have hP : P.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  have hE := impulseActiveEnergy_nonnegative completedSectors c.quantum.le hV
  obtain ⟨hwCut, hnCut⟩ := probePiece_weight (c := c) z (m+2) a hH
  have hFull {x y : completedHilbert.E} (hy : Graph (P.mult G) x y) :
      ∃ u, Graph (P.mult G) (U x) u ∧ ‖u‖ ≤ C*‖y‖ := by
    have hyPower : Graph (P.power q) x y :=
      (graphCongr P (powerMeas q) hG (hAgree P hP x)).mpr hy
    obtain ⟨u, hu, huN⟩ := hPower (amplitude_indicator (probeLeg_valid (c := c) z a) hH) hwCut hyPower
    have hDegree := pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (add_le_add le_rfl hnCut) (7*m)
    refine ⟨u, (graphCongr P (powerMeas q) hG (hAgree P hP (U x))).mp hu, huN.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDegree hD) (norm_nonneg y)
  have hd₀ := zero_lt_one.trans_le hd
  have hdα := Real.rpow_nonneg hd₀.le α
  have hdβ := Real.rpow_nonneg hd₀.le β
  obtain ⟨b, hb, hbN⟩ := impulse_active_graph_of_cap E hE (show (0 : ℝ) ≤ 0 from le_rfl) hq hdα hv
  have hb' : Graph (E.mult (powerSymbol q)) v b := by simpa only [zero_add] using hb
  obtain ⟨y, hy, hyN⟩ := impulse_active_graph_of_physical completedSectors c.hbar hV U hComm
    hG hG₁ hC hFull ((graphCongr E (powerMeas q) hG (hAgree E hE v)).mp hb')
  have hy' : Graph (E.mult (fun e => powerSymbol q (0+e))) (U v) y := by
    simpa only [zero_add] using (graphCongr E (powerMeas q) hG (hAgree E hE (U v))).mpr hy
  have hTail := impulse_active_tail_of_graph E (s := 0) (show (0 : ℝ) ≤ 0 from le_rfl) hq hdβ hy'
  simp only [add_zero] at hTail hbN
  have hRatio : (1+d^α)/(1+d^β) ≤ 2*d^(α-β) := by
    apply (div_le_iff₀ (by positivity : 0 < 1+d^β)).mpr
    calc
      _ ≤ 2*d^α := by linarith only [Real.one_le_rpow hd hα.le]
      _ = (2*d^(α-β))*d^β := by rw [mul_assoc, ← Real.rpow_add hd₀, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hRatioPow : (1+d^β)^(-q)*(1+d^α)^q ≤ (2:ℝ)^q*d^((α-β)*q) := by
    calc
      _ = ((1+d^α)/(1+d^β))^q := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
          div_eq_mul_inv, mul_comm]
      _ ≤ (2*d^(α-β))^q := Real.rpow_le_rpow (by positivity) hRatio hq
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hd₀.le]
  calc
    _ ≤ (1+d^β)^(-q)*(C*((1+d^α)^q*‖v‖)) :=
      hTail.trans (mul_le_mul_of_nonneg_left
        (hyN.trans (mul_le_mul_of_nonneg_left hbN hC)) (by positivity))
    _ = C*((1+d^β)^(-q)*(1+d^α)^q)*‖v‖ := by ring
    _ ≤ C*((2:ℝ)^q*d^((α-β)*q))*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatioPow hC) (norm_nonneg v)
    _ = (C*2^q)*d^((α-β)*q)*‖v‖ := by ring
    _ ≤ d*d^((α-β)*q)*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdC (by positivity)) (norm_nonneg v)
    _ ≤ _ := by
      nth_rw 1 [← Real.rpow_one d]
      rw [← Real.rpow_add hd₀]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd hExponent) (norm_nonneg v)

/-- An incident active cap at a strictly smaller power gives arbitrary
decay of the upper active-energy tail, uniformly over probe points. -/
theorem cutProbe_active_tail {c : Constants} (z : Label) {α β N : ℝ}
    (hα : 0 < α) (hGap : α < β) (hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint, ∀ {V : Set Space3} (hV : MeasurableSet V),
      (∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
        cutProbe c z d a (completedSectors.displacement f v) =
          completedSectors.displacement f (cutProbe c z d a v)) →
      let E := impulseActiveEnergy completedSectors c.hbar hV
      ∀ v, E.P (Iic (d^α)) v = v → ‖E.P (Ioi (d^β)) (cutProbe c z d a v)‖ ≤ d^(-N)*‖v‖ := by
  filter_upwards [probePiece_active_tail (c := c) z hα hGap hN] with d hd a
  exact hd a (H := {k | ‖k‖ ≤ d^(2/25 : ℝ)}) (measurableSet_le measurable_norm measurable_const)

end QG.Scalar.Dynamics.Radiation
