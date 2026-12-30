import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJoint
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWeylGraph
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Integration.Propagation.RegisteredJointSum

/-! Joint propagation for signed soft waits using the number graph on the
small-displacement range and rapid Hilbert comparison on the large range. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein Recognition Fields QG.Spectral
open QG.Scalar.Geometry.PhysicalNumberWeylGraph (displacement_number_graph)
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private graphBound_free_rare graphBound_to_norm_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
  {S : Sectors x.H} {L : ℕ → ℝ}

private theorem broadWait_column_marginals (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ n in atTop,
    x.F.number.graphBound m (v n) ((L n)^ξ) ∧ x.F.energy.graphBound m (v n) ((L n)^ξ) := by
  obtain ⟨C, hC, hPrice⟩ := hv m (ξ / 2) (half_pos hξ)
  have hAbsorb := ((tendsto_rpow_atTop (half_pos hξ)).comp hL).eventually_ge_atTop C
  filter_upwards [hL.eventually_gt_atTop 0, hPrice, hAbsorb] with n hn hPrice hAbsorb
  obtain ⟨w, hw, hwN⟩ := hPrice
  have hCost : ‖w‖ ≤ (L n)^ξ := hwN.trans (calc
    _ ≤ (L n)^(ξ/2) * (L n)^(ξ/2) := mul_le_mul_of_nonneg_right hAbsorb (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, add_halves])
  rw [hF]
  obtain ⟨hN, hE⟩ := QG.Scalar.Integration.JointOrders.marginals (S := S) c.quantum (Nat.cast_nonneg m) hw
  exact ⟨graphBound_mono_carry _ hN hCost, graphBound_mono_carry _ hE hCost⟩

private theorem broadWait_number_free (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t p : ℝ) {v w : x.H.E} (h : Graph (x.F.number.power p) v w) :
    Graph (x.F.number.power p) (x.F.free t v) (x.F.free t w) := by
  rw [← translations_time, ← translations_time, hF, translations_spectral, translations_spectral]
  rw [hF] at h
  apply (S.number_graph (powerMeas p) _ _).mpr
  intro n
  filter_upwards [(S.number_graph (powerMeas p) v w).mp h n,
    S.charge_bounded (charBB c.hbar (-t, 0)) n v,
    S.charge_bounded (charBB c.hbar (-t, 0)) n w] with k hk hv hw
  rw [hw, hv, hk, smul_smul, smul_smul, mul_comm]

private theorem broadWait_radial_number (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial) (m : ℕ) :
    ∃ j : ℕ, ∃ C > (0 : ℝ), ∀ (t : ℝ) {v : x.H.E} {B : ℝ},
      x.F.number.graphBound j v B → x.F.energy.graphBound j v B →
      x.F.number.graphBound m (pulseRadialWait f t v) (C * B) := by
  obtain ⟨p, C, hp, hC, hBack⟩ := hOrder.2 m (Nat.cast_nonneg m)
  obtain ⟨q, D, hq, hD, hFor⟩ := hOrder.1 p hp
  obtain ⟨j, hj⟩ := exists_nat_ge q
  refine ⟨j, C * (2 * D), by positivity, ?_⟩
  intro t v B hN hE
  obtain ⟨n, hn, hnN⟩ := hN
  obtain ⟨e, he, heN⟩ := hE
  obtain ⟨n', hn', hn'N⟩ := powerMono (number_nonnegative x.F) hj hn
  obtain ⟨e', he', he'N⟩ := powerMono (freeOrbit x.F c.quantum).positive hj he
  obtain ⟨n₁, e₁, hn₁, he₁, h₁⟩ := hFor v n' e' hn' he'
  have hn₂ := broadWait_number_free S hF t p hn₁
  obtain ⟨e₂, he₂, he₂N⟩ := graphBound_free_rare t (⟨e₁, he₁, le_rfl⟩ :
    x.F.energy.graphBound p (f.radial v) ‖e₁‖)
  obtain ⟨n₃, _, hn₃, _, h₃⟩ := hBack _ _ _ hn₂ he₂
  refine ⟨n₃, hn₃, ?_⟩
  have hNorm : ‖x.F.free t n₁‖ = ‖n₁‖ := by
    rw [← translations_time, LinearIsometryEquiv.norm_map]
  calc
    ‖n₃‖ ≤ C * (‖x.F.free t n₁‖ + ‖e₂‖) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans h₃
    _ ≤ C * (‖n₁‖ + ‖e₁‖) := by
      rw [hNorm]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he₂N) hC.le
    _ ≤ C * (D * (‖n'‖ + ‖e'‖)) := mul_le_mul_of_nonneg_left h₁ hC.le
    _ ≤ C * (D * (B + B)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (hn'N.trans hnN) (he'N.trans heN)) hD.le) hC.le
    _ = (C * (2 * D)) * B := by ring

private def broadWait_weyl_cost (m : ℕ) : ℝ :=
  3 * (Real.exp 4 * m.factorial * 6^m)

private theorem broadWait_weyl_cost_pos (m : ℕ) : 0 < broadWait_weyl_cost m := by
  unfold broadWait_weyl_cost
  positivity

private theorem broadWait_displacement_number (m : ℕ) {a : Amp} (ha : Amplitude a)
    {v : x.H.E} {B : ℝ} (h : x.F.number.graphBound (m + 1 : ℕ) v B) :
    x.F.number.graphBound m (x.F.D a v)
      (broadWait_weyl_cost m * (1 + normAmp a)^(2*m) * B) := by
  obtain ⟨w, hw, hwN⟩ := h
  obtain ⟨u, hu, huN⟩ := displacement_number_graph x.F ha m hw
  have hA : 0 ≤ normAmp a := Real.sqrt_nonneg _
  have hCoeff : 1 + (normAmp a)^2 ≤ (1 + normAmp a)^2 := by nlinarith
  refine ⟨u, hu, huN.trans ?_⟩
  have hC : 0 ≤ broadWait_weyl_cost m := (broadWait_weyl_cost_pos m).le
  calc
    _ = broadWait_weyl_cost m * (1 + (normAmp a)^2)^m * ‖w‖ := by
      unfold broadWait_weyl_cost
      rw [mul_pow]
      ring
    _ ≤ broadWait_weyl_cost m * ((1 + normAmp a)^2)^m * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCoeff _) hC)
        hwN (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_mul]

private theorem broadWait_number_scaling {l : ℝ} (hl : 0 < l) :
    Transported x.F.number x.F.number (x.F.scaling l) :=
  fun _ hs v => (QG.Scalar.Integration.fock_number_scaling x.F hl hs v).symm

private theorem broadWait_comoving_number (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial) (T : ℝ)
    {a g : ℕ → Amp} (ha : ∀ᶠ n in atTop, Amplitude (a n))
    (hg : ∀ᶠ n in atTop, g n = freeFlight T (a n))
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (hEnergy : ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∃ p : ℕ, ∀ᶠ n in atTop,
      x.F.energy.graphBound m (pulseLabFrame x S (L n) (a n) (v n))
        ((L n)^ξ * (1 + normAmp (a n))^p))
    (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    let U := fun n => ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n*T))).trans
      (pulseLabFrame x S (L n) (g n)).symm
    ∃ C > (0 : ℝ), ∃ p : ℕ, ∀ᶠ n in atTop,
      x.F.number.graphBound m (U n (v n)) (C * (L n)^ξ * (1 + normAmp (a n))^p) := by
  intro U
  obtain ⟨j, D, hD, hWait⟩ := broadWait_radial_number S hF hOrder (m+1)
  obtain ⟨p, hEnergy⟩ := hEnergy j ξ hξ
  let k := max (2*j) p
  let C := 1 + broadWait_weyl_cost j
  have hCj := broadWait_weyl_cost_pos j
  have hCm := broadWait_weyl_cost_pos m
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨broadWait_weyl_cost m * (D * C), by positivity, k + 2*m, ?_⟩
  filter_upwards [ha, hg, hL.eventually_gt_atTop 0, hEnergy,
    broadWait_column_marginals S hF hL hv (j+1) hξ]
    with n ha hg hl hE hGraphs
  let R := 1 + normAmp (a n)
  have hR : 1 ≤ R := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hD_eq (a : Amp) : x.F.D a = S.displacement a := by rw [hF]; rfl
  let w := pulseLabFrame x S (L n) (a n) (v n)
  let B := C * (L n)^ξ * R^k
  have hDisp := broadWait_displacement_number j ha hGraphs.1
  have hN : x.F.number.graphBound j w B := by
    apply (transportBound (broadWait_number_scaling (x := x) hl) j _ B).mp
    rw [← hD_eq]
    apply graphBound_mono_carry _ hDisp
    dsimp only [B, R]
    calc
      _ = broadWait_weyl_cost j * (L n)^ξ * (1 + normAmp (a n))^(2*j) := by ring
      _ ≤ C * (L n)^ξ * (1 + normAmp (a n))^k :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (by positivity)) (pow_le_pow_right₀ hR (le_max_left _ _)) (by positivity) (by positivity)
  have hE' : x.F.energy.graphBound j w B := by
    apply graphBound_mono_carry _ hE
    dsimp only [B, R]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hCj.le))
      (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity) (by positivity)
  let z := pulseRadialWait f (L n*T) w
  have hZ : x.F.number.graphBound (m+1 : ℕ) z (D * B) := hWait _ hN hE'
  have hScale := (transportBound (transportSymm (broadWait_number_scaling (x := x) hl))
    (m+1 : ℕ) z (D * B)).mp hZ
  have hg' : Amplitude (g n) := hg.symm ▸ freeFlight_valid T ha
  have hNorm : normAmp (-(g n)) = normAmp (a n) := by
    rw [← neg_one_smul ℂ, normAmp_smul_eq hg', norm_neg, norm_one, one_mul, hg, normAmp_flight]
  have hOut := broadWait_displacement_number m (amplitude_neg hg') hScale
  rw [hNorm, hD_eq] at hOut
  change x.F.number.graphBound m ((S.displacement (g n)).symm ((x.F.scaling (L n)).symm z)) _
  rw [S.displacement_symm hg']
  apply graphBound_mono_carry _ hOut
  dsimp only [B, R]
  rw [pow_add]
  exact le_of_eq (by ring)

private theorem broadWait_number_subpower
    (hL : Tendsto L atTop atTop) {a : ℕ → Amp} (hPoly : ∀ᶠ n in atTop, normAmp (a n) ≤ (L n)^2)
    {u w : ℕ → x.H.E}
    (hCost : ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ p : ℕ, ∀ᶠ n in atTop,
      x.F.number.graphBound m (u n) (C * (L n)^ξ * (1 + normAmp (a n))^p))
    (hRef : ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop, x.F.number.graphBound m (w n) ((L n)^ξ))
    (hRapid : ∀ ξ > (0 : ℝ), ∀ k : ℕ, ∀ᶠ n in atTop,
      (L n)^ξ ≤ normAmp (a n) → ‖u n - w n‖ ≤ (L n)^(-(k : ℝ))) :
    ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop, x.F.number.graphBound m (u n) ((L n)^ξ) := by
  intro m ξ hξ
  let β := ξ/4
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨C, hC, p, hSmall⟩ := hCost m β hβ
  obtain ⟨D, hD, q, hHigh⟩ := hCost (2*m) 1 one_pos
  let θ := β/((p:ℝ)+1)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθp : θ*(p:ℝ) ≤ β := by
    dsimp only [θ]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < (p:ℝ)+1)).mpr (by linarith)
  let M := 2 + 3*q
  have hMb : (1:ℝ) ≤ (M:ℝ) := by
    dsimp only [M]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hGrow := ((tendsto_rpow_atTop hβ).comp hL).eventually_ge_atTop (max (C*2^p) 2)
  filter_upwards [hL.eventually_ge_atTop (max 2 D), hPoly, hSmall, hHigh, hGrow,
    hRef m β hβ, hRef (2*m) 1 one_pos, hRapid θ hθ (M+1)]
    with n hLmax hPoly hSmall hHigh hGrow hRefM hRef2m hRapid
  have hTwo : 2 ≤ L n := (le_max_left _ _).trans hLmax
  have hOne : 1 ≤ L n := (by norm_num : (1:ℝ) ≤ 2).trans hTwo
  have hl := zero_lt_one.trans_le hOne
  have hAmpN : 0 ≤ normAmp (a n) := Real.sqrt_nonneg _
  have hGrowC : C*2^p ≤ (L n)^β := (le_max_left _ _).trans hGrow
  have hGrowTwo : 2 ≤ (L n)^β := (le_max_right _ _).trans hGrow
  by_cases hCut : normAmp (a n) ≤ (L n)^θ
  · apply graphBound_mono_carry _ hSmall
    have hRadius : 1 + normAmp (a n) ≤ 2*(L n)^θ := by
      linarith [Real.one_le_rpow hOne hθ.le]
    calc
      _ ≤ C * (L n)^β * (2*(L n)^θ)^p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRadius _) (by positivity)
      _ = (C*2^p) * (L n)^β * (L n)^(θ*(p:ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hl.le]
        ring
      _ ≤ (L n)^β * (L n)^β * (L n)^β :=
        mul_le_mul (mul_le_mul_of_nonneg_right hGrowC (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hOne hθp) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hl, ← Real.rpow_add hl]
        exact Real.rpow_le_rpow_of_exponent_le hOne (by dsimp only [β]; linarith)
  · have hRadius : 1 + normAmp (a n) ≤ (L n)^3 := by
      calc
        _ ≤ 2 * (L n)^2 := by nlinarith
        _ ≤ (L n) * (L n)^2 := mul_le_mul_of_nonneg_right hTwo (by positivity)
        _ = _ := by ring
    have hCostM : D * (L n)^(1 : ℝ) * (1 + normAmp (a n))^q ≤ (L n)^(M:ℝ) := by
      rw [Real.rpow_one, Real.rpow_natCast]
      calc
        _ ≤ (L n) * (L n) * ((L n)^3)^q :=
          mul_le_mul (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hLmax) hl.le)
            (pow_le_pow_left₀ (by positivity)
              hRadius _) (by positivity) (by positivity)
        _ = _ := by
          dsimp only [M]
          rw [pow_add, pow_mul, pow_two]
    obtain ⟨u₂, hu₂, hu₂N⟩ := graphBound_mono_carry _ hHigh hCostM
    obtain ⟨w₂, hw₂, hw₂N⟩ := hRef2m
    have hRefMOrder : (L n)^(1:ℝ) ≤ (L n)^(M:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOne hMb
    have hNorm := hRapid (le_of_not_ge hCut)
    have hN₂ : ‖u₂ - w₂‖ ≤ 2 * (L n)^(M:ℝ) :=
      (norm_sub_le _ _).trans ((add_le_add hu₂N (hw₂N.trans hRefMOrder)).trans_eq (two_mul _).symm)
    have hZero : Graph (x.F.number.power 0) (u n - w n) (u n - w n) := (powerZero _ _ _).mpr rfl
    have hMid := powerMidpoint (number_nonnegative x.F) (Nat.cast_nonneg (2*m))
      hZero (graphSub hu₂ hw₂)
    obtain ⟨z, hz, hzN⟩ := hMid
    have hOrder : (0+(↑(2*m):ℝ))/2 = (m:ℝ) := by push_cast; ring
    rw [hOrder] at hz
    have hzOne : ‖z‖ ≤ 1 := by
      have hSquare := hzN.trans (mul_le_mul hNorm hN₂ (norm_nonneg _) (by positivity))
      have hProduct : (L n)^(-((M+1 : ℕ):ℝ)) * (2*(L n)^(M:ℝ)) ≤ 1 := by
        rw [mul_left_comm, ← Real.rpow_add hl,
          show -((M+1 : ℕ):ℝ) + (M:ℝ) = -1 by push_cast; ring,
          Real.rpow_neg_one, ← div_eq_mul_inv]
        exact (div_le_one hl).mpr hTwo
      nlinarith [hSquare.trans hProduct, sq_nonneg (‖z‖-1)]
    obtain ⟨w₁, hw₁, hw₁N⟩ := hRefM
    refine ⟨z + w₁, ?_, ?_⟩
    · have hAdd := graphMem.mpr ((x.F.number.power m).graph.add_mem (graphMem.mp hz) (graphMem.mp hw₁))
      simpa only [sub_add_cancel] using hAdd
    · refine (norm_add_le _ _).trans ((add_le_add hzOne hw₁N).trans ?_)
      calc
        _ ≤ 2*(L n)^β := by linarith [Real.one_le_rpow hOne hβ.le]
        _ ≤ (L n)^β * (L n)^β := mul_le_mul_of_nonneg_right hGrowTwo (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add hl]
          exact Real.rpow_le_rpow_of_exponent_le hOne (by dsimp only [β]; linarith)

/-- The soft wait preserves joint columns when its norm comparison on the
large-displacement range is rapid. The laboratory energy cost may grow by a
fixed power of the displacement at each graph order. -/
theorem broadWait_joint_of_large (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial) (T : ℝ)
    {a g : ℕ → Amp} (ha : ∀ᶠ n in atTop, Amplitude (a n))
    (hg : ∀ᶠ n in atTop, g n = freeFlight T (a n))
    (hPoly : ∀ᶠ n in atTop, normAmp (a n) ≤ (L n)^2)
    (hEnergy : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∃ p : ℕ, ∀ᶠ n in atTop,
        x.F.energy.graphBound m (pulseLabFrame x S (L n) (a n) (v n))
          ((L n)^ξ * (1 + normAmp (a n))^p)) :
    let E := S.jointEnergy c.hbar 1
    let U := fun n => ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n*T))).trans
      (pulseLabFrame x S (L n) (g n)).symm
    let V := fun _ : ℕ => translations x.F.charge c.hbar (-T, 0)
    PulseTransport x L U →
    (∀ v, JointColumn E L v → ∀ ξ > (0 : ℝ), ∀ k : ℕ, ∀ᶠ n in atTop,
      (L n)^ξ ≤ normAmp (a n) → ‖U n (v n) - V n (v n)‖ ≤ (L n)^(-(k : ℝ))) →
    ∀ v, JointColumn E L v → JointColumn E L (fun n => U n (v n)) := by
  intro E U V hTrans hLarge v hv
  have hRef : JointColumn E L (fun n => V n (v n)) := (broadWait_joint S hF L T).1 v hv
  have hCost := broadWait_comoving_number S hF hL hOrder T ha hg hv (hEnergy v hv)
  have hN := broadWait_number_subpower hL hPoly hCost
    (fun m ξ hξ => (broadWait_column_marginals S hF hL hRef m hξ).mono fun _ h => h.1)
    (hLarge v hv)
  intro m ξ hξ
  obtain ⟨j, _, hTrans⟩ := hTrans (m+1) (by omega) (ξ/2) (half_pos hξ)
  refine ⟨2^m * 2, by positivity, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hTrans, hN m ξ hξ,
    broadWait_column_marginals S hF hL hv 0 (half_pos hξ),
    broadWait_column_marginals S hF hL hv j (half_pos hξ)]
    with n hn hTrans hN h0 hJ
  have hNorm : ‖v n‖ ≤ (L n)^(ξ/2) :=
    graphBound_to_norm_rare (by simpa only [Nat.cast_zero] using h0.2)
  have hTop : x.F.energy.graphBound j (v n) ((L n)^(ξ/2) * (1:ℝ)^j) := by
    simpa only [one_pow, mul_one] using hJ.2
  obtain ⟨e, he, heN⟩ := hTrans le_rfl (Real.one_le_rpow hn (by norm_num)) hNorm hTop
  obtain ⟨w, hw, hwN⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (by push_cast; linarith : (m:ℝ) ≤ (m+1:ℕ)) he
  have hwPrice : ‖w‖ ≤ (L n)^ξ := hwN.trans (heN.trans_eq (by
    rw [one_pow, mul_one, ← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]))
  obtain ⟨z, hz, hzN⟩ := hN
  rw [hF] at hw hz
  refine graphBound_mono_carry _ (rareReturn_incident_joint_of_marginal_graphs S c.quantum m hw hz) ?_
  rw [mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hwPrice hzN) (by positivity)

end QG.Scalar.Dynamics.Radiation
