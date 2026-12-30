import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutReference
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallSquare
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLocalClip

/-! Agreement of dated and reference shells on the small opening branch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled Choice occupation_spec ramp profile)
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private opening_frame from QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- One of the two count-cut floors exceeds the corresponding opening cap
at every scheduled shell. -/
private theorem opening_small_cut_floors {N j₀ : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n,
      L^2 < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1) ∨
      C * (W.stage (L^5) : ℝ)^(-(5/8 : ℝ)) <
        (idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1) := by
  obtain ⟨A, hA, hRadius⟩ := idealColourCut_active_radius w
  let B := 1 + |C|
  have hB : 0 < B := by dsimp only [B]; positivity
  have hCB : C < B := (le_abs_self C).trans_lt (by dsimp only [B]; linarith)
  let δ := c.hbar^2 / ((24 : ℝ)^2*B)
  have hδ : 0 < δ := by dsimp only [δ]; positivity [c.quantum]
  have hLog : ∀ᶠ t : ℝ in atTop, scaleCost t^2 ≤ δ * t^(1/2 : ℝ) := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos (by norm_num : (0 : ℝ) < 1/2) hδ 2
  have hStageTop : Tendsto (fun L : ℝ => (W.stage (L^5) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4*A), hStageTop.eventually hLog]
    with L hL hLA hLog n
  by_cases hEnergy : L^2 < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1)
  · exact Or.inl hEnergy
  · right
    let r := idealColourCutRadius w n
    let j := w.J n
    let ℓ := wickVertexDyadicStageLength j
    let t : ℝ := W.stage (L^5)
    have hr₀ : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
    have hj : 1 ≤ j := (by norm_num : (1 : ℝ) ≤ 3).trans (w.stage n).1
    have hj₀ := zero_lt_one.trans_le hj
    have hℓ : 0 < ℓ := zero_lt_one.trans_le (idealColourCut_stage w n).1
    have hR := hRadius (sq_nonneg L) n (le_of_not_gt hEnergy)
    have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
    have hr : r ≤ L^5 := calc
      _ ≤ 1 + r := le_add_of_nonneg_left zero_le_one
      _ ≤ A * (1+L^2)^2 := hR
      _ ≤ A * (2*L^2)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hL₂]) 2) (zero_le_one.trans hA)
      _ = (4*A) * L^4 := by ring
      _ ≤ L * L^4 := mul_le_mul_of_nonneg_right hLA (by positivity)
      _ = L^5 := by ring
    have hjt : j ≤ t := by
      change w.J n ≤ (W.stage (L^5) : ℝ)
      rw [hw.index]
      exact Nat.cast_le.mpr (W.increasing hr)
    have ht : 1 ≤ t := hj.trans hjt
    have ht₀ := zero_lt_one.trans_le ht
    have hℓLog := Real.log_le_sub_one_of_pos (show 0 < 1+Real.log j by
      positivity [Real.log_nonneg hj])
    have hLogStage := Real.log_le_log hj₀ (show j ≤ 2+t by linarith only [hjt])
    have hLength : ℓ ≤ scaleCost t := by
      dsimp only [ℓ, wickVertexDyadicStageLength, scaleCost]
      linarith only [hℓLog, hLogStage]
    have hLengthSq : ℓ^2 ≤ δ * t^(1/2 : ℝ) :=
      (pow_le_pow_left₀ hℓ.le hLength 2).trans hLog
    have hStagePower : j^(1/8 : ℝ) ≤ t^(1/8 : ℝ) :=
      Real.rpow_le_rpow hj₀.le hjt (by norm_num)
    let d := j^(1/8 : ℝ) * (24*ℓ)^2
    have hd : 0 < d := by dsimp only [d]; positivity
    have hDenom : d ≤ (24 : ℝ)^2 * δ * t^(5/8 : ℝ) := calc
      _ = (24 : ℝ)^2 * (j^(1/8 : ℝ) * ℓ^2) := by dsimp only [d]; ring
      _ ≤ (24 : ℝ)^2 * (t^(1/8 : ℝ) * (δ * t^(1/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hStagePower hLengthSq (sq_nonneg _) (by positivity)) (by norm_num)
      _ = (24 : ℝ)^2 * δ * (t^(1/8 : ℝ) * t^(1/2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add ht₀]; norm_num
    have hCompare : B / t^(5/8 : ℝ) ≤ c.hbar^2 / d := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _) hd).mpr
      calc
        B*d ≤ B*((24 : ℝ)^2*δ*t^(5/8 : ℝ)) := mul_le_mul_of_nonneg_left hDenom hB.le
        _ = c.hbar^2*t^(5/8 : ℝ) := by dsimp only [δ]; field_simp
    have hFloor := (wickVertexDyadic_countFloors (j := j) c.quantum.le hr₀ hℓ).2
    change C * t^(-(5/8 : ℝ)) < _
    calc
      _ < B * t^(-(5/8 : ℝ)) := mul_lt_mul_of_pos_right hCB (Real.rpow_pos_of_pos ht₀ _)
      _ = B / t^(5/8 : ℝ) := by
        rw [Real.rpow_neg ht₀.le]
        exact (div_eq_mul_inv _ _).symm
      _ ≤ c.hbar^2/d := hCompare
      _ = c.hbar^2*j^(-1/8 : ℝ)/(24*ℓ)^2 := by
        dsimp only [d]
        rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg hj₀.le,
          ← div_eq_mul_inv, div_div]
      _ ≤ _ := hFloor

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

/-- The dated shell agrees with the reference shell on the common energy
and strict squared-energy cuts, uniformly in the date and compression width. -/
theorem opening_small_shell_agrees (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (D : ℝ) (hD : 0 ≤ D) (i : ℕ) (v : completedHilbert.E),
      boundedEnergy (base c) (l^2) v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P
        (Iio (C * (W.stage (l^5) : ℝ)^(-(5/8 : ℝ)))) v = v →
      Z.window.datedShell completedSectors (Y.U D) i v =
        broadReference cube Z.window hD i v := by
  have hOne (i n : ℕ) (hn : (n : ℝ) < idealColourCutCount Z.window i) : Z.window.F i n = 1 := by
    have hn' : n < idealColourCutCount Z.window i := Nat.cast_lt.mp hn
    rw [Z.scheduled.value]
    exact (occupation_spec c ((Nat.zero_le n).trans_lt hn') n).2.1 hn'.le
  filter_upwards [opening_small_cut_floors Z.scheduled C] with l hFloor D hD i v hEnergy hSquare
  let T := Z.window.datedShell completedSectors (Y.U D) i - broadReference cube Z.window hD i
  obtain ⟨hZE, hZSq⟩ := idealColourCut_shell_floors cube (ramp c) (profile c) Z.window
    completedSectors hOne D i (Y.U D i) (broadReferenceRow cube Z.window hD i)
    (Y.windows D hD i) (broad_reference_row cube Z.window hD i)
  apply sub_eq_zero.mp (show T v = 0 from ?_)
  rcases hFloor i with h | h
  · have hz := wickVertexDyadic_zero_energy_window (completedSectors.fock c.hbar).energy T h hZE
    have hEval := congrArg (fun A : Op completedHilbert => A v) hz
    change (completedSectors.fock c.hbar).energy.P (Iic (l^2)) v = v at hEnergy
    change T ((completedSectors.fock c.hbar).energy.P (Iic (l^2)) v) = 0 at hEval
    rwa [hEnergy] at hEval
  · let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    let Q := Sq.P (Iio (C * (W.stage (l^5) : ℝ)^(-(5/8 : ℝ))))
    let J := Sq.P (Iio ((idealColourCutEdge Z.window i)^2 * ((idealColourCutCount Z.window i : ℝ)+1)))
    have hQ : J.comp Q = Q := by
      change J * Q = Q
      rw [← Sq.inter _ _ measurableSet_Iio measurableSet_Iio,
        inter_eq_right.mpr (Iio_subset_Iio h.le)]
    change T.comp J = 0 at hZSq
    have hz : T.comp Q = 0 := by
      rw [← hQ, ← ContinuousLinearMap.comp_assoc, hZSq, ContinuousLinearMap.zero_comp]
    have hEval := congrArg (fun A : Op completedHilbert => A v) hz
    change T (Q v) = 0 at hEval
    rwa [hSquare] at hEval

/-- The dated and reference shells at the same energy width agree to arbitrary
inverse-power accuracy on the displaced joint column throughout the retained radius range. -/
theorem opening_small_reference {L b : ℕ → ℝ} {f : ℕ → Amp}
    (hx : MiddleInput b f) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-(5/8 : ℝ)))
    {v : ℕ → completedHilbert.E} (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n in atTop,
      let D := 2 * L n^(201/200 : ℝ)
      let u := completedSectors.scaling (L n)
        (completedSectors.displacement (L n • f n) (v n))
      ∀ (hD : 0 ≤ D) i, r (Z.window.d + i) ≤ (L n ^ k)^32 →
        ‖Z.window.datedShell completedSectors (Y.U D) i u -
          broadReference cube Z.window hD i u‖ ≤ L n^(-p) := by
  let q := p + (100*k : ℕ) + 1
  have hq : 0 < q := by dsimp only [q]; positivity
  obtain ⟨K, _, hSquare⟩ := hx.opening_square c W hL hb
    (show (0 : ℝ) < 5/8 by norm_num) (by norm_num) hSmall
  obtain ⟨hy, _, _⟩ := hx.labels (c := c) hL hb
  have hCut := (broad_joint_inputs c hL hv).cut completedSectors rfl hL hy.centre
    (q+1) (by positivity)
  let C := c.hbar^2 / c.length^2 * K
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hWide : Tendsto (fun n => L n ^ k) atTop atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt hk)).comp hL
  filter_upwards [hL.eventually_ge_atTop 6,
    hL.eventually (opening_small_shell_agrees Y C), hSquare v hv q hq, hCut,
    hWide.eventually (broad_dated_wide Y), hWide.eventually (broad_reference_wide cube Z.window)]
    with n hL₆ hAgree hSquare hCut hDated hRef
  intro D u hD i hi
  have hL₁ : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 6).trans hL₆
  have hL₀ := zero_lt_one.trans_le hL₁
  have hEnergyBound : L n^(201/200 : ℝ) ≤ L n^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hWideBound : D ≤ 2 * (L n ^ k)^(201/200 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow hL₀.le _ (by norm_num)
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ hk
  obtain ⟨w₀, hw, _, _, hwEnergy⟩ := hCut
  let w : completedHilbert.E := w₀
  let U : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (toEnergy c (f n)))
  have hU : U = (completedSectors.displacement (L n • f n)).trans
      (completedSectors.scaling (L n)) := opening_frame c (L n) (hx.valid n)
  change ‖U (v n) - w‖ ≤ L n^(-(q+1)) * L n at hw
  rw [hU, ← Real.rpow_add_one hL₀.ne', show -(q+1) + 1 = -q by ring] at hw
  have hwClose : ‖u-w‖ ≤ L n^(-q) := hw
  obtain ⟨z, hz, hSupport⟩ := hSquare
  let t : ℝ := W.stage (L n^5)
  let J := C * t^(-(5/8 : ℝ))
  let S := relativeEntry_countSquareEnergy c.hbar
  let Q := (S.spectral completedSectors).P (Iio J)
  have hZ : Q z = z := by
    apply completedSectors.ext
    intro m
    filter_upwards [S.spectral_event completedSectors (Iio J) measurableSet_Iio m z, hSupport m]
      with a ha hSupport
    change completedSectors.wave m ((S.spectral completedSectors).P (Iio J) z) a = _
    rw [ha]
    by_cases hNZ : completedSectors.wave m z a ≠ 0
    · have hNorm : ∑ i, ‖a i‖^2 < K * t^(-(5/8 : ℝ)) / c.length^2 := by
        apply (lt_div_iff₀ (sq_pos_of_pos hLength)).mpr
        rw [Finset.sum_mul]
        simpa only [frequency, mul_pow, mul_comm (c.length^2)] using hSupport hNZ
      have hValue : S.value m a < J := calc
        _ = c.hbar^2 * ∑ i, ‖a i‖^2 := by simp only [S, relativeEntry_countSquareEnergy, mul_pow, Finset.mul_sum]
        _ < c.hbar^2 * (K * t^(-(5/8 : ℝ)) / c.length^2) :=
          mul_lt_mul_of_pos_left hNorm (sq_pos_of_pos c.quantum)
        _ = _ := by dsimp only [J, C]; ring
      rw [ite_eq_left (show S.value m a ∈ Iio J from hValue)]
    · by_cases hMem : S.value m a ∈ Iio J
      · rw [ite_eq_left hMem]
      · rw [ite_eq_right hMem, not_ne_iff.mp hNZ]
  let E : Spectrum completedHilbert := (base c).F.energy
  let P : Op completedHilbert := E.P (Iic (L n^2))
  have hwP : P w = w := boundedEnergy_mono hEnergyBound hwEnergy
  have hIdem : P (P z) = P z := by
    have hid : P * P = P := by
      unfold P
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    exact DFunLike.congr_fun hid z
  have hZP : Q (P z) = P z := by
    have hComm : Q.comp P = P.comp Q :=
      wickVertexDyadic_observable_event_comp completedSectors S (ShellObservable.charge c.hbar)
        measurableSet_Iio (measurable_fst measurableSet_Iic)
    exact (DFunLike.congr_fun hComm z).trans (congrArg P hZ)
  have hAgreeZ := hAgree D hD i (P z) hIdem hZP
  have hContract (a : completedHilbert.E) : ‖P a‖ ≤ ‖a‖ :=
    response_projection_contract (x := base c) E measurableSet_Iic a
  have hNear : ‖u - P z‖ ≤ 3 * L n^(-q) := calc
    _ ≤ ‖u-w‖ + ‖w-P z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖u-w‖ + ‖w-z‖ := by
      apply add_le_add_right
      calc
        _ = ‖P (w-z)‖ := by rw [map_sub, hwP]
        _ ≤ _ := hContract _
    _ ≤ ‖u-w‖ + (‖w-u‖ + ‖u-z‖) :=
      add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ 3 * L n^(-q) := by
      rw [norm_sub_rev w u]
      linarith only [hwClose, hz]
  let A := Z.window.datedShell completedSectors (Y.U D) i
  let B := broadReference cube Z.window hD i
  have hAB : ‖A-B‖ ≤ 2 * (L n^k)^100 := by
    calc
      _ ≤ ‖A‖ + ‖B‖ := norm_sub_le _ _
      _ ≤ (L n^k)^100 + (L n^k)^100 :=
        add_le_add (hDated hD hWideBound i hi) (hRef hD hWideBound i hi)
      _ = _ := (two_mul _).symm
  change ‖A u - B u‖ ≤ L n^(-p)
  have hSub : A u - B u = (A-B) (u-P z) := by
    rw [map_sub]
    change A u - B u = (A u - B u) - (A (P z) - B (P z))
    rw [show A (P z) = B (P z) from hAgreeZ, sub_self, sub_zero]
  rw [hSub]
  calc
    _ ≤ (2 * (L n^k)^100) * ‖u-P z‖ := (A-B).le_of_opNorm_le hAB _
    _ ≤ (2 * (L n^k)^100) * (3 * L n^(-q)) := mul_le_mul_of_nonneg_left hNear (by positivity)
    _ = 6 * (L n^((100*k : ℕ) : ℝ) * L n^(-q)) := by
      rw [← pow_mul, Nat.mul_comm k 100, Real.rpow_natCast]
      ring
    _ = 6 * L n^(-p-1) := by
      rw [← Real.rpow_add hL₀]
      congr 2
      dsimp only [q]
      ring
    _ ≤ L n * L n^(-p-1) := mul_le_mul_of_nonneg_right hL₆ (Real.rpow_nonneg hL₀.le _)
    _ = _ := by
      rw [mul_comm, ← Real.rpow_add_one hL₀.ne', show -p - 1 + 1 = -p by ring]

end QG.Scalar.Dynamics.Einstein
