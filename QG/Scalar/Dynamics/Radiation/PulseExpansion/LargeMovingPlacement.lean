import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Comoving graphs of graph-controlled placements at a fixed square cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private softLabel_size softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private pulse_square_incident from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private graphBound_add_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem movingPlacement_weights (c : Constants) (M : ℕ → ℝ) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) →
      let g := L • toAmp c y
      1 + (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re ≤ L^(3:ℕ) ∧
        Amplitude (weightAmp (softConcentrationWeight c N) g) ∧
        normAmp (weightAmp (softConcentrationWeight c N) g) ≤ Real.sqrt (L^(3:ℕ)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), softLabel_maximum M,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop (2^N * M N)]
    with L hL hCentre hGrow
  intro y hy hM g
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨hW,hWn⟩ := softLabel_unscaled c hy N
  refine ⟨(softLabel_size c hy hLp.le).le.trans ((hCentre hM).trans_eq (Real.rpow_natCast L 3)), ?_⟩
  dsimp only [g]
  rw [weightAmp_real_smul]
  refine ⟨line_valid hW L, ?_⟩
  rw [amp_real_smul,normAmp_smul_eq hW,Complex.norm_real,Real.norm_of_nonneg hLp.le]
  calc
    _ ≤ L * (2^N * M N) := mul_le_mul_of_nonneg_left
      (hWn.trans (mul_le_mul_of_nonneg_left (hM N) (by positivity))) hLp.le
    _ ≤ L * L^(1/2:ℝ) := mul_le_mul_of_nonneg_left hGrow hLp.le
    _ = _ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast L 3,← Real.rpow_mul hLp.le]
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hLp]
      norm_num

set_option maxHeartbeats 1200000 in
private theorem movingPlacement_crude (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U) (M : ℕ → ℝ) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ C ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) → Amplitude (toAmp c y) →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B → x.F.energy.graphBound n v (B*(L^(3:ℕ))^n) →
        let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
        x.F.energy.graphBound m (D.symm (U (D v)) - v) (C*B*(L^(3:ℕ))^(n+m)) := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨q,C,hq,hC,hApply⟩ := hU m (Nat.cast_nonneg m)
  obtain ⟨n,hn⟩ := exists_nat_ge (max q (m:ℝ))
  have hqn : q ≤ n := (le_max_left _ _).trans hn
  have hmn : m ≤ n := by exact_mod_cast (le_max_right q (m:ℝ)).trans hn
  obtain ⟨A,hA,hMove⟩ := softBall_displacement (c := c) S n
  obtain ⟨K,hK,hUndo⟩ := softBall_displacement (c := c) S m
  let C' := K*(1+C*A)+1
  refine ⟨n,hmn,C',?_,?_⟩
  · exact le_add_of_nonneg_left (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), movingPlacement_weights c M (n+2),
    movingPlacement_weights c M (m+2)] with L hL hW₁ hW₂
  intro y hy hY hAmp v B hv hTop D
  let P := L^(3:ℕ)
  let g := L • toAmp c y
  let z := U (D v)
  let u := (S.scaling L).symm z
  let B' := (1+C*A)*B*P^n
  have hLp := zero_lt_one.trans_le hL
  have hP : 1 ≤ P := one_le_pow₀ hL
  have hLP : L ≤ P := by
    dsimp only [P]; simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ (3:ℕ))
  have hB : 0 ≤ B := (norm_nonneg _).trans hv
  have hB' : B ≤ B' := by
    dsimp only [B']
    exact (le_mul_of_one_le_left hB (le_add_of_nonneg_right (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP))
  obtain ⟨hCentre,hWeight₁,hN₁⟩ := hW₁ hy hY
  obtain ⟨_,hWeight₂,hN₂⟩ := hW₂ hy hY
  have hg : Amplitude g := line_valid hAmp L
  rw [hF] at hTop ⊢
  obtain ⟨w,hw,hwN⟩ := (hMove hP hg hCentre hWeight₁ hN₁ hv hTop).1
  obtain ⟨s,hs,hsN⟩ := sharpReturn_scaling_power c S hLp (Nat.cast_nonneg n) hw
  rw [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow,one_mul] at hsN
  obtain ⟨t,ht,htN⟩ := powerMono hE hqn hs
  have ht' : Graph (x.F.energy.power q) (D v) t := by rw [hF]; exact ht
  obtain ⟨a,ha,haN⟩ := closing_apply_graphControl hApply ht'
  rw [hF] at ha
  obtain ⟨b,hb,hbN⟩ := sharpReturn_inverseScaling_power c S hLp (Nat.cast_nonneg m) ha
  rw [max_eq_right hL,Real.rpow_natCast] at hbN
  have hu : ‖u‖ ≤ B' := by
    simpa only [u,z,LinearIsometryEquiv.norm_map] using hv.trans hB'
  have huG : E.graphBound m u (B'*P^m) := by
    refine ⟨b,hb,hbN.trans ?_⟩
    have hSmall : ‖a‖ ≤ C*(A*B*P^n) := haN.trans (mul_le_mul_of_nonneg_left
      (htN.trans (hsN.trans hwN)) hC.le)
    have hLarge : C*(A*B*P^n) ≤ B' := by
      dsimp only [B']
      rw [show C*(A*B*P^n) = (C*A)*B*P^n by ring]
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    rw [mul_comm B' (P^m)]
    exact mul_le_mul (pow_le_pow_left₀ hLp.le hLP m)
      (hSmall.trans hLarge) (norm_nonneg _) (by positivity)
  obtain ⟨d,hd,hdN⟩ := (hUndo hP hg hCentre hWeight₂ hN₂ hu huG).2
  obtain ⟨e,he,heN⟩ := hTop
  obtain ⟨a',ha',haN'⟩ := powerMono hE (Nat.cast_le.mpr hmn) he
  refine ⟨d-a', graphSub hd ha', (norm_sub_le _ _).trans ?_⟩
  have hPpow : P^n ≤ P^(n+m) := pow_le_pow_right₀ hP (Nat.le_add_right _ _)
  calc
    _ ≤ K*B'*P^m + B*P^n := add_le_add hdN (haN'.trans heN)
    _ ≤ K*B'*P^m + B*P^(n+m) := by gcongr
    _ = _ := by dsimp only [C',B',P]; rw [pow_add (L^(3:ℕ)) n m]; ring

private theorem movingPlacement_reached_norm (S : Sectors x.H) (U : Unitary x.H x.H)
    {L R B : ℝ} (hL : 3 ≤ L) (hR : 1 ≤ R) (hRup : R ≤ L^(9/10:ℝ))
    {y : Amp} {s k : ℕ} (hk : 200*(s+1) ≤ k)
    (hLow : ∀ {v : x.H.E}, boundedEnergy x (L^(91/100:ℝ)) v →
      let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
      ‖U (D v)-D v‖ ≤ L^(-((s+1:ℕ):ℝ))*‖v‖)
    {v : x.H.E} (hv : ‖v‖ ≤ B) (hTop : x.F.energy.graphBound k v (B*R^k)) :
    let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
    ‖D.symm (U (D v))-v‖ ≤ L^(-(s:ℝ))*B := by
  intro D
  let E := x.F.energy
  let d := L^(91/100:ℝ)
  let w := E.P (Iic d) v
  let u := E.P (Ioi d) v
  have hL₁ : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 3).trans hL
  have hLp := zero_lt_one.trans_le hL₁
  have hB := (norm_nonneg _).trans hv
  have hw : boundedEnergy x d w := by
    change (E.P (Iic d) * E.P (Iic d)) v = w
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]
  have hSplit : w+u = v := by
    simpa only [w,u,compl_Iic] using response_projection_complement (x := x) (Iic d) measurableSet_Iic v
  have hRup' : R ≤ L^(181/200:ℝ) := hRup.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
  have hIn : E.graphBound k v (B*(L^(181/200:ℝ))^k) :=
    graphBound_mono_carry E hTop (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hRup' k) hB)
  have hu : ‖u‖ ≤ L^(-((s:ℝ)+1))*B := pulse_square_incident hk E hL₁ hIn
  have hwN : ‖U (D w)-D w‖ ≤ L^(-((s:ℝ)+1))*B := by
    have h := hLow hw
    rw [Nat.cast_add,Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((reached_projection_contract E measurableSet_Iic v).trans hv) (by positivity))
  have huN : ‖U (D u)-D u‖ ≤ 2*(L^(-((s:ℝ)+1))*B) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [LinearIsometryEquiv.norm_map,← two_mul]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have hErr : U (D v)-D v = (U (D w)-D w)+(U (D u)-D u) := by
    rw [← hSplit,map_add,map_add]
    abel
  have hIso : ‖D.symm (U (D v))-v‖ = ‖U (D v)-D v‖ := by
    calc
      _ = ‖D.symm (U (D v)-D v)‖ := by rw [map_sub,D.symm_apply_apply]
      _ = _ := D.symm.norm_map _
  rw [hIso,hErr]
  refine (norm_add_le _ _).trans ((add_le_add hwN huN).trans ?_)
  calc
    _ = 3*(L^(-((s:ℝ)+1))*B) := by ring
    _ ≤ L*(L^(-((s:ℝ)+1))*B) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      rw [← mul_assoc]
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hLp, show (1:ℝ) + -((s:ℝ)+1) = -(s:ℝ) by ring]

set_option maxHeartbeats 1200000 in
/-- A rapid norm error on the `L^.91` cap gives a rapid error in every fixed reached graph. -/
theorem movingPlacement_reached_graph_at (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U) (M : ℕ → ℝ) (P : ℝ → Amp → Prop)
    (hRapid : ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) → Amplitude (toAmp c y) →
      P L y → ∀ {v : x.H.E}, boundedEnergy x (L^(91/100:ℝ)) v →
        let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
        ‖U (D v)-D v‖ ≤ L^(-(j:ℝ))*‖v‖) :
    ∀ m j : ℕ, ∃ k : ℕ, m ≤ k ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) → Amplitude (toAmp c y) →
      P L y → ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(9/10:ℝ) →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B → x.F.energy.graphBound k v (B*R^k) →
        let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
        x.F.energy.graphBound m (D.symm (U (D v))-v) (L^(-(j:ℝ))*B) ∧
          x.F.energy.graphBound m (D.symm (U (D v))) (3*B*R^m) := by
  intro m j
  let N := m+1
  obtain ⟨n,hn,C,hC,hCrude⟩ := movingPlacement_crude S hF U hU M N
  let a := 3*(n+N)+1
  let b := a+j+1
  let s := j+b*m+1
  let k := max n (200*(s+1))
  have hnk : n ≤ k := le_max_left _ _
  have hmk : m ≤ k := (Nat.le_succ m).trans (hn.trans hnk)
  refine ⟨k,hmk,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ), eventually_ge_atTop (2*C), hCrude, hRapid (s+1)]
    with L hL₃ hLC hCrude hRapid
  intro y hy hY hAmp hε R hR hRup v B hv hTop D
  let E := x.F.energy
  let err := D.symm (U (D v))-v
  have hE := (freeOrbit x.F c.quantum).positive
  have hL : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 3).trans hL₃
  have hLp := zero_lt_one.trans_le hL
  have hB := (norm_nonneg _).trans hv
  have hR₃ : R ≤ L^(3:ℕ) := (hRup.trans
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (9/10:ℝ) ≤ 3))).trans_eq (Real.rpow_natCast _ _)
  have hvn : E.graphBound n v ((2*B)*(L^(3:ℕ))^n) := by
    refine graphBound_mono_carry E (softBall_intermediate E hE hR hv hTop
      (Nat.cast_nonneg n) (Nat.cast_le.mpr hnk)) ?_
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hR₃ n) (by positivity)
  have heHigh := hCrude hy hY hAmp (hv.trans (by linarith)) hvn
  have heN : ‖err‖ ≤ L^(-(s:ℝ))*B := movingPlacement_reached_norm S U hL₃ hR hRup
    (le_max_right _ _) (hRapid hy hY hAmp hε) hv hTop
  have heBig : E.graphBound N err ((L^(-(s:ℝ))*B)*(L^(b:ℝ))^N) := by
    refine graphBound_mono_carry E heHigh ?_
    calc
      _ ≤ L*B*(L^(3:ℕ))^(n+N) := by
        rw [show C*(2*B) = (2*C)*B by ring]
        gcongr
      _ = L^(a:ℝ)*B := by
        rw [← pow_mul, show L*B*L^(3*(n+N)) = L^(3*(n+N))*L*B by ring,
          ← pow_succ, ← Real.rpow_natCast]
      _ = _ := by
        rw [← Real.rpow_mul_natCast hLp.le]
        calc
          _ = (L^(-(s:ℝ))*L^((b:ℝ)*(N:ℝ)))*B := by
            rw [← Real.rpow_add hLp, show -(s:ℝ)+(b:ℝ)*(N:ℝ) = a by
              dsimp only [s,b,N]; push_cast; ring]
          _ = _ := by ring
  have he : E.graphBound m err (L^(-(j:ℝ))*B) := by
    refine graphBound_mono_carry E (softBall_intermediate E hE
      (Real.one_le_rpow hL (Nat.cast_nonneg b)) heN heBig
      (Nat.cast_nonneg m) (Nat.cast_le.mpr (Nat.le_succ m))) ?_
    rw [← Real.rpow_mul hLp.le]
    calc
      _ = 2*(L^(-(s:ℝ))*L^((b:ℝ)*(m:ℝ)))*B := by ring
      _ = 2*L^(-(j:ℝ)-1)*B := by
        rw [← Real.rpow_add hLp, show -(s:ℝ)+(b:ℝ)*(m:ℝ) = -(j:ℝ)-1 by
          dsimp only [s]; push_cast; ring]
      _ ≤ L*L^(-(j:ℝ)-1)*B := by gcongr; linarith
      _ = _ := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hLp, show (1:ℝ)+(-(j:ℝ)-1) = -(j:ℝ) by ring]
  refine ⟨he,?_⟩
  have hvm := softBall_intermediate E hE hR hv hTop (Nat.cast_nonneg m) (Nat.cast_le.mpr hmk)
  rw [Real.rpow_natCast] at hvm
  have hSum := graphBound_add_rare he hvm
  have heq : err+v = D.symm (U (D v)) := sub_add_cancel ..
  rw [heq] at hSum
  refine graphBound_mono_carry E hSum ?_
  have hDecay : L^(-(j:ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le hL (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) j)))
  have hSmall : L^(-(j:ℝ))*B ≤ B*R^m := by
    calc
      _ ≤ 1*B := mul_le_mul_of_nonneg_right hDecay hB
      _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right hB (one_le_pow₀ hR)
  linarith

theorem movingPlacement_reached_graph_of_rapid (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U) (M : ℕ → ℝ) (ε : ℝ)
    (hRapid : ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) → Amplitude (toAmp c y) →
      xNorm 1 y ≤ ε → ∀ {v : x.H.E}, boundedEnergy x (L^(91/100:ℝ)) v →
        let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
        ‖U (D v)-D v‖ ≤ L^(-(j:ℝ))*‖v‖) :
    ∀ m j : ℕ, ∃ k : ℕ, m ≤ k ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) → Amplitude (toAmp c y) →
      xNorm 1 y ≤ ε → ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(9/10:ℝ) →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B → x.F.energy.graphBound k v (B*R^k) →
        let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
        x.F.energy.graphBound m (D.symm (U (D v))-v) (L^(-(j:ℝ))*B) ∧
          x.F.energy.graphBound m (D.symm (U (D v))) (3*B*R^m) :=
  movingPlacement_reached_graph_at S hF U hU M (fun _ y => xNorm 1 y ≤ ε) hRapid

/-- Fixing a strict physical square cap removes the placement in every fixed comoving graph. -/
theorem movingPlacement_reached_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U) {r : ℝ} (hr : 0 < r)
    (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → U v = v) :
    ∃ ε > (0:ℝ), ∀ M : ℕ → ℝ, (∀ i, 0 ≤ M i) → ∀ m j : ℕ, ∃ k : ℕ, m ≤ k ∧
      ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) →
      Amplitude (toAmp c y) → xNorm 1 y ≤ ε → ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(9/10:ℝ) →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B → x.F.energy.graphBound k v (B*R^k) →
        let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
        x.F.energy.graphBound m (D.symm (U (D v))-v) (L^(-(j:ℝ))*B) ∧
          x.F.energy.graphBound m (D.symm (U (D v))) (3*B*R^m) := by
  let J₀ := (r/c.length)^2
  have hLen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hJ : 0 < J₀ := sq_pos_of_pos (div_pos hr hLen)
  let ε := Real.sqrt (c.hbar*(J₀/2))
  have hε : 0 < ε := Real.sqrt_pos.2 (mul_pos c.quantum (by positivity))
  have hCap : Real.sqrt (J₀*c.length^2) = r := by
    dsimp only [J₀]
    rw [← mul_pow,div_mul_cancel₀ _ hLen.ne',Real.sqrt_sq hr.le]
  refine ⟨ε,hε,fun M _ => movingPlacement_reached_graph_of_rapid S hF U hU M ε ?_⟩
  intro j
  let A (i : ℕ) (_ : ℝ) := 2^i * M i
  filter_upwards [softSquare_fixedUnitary S hF hJ A (fun _ => radialSubpower_const _) j] with L h
  intro y hy hM hAmp hSmall v hv
  have hCentre : responseCoherentSquareCenter (toAmp c y) ≤ J₀/2 := by
    refine (softLabel_squareCenter c (hy 1)).trans ((div_le_iff₀ c.quantum).mpr ?_)
    calc
      _ ≤ ε^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSmall 2
      _ = _ := by dsimp only [ε]; rw [Real.sq_sqrt (by positivity [c.quantum])]; ring
  have hWeight (i : ℕ) : Amplitude (weightAmp (softConcentrationWeight c i) (toAmp c y)) ∧
      normAmp (weightAmp (softConcentrationWeight c i) (toAmp c y)) ≤ A i L := by
    obtain ⟨hw,hwN⟩ := softLabel_unscaled c hy i
    exact ⟨hw,hwN.trans (mul_le_mul_of_nonneg_left (hM i) (by positivity))⟩
  rw [hCap] at h
  exact (h U hFix hAmp hCentre hWeight hv).1

end QG.Scalar.Dynamics.Radiation
