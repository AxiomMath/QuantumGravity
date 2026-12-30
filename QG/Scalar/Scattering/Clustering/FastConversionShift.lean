import QG.Scalar.Scattering.Clustering.FastShiftInsertion

/-! A two-date reduction to the insertion derivatives for the conversion channels. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private fastShift_window fastShift_column_le fastShift_smallPair_le
  from QG.Scalar.Scattering.Clustering.FastShiftInsertion
open private fastFlow_derivative_norm from QG.Scalar.Scattering.Clustering.FastFlowCorrection
open private lowerClock_free_finiteCount from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem fastConversion_shift_finiteCount (hB : 0 < B) (hb : B ≤ c.mass/2)
    {n : ℕ} (hn : n ≤ 1) {u : x.H.E}
    (hu : x.F.number.P {((2+n : ℕ) : ℝ)} u = u) (t : ℝ) :
    finiteCount x 4 (delayFreeConjugate x (hardShiftGatedSkew hB hb) t u) := by
  have hfree := fastSharp_free hu t
  have hraise := finiteCount_mono (by omega : (2+n)+1 ≤ 4)
    (fastSharp_finite (fastShift_raise_sharp hB hb (n := 2+n) hfree))
  have hlower := finiteCount_mono (by omega : n+1 ≤ 4)
    (fastSharp_finite (fastShift_lower_sharp hB hb (n := n+1) (by
      rw [show (n+1)+1 = 2+n by omega]
      exact hfree)))
  simp only [delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply]
  apply lowerClock_free_finiteCount
  unfold finiteCount at hraise hlower ⊢
  rw [map_sub, hraise, hlower]

set_option maxHeartbeats 1600000 in
/-- For the two conversion channels at the same sharp occupation, the signed
insertion derivatives approximate the full shifted entry at independent dates. -/
theorem fastConversion_shift (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) {M : ℝ} (hM : 0 < M) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ (n : ℕ), n ≤ 1 → ∀ {u v : x.H.E},
      boundedEnergy x (b^5) u → boundedEnergy x (b^5) v → ‖u‖ ≤ M → ‖v‖ ≤ M →
      x.F.number.P {((2+n : ℕ) : ℝ)} u = u → x.F.number.P {((2+n : ℕ) : ℝ)} v = v →
      fastTwoScalars x u = u → fastTwoScalars x v = 0 →
      ∀ t s : ℝ, ∃ y z : x.H.E,
        HasDerivAt (fun a => L.insert.run a (x.F.free t u)) y 0 ∧
        HasDerivAt (fun a => L.insert.run a (x.F.free s u)) z 0 ∧
        let X := delayFreeConjugate x (unitaryOp (L.insert.run 1))
        let W := delayFreeConjugate x (unitaryOp (L.shift.run 1))
        ‖⟪X s (W s v), X t (W t u)⟫_ℂ -
          (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ)‖ ≤ C * b^12 := by
  have hB := L.shifts.small.1
  obtain ⟨T,hT,hshift⟩ := fastShift_window x hB hp.half hM
  obtain ⟨η,hη,P,hP,hcol⟩ := fastInsertion_column L hp h g hgain
  let K := T + P*M + P*T + P*T*M
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hTK : T ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ P*M by positivity, show 0 ≤ P*T by positivity,
      show 0 ≤ P*T*M by positivity]
  have hPM : P*M ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ P*T by positivity, show 0 ≤ P*T*M by positivity]
  have hPT : P*T ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ P*M by positivity, show 0 ≤ P*T*M by positivity]
  have hPTM : P*T*M ≤ K := le_add_of_nonneg_left (by positivity)
  obtain ⟨C,hC,hcorrect⟩ := fastFlow_correction L.insert hK
  refine ⟨min (c.mass/4) η, by positivity [planck_pos c], C, hC, ?_⟩
  intro b hb hb₁ hsmall n hn u v heu hev hmu hmv hnu hnv hsu hsv t s
  have hm : 4*b^5 ≤ c.mass := by linarith [hsmall.trans (min_le_left _ _)]
  have hη' := hsmall.trans (min_le_right _ _)
  let J := delayFreeConjugate x (hardShiftGatedSkew hB hp.half)
  let W := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hp.half).run 1))
  let j := J t u
  let k := J s v
  obtain ⟨hej,hj,hrj⟩ := hshift hb hm heu hmu t
  obtain ⟨hek,hk,hrk⟩ := hshift hb hm hev hmv s
  have hE : b^5 ≤ 2*b^5 := by linarith [pow_pos hb 5]
  have hbase {a : x.H.E} (he : boundedEnergy x (b^5) a)
      (hc : x.F.number.P {((2+n : ℕ) : ℝ)} a = a) (ha : ‖a‖ ≤ M) :
      FastFlowColumn L.insert (P*M*b^9) a := by
    have hcount := finiteCount_mono (by omega : 2+n ≤ 4) (fastSharp_finite hc)
    apply fastShift_column_le (hcol hb hη' (boundedEnergy_mono hE he) hcount)
    rw [mul_right_comm P]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hP) (by positivity)
  have hinc {a : x.H.E} (he : boundedEnergy x (2*b^5) a)
      (hc : finiteCount x 4 a) (ha : ‖a‖ ≤ T*b^4) :
      FastFlowColumn L.insert (P*T*b^13) a :=
    fastShift_column_le (hcol hb hη' he hc) (by
      calc
        _ ≤ P*b^9 * (T*b^4) := mul_le_mul_of_nonneg_left ha (by positivity)
        _ = _ := by ring)
  have huc := hbase heu hnu hmu
  have hvc := hbase hev hnv hmv
  have hjc := hinc hej (fastConversion_shift_finiteCount hB hp.half hn hnu t) hj
  have hkc := hinc hek (fastConversion_shift_finiteCount hB hp.half hn hnv s) hk
  obtain ⟨y,hy,_⟩ := huc t
  obtain ⟨z,hz,_⟩ := huc s
  refine ⟨y,z,hy,hz,?_⟩
  have hjv : FastFlowSmallPair L.insert (P*T*M*b^13) j v := by
    intro a w hw
    calc
      _ ≤ ‖v‖ * ‖w‖ := by simpa only [free_norm] using norm_inner_le_norm (x.F.free a v) w
      _ ≤ M * (P*T*b^13) :=
        mul_le_mul hmv (fastFlow_derivative_norm hjc hw) (norm_nonneg _) hM.le
      _ = _ := by ring
  have huk : FastFlowSmallPair L.insert (P*T*M*b^13) u k := by
    intro a w hw
    calc
      _ ≤ ‖k‖ * ‖w‖ := by simpa only [free_norm] using norm_inner_le_norm (x.F.free a k) w
      _ ≤ (T*b^4) * (P*M*b^9) :=
        mul_le_mul hk (fastFlow_derivative_norm huc hw) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let r := b^(3/4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hb _
  have hr₁ : r ≤ 1 := Real.rpow_le_one hb.le hb₁ (by norm_num)
  have hpow (i l : ℕ) (hil : (3/4 : ℝ)*i ≤ l) : b^l ≤ r^i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hb.le]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb₁ hil
  have hscaled {D : ℝ} (hD : D ≤ K) (i l : ℕ) (hil : (3/4 : ℝ)*i ≤ l) :
      D*b^l ≤ K*r^i :=
    mul_le_mul hD (hpow i l hil) (pow_nonneg hb.le l) hK
  have hfirst := hscaled hTK 4 4 (by norm_num)
  have htail := hscaled hTK 8 8 (by norm_num)
  have hbase' := hscaled hPM 9 9 (by norm_num)
  have hinc' := hscaled hPT 13 13 (by norm_num)
  have hmix := hscaled hPTM 16 13 (by norm_num)
  have hresult := hcorrect hr hr₁ t s u v j k (W t u-u-j) (W s v-v-k)
    (hj.trans hfirst) (hk.trans hfirst) (hrj.trans htail) (hrk.trans htail)
    (fastShift_column_le huc hbase') (fastShift_column_le hvc hbase')
    (fastShift_column_le hjc hinc') (fastShift_column_le hkc hinc')
    (fastShift_smallPair_le hjv hmix) (fastShift_smallPair_le huk hmix) y z hy hz
  have hw : ⟪W s v, W t u⟫_ℂ = 0 := fastShift_orthogonal hB hp.half hsu hsv t s
  dsimp only at hresult
  rw [show u+j+(W t u-u-j) = W t u by abel,
    show v+k+(W s v-v-k) = W s v by abel, hw, sub_zero] at hresult
  have hrpow : r^16 = b^12 := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_natCast b 12]
    norm_num
  rw [Fields.rareReturn_hardShift_flow_eq_of_data L hB hp.half hp.shifts]
  simpa only [hrpow] using hresult

end QG.Scalar.Scattering
