import QG.Scalar.Scattering.LowerClock.FastInsertionColumn
import QG.Scalar.Scattering.Clustering.FastShiftInsertion

/-! The two-date insertion error between occupations two and four. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private fastShift_window fastShift_column_le fastShift_smallPair_le
  from QG.Scalar.Scattering.Clustering.FastShiftInsertion
open private fastFlow_derivative_norm from QG.Scalar.Scattering.Clustering.FastFlowCorrection
open private lowerClock_free_finiteCount from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem datedInsertion_shift_finiteCount (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {n : ℕ} (hn : n ≤ 2) {u : x.H.E}
    (hu : x.F.number.P {((2+n : ℕ) : ℝ)} u = u) (t : ℝ) :
    finiteCount x 5 (delayFreeConjugate x (hardShiftGatedSkew hB hb) t u) := by
  have hfree := fastSharp_free hu t
  have hraise := finiteCount_mono (by omega : (2+n)+1 ≤ 5)
    (fastSharp_finite (fastShift_raise_sharp hB hb (n := 2+n) hfree))
  have hlower := finiteCount_mono (by omega : n+1 ≤ 5)
    (fastSharp_finite (fastShift_lower_sharp hB hb (n := n+1) (by
      rw [show (n+1)+1 = 2+n by omega]
      exact hfree)))
  simp only [delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply]
  apply lowerClock_free_finiteCount
  unfold finiteCount at hraise hlower ⊢
  rw [map_sub, hraise, hlower]

set_option maxHeartbeats 1600000 in
/-- Between sharp occupations two and four, insertion changes the shifted
pairing by order `b^12` uniformly at independent dates and energy cap `b^5`. -/
theorem datedInsertion_two_four (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true) (gain : LowerGainOrdinaryRows p A) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      x.F.number.P {2} u = u → x.F.number.P {4} v = v → ∀ t s : ℝ,
      let X := delayFreeConjugate x (unitaryOp (L.insert.run 1))
      let W := delayFreeConjugate x (unitaryOp (L.shift.run 1))
      ‖⟪X s (W s v), X t (W t u)⟫_ℂ - ⟪W s v, W t u⟫_ℂ‖ ≤ C*b^12*‖u‖*‖v‖ := by
  have hB := L.shifts.small.1
  obtain ⟨T,hT,hshift⟩ := fastShift_window x hB hp.half zero_lt_one
  obtain ⟨η,hη,P,hP,hcol⟩ := fastInsertion_column_count L hp h g gain 5
  obtain ⟨ε,hε,Q,hQ,hsix⟩ := fastSix_insertion L hp h
  let K := max T (max P (P*T))
  have hTK : T ≤ K := le_max_left _ _
  have hPK : P ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hPTK : P*T ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 ≤ K := hT.trans hTK
  obtain ⟨C,hC,hcorrect⟩ := fastFlow_correction L.insert hK
  refine ⟨min (c.mass/4) (min η ε), by positivity [planck_pos c], C + 2*Q, by positivity, ?_⟩
  intro b hb hb₁ hsmall
  have hm : 4*b^5 ≤ c.mass := by linarith [hsmall.trans (min_le_left _ _)]
  have hboth := hsmall.trans (min_le_right _ _)
  have hη' := hboth.trans (min_le_left _ _)
  have hε' := hboth.trans (min_le_right _ _)
  have hE : b^5 ≤ 2*b^5 := by linarith [pow_pos hb 5]
  let X := delayFreeConjugate x (unitaryOp (L.insert.run 1))
  let W := delayFreeConjugate x (unitaryOp (L.shift.run 1))
  let entry (t s : ℝ) (u v : x.H.E) :=
    ⟪X s (W s v), X t (W t u)⟫_ℂ - ⟪W s v, W t u⟫_ℂ
  have hUnit {u v : x.H.E} (heu : boundedEnergy x (b^5) u) (hev : boundedEnergy x (b^5) v)
      (hmu : ‖u‖ ≤ 1) (hmv : ‖v‖ ≤ 1) (hnu : x.F.number.P {2} u = u)
      (hnv : x.F.number.P {4} v = v) (t s : ℝ) :
      ‖entry t s u v‖ ≤ (C + 2*Q)*b^12 := by
    let J := delayFreeConjugate x (hardShiftGatedSkew hB hp.half)
    let W₀ := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hp.half).run 1))
    let j := J t u
    let k := J s v
    obtain ⟨hej,hj,hrj⟩ := hshift hb hm heu hmu t
    obtain ⟨hek,hk,hrk⟩ := hshift hb hm hev hmv s
    have hbase {a : x.H.E} (he : boundedEnergy x (b^5) a) (hc : finiteCount x 5 a)
        (ha : ‖a‖ ≤ 1) : FastFlowColumn L.insert (P*b^9) a :=
      fastShift_column_le (hcol hb hη' (boundedEnergy_mono hE he) hc)
        (mul_le_of_le_one_right (by positivity) ha)
    have hinc {a : x.H.E} (he : boundedEnergy x (2*b^5) a) (hc : finiteCount x 5 a)
        (ha : ‖a‖ ≤ T*b^4) : FastFlowColumn L.insert (P*T*b^13) a :=
      fastShift_column_le (hcol hb hη' he hc) (by
        calc
          _ ≤ P*b^9 * (T*b^4) := mul_le_mul_of_nonneg_left ha (by positivity)
          _ = _ := by ring)
    have huc := hbase heu
      (finiteCount_mono (by decide : 2 ≤ 5) (fastSharp_finite (i := 2) (by simpa using hnu))) hmu
    have hvc := hbase hev
      (finiteCount_mono (by decide : 4 ≤ 5) (fastSharp_finite (i := 4) (by simpa using hnv))) hmv
    have hjc := hinc hej
      (datedInsertion_shift_finiteCount hB hp.half (n := 0) (by decide) (by simpa using hnu) t) hj
    have hkc := hinc hek
      (datedInsertion_shift_finiteCount hB hp.half (n := 2) le_rfl (by simpa using hnv) s) hk
    have hjv : FastFlowSmallPair L.insert (P*T*b^13) j v := by
      intro a w hw
      calc
        _ ≤ ‖v‖ * ‖w‖ := by simpa only [free_norm] using norm_inner_le_norm (x.F.free a v) w
        _ ≤ _ := (mul_le_of_le_one_left (norm_nonneg _) hmv).trans
          (fastFlow_derivative_norm hjc hw)
    have huk : FastFlowSmallPair L.insert (P*T*b^13) u k := by
      intro a w hw
      calc
        _ ≤ ‖k‖ * ‖w‖ := by simpa only [free_norm] using norm_inner_le_norm (x.F.free a k) w
        _ ≤ (T*b^4) * (P*b^9) :=
          mul_le_mul hk (fastFlow_derivative_norm huc hw) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    let r := b^(3/4 : ℝ)
    have hr : 0 < r := Real.rpow_pos_of_pos hb _
    have hr₁ : r ≤ 1 := Real.rpow_le_one hb.le hb₁ (by norm_num)
    have hscaled {D : ℝ} (hD : D ≤ K) (i l : ℕ) (hil : (3/4 : ℝ)*i ≤ l) :
        D*b^l ≤ K*r^i := by
      have hpow : b^l ≤ r^i := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hb.le]
        exact Real.rpow_le_rpow_of_exponent_ge hb hb₁ hil
      exact mul_le_mul hD hpow (pow_nonneg hb.le l) hK
    have hfirst := hscaled hTK 4 4 (by norm_num)
    have htail := hscaled hTK 8 8 (by norm_num)
    have hbase' := hscaled hPK 9 9 (by norm_num)
    have hinc' := hscaled hPTK 13 13 (by norm_num)
    have hmix := hscaled hPTK 16 13 (by norm_num)
    obtain ⟨y,hy,_⟩ := huc t
    obtain ⟨z,hz,_⟩ := huc s
    have hresult := hcorrect hr hr₁ t s u v j k (W₀ t u-u-j) (W₀ s v-v-k)
      (hj.trans hfirst) (hk.trans hfirst) (hrj.trans htail) (hrk.trans htail)
      (fastShift_column_le huc hbase') (fastShift_column_le hvc hbase')
      (fastShift_column_le hjc hinc') (fastShift_column_le hkc hinc')
      (fastShift_smallPair_le hjv hmix) (fastShift_smallPair_le huk hmix) y z hy hz
    have hrpow : r^16 = b^12 := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_natCast b 12]
      norm_num
    dsimp only at hresult
    rw [show u+j+(W₀ t u-u-j) = W₀ t u by abel,
      show v+k+(W₀ s v-v-k) = W₀ s v by abel, hrpow] at hresult
    have hW : W = W₀ := by
      dsimp only [W, W₀]
      rw [Fields.rareReturn_hardShift_flow_eq_of_data L hB hp.half hp.shifts]
    have hError : ‖entry t s u v - (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ)‖ ≤ C*b^12 := by
      simpa only [entry, hW] using hresult
    have hPair := hsix (pow_pos hb 5) hε' heu hev (.inl ⟨hnu, hnv⟩)
    have hPairBound (a : ℝ) (w : x.H.E)
        (hw : HasDerivAt (fun q => L.insert.run q (x.F.free a u)) w 0) :
        ‖⟪x.F.free a v, w⟫_ℂ‖ ≤ Q*b^12 := by
      calc
        _ ≤ Q*(b^5)^3*‖u‖*‖v‖ := hPair a w hw
        _ ≤ Q*(b^5)^3 := (mul_le_of_le_one_right (by positivity) hmv).trans
          (mul_le_of_le_one_right (by positivity) hmu)
        _ = Q*b^15 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hb.le hb₁ (by decide)) hQ
    calc
      _ ≤ ‖entry t s u v - (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ)‖ +
          ‖⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ‖ := norm_le_norm_sub_add _ _
      _ ≤ C*b^12 + (Q*b^12 + Q*b^12) :=
        add_le_add hError ((norm_sub_le _ _).trans (add_le_add (hPairBound t y hy) (hPairBound s z hz)))
      _ = _ := by ring
  intro u v heu hev hnu hnv t s
  change ‖entry t s u v‖ ≤ _
  by_cases huZero : u = 0
  · subst u
    simp [entry]
  by_cases hvZero : v = 0
  · subst v
    simp [entry]
  let normalize (w : x.H.E) := (‖w‖ : ℂ)⁻¹ • w
  have hRecover {w : x.H.E} (hw : w ≠ 0) : (‖w‖ : ℂ) • normalize w = w := by
    dsimp only [normalize]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), one_smul]
  have hNorm {w : x.H.E} (hw : w ≠ 0) : ‖normalize w‖ ≤ 1 := by
    dsimp only [normalize]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hCap {w : x.H.E} (hw : boundedEnergy x (b^5) w) : boundedEnergy x (b^5) (normalize w) := by
    unfold boundedEnergy at hw ⊢
    simp only [normalize, map_smul, hw]
  have hNumber {n : ℝ} {w : x.H.E} (hw : x.F.number.P {n} w = w) :
      x.F.number.P {n} (normalize w) = normalize w := by
    simp only [normalize, map_smul, hw]
  have hNormalized := hUnit (hCap heu) (hCap hev) (hNorm huZero) (hNorm hvZero)
    (hNumber hnu) (hNumber hnv) t s
  have hScale (α β : ℂ) (a w : x.H.E) :
      entry t s (α • a) (β • w) = (conj β * α) * entry t s a w := by
    simp only [entry, map_smul, inner_smul_left, inner_smul_right]
    ring
  calc
    _ = ‖entry t s ((‖u‖ : ℂ) • normalize u) ((‖v‖ : ℂ) • normalize v)‖ := by
      rw [hRecover huZero, hRecover hvZero]
    _ = ‖u‖ * ‖v‖ * ‖entry t s (normalize u) (normalize v)‖ := by
      rw [hScale, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg v), Real.norm_of_nonneg (norm_nonneg u), mul_comm ‖v‖ ‖u‖]
    _ ≤ ‖u‖ * ‖v‖ * ((C + 2*Q)*b^12) :=
      mul_le_mul_of_nonneg_left hNormalized (by positivity)
    _ = _ := by ring

end QG.Scalar.Scattering
