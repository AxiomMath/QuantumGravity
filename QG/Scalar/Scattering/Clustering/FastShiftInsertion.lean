import QG.Scalar.Scattering.Clustering.FastSixInsertion
import QG.Scalar.Scattering.LowerClock.FastInsertionColumn
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftInstalled

/-! At independent free dates, replacing both shifted columns by the
unshifted ones in the signed derivative costs at most a constant times
energy to the power 16/5. The insertion itself is used only to first
order. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem fastShift_window (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    {M : ℝ} (hM : 0 < M) :
    ∃ T ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → 4*b^5 ≤ c.mass →
      ∀ {u : x.H.E}, boundedEnergy x (b^5) u → ‖u‖ ≤ M → ∀ t : ℝ,
      let j := delayFreeConjugate x (hardShiftGatedSkew hB hb) t u
      let w := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run 1)) t u
      boundedEnergy x (2*b^5) j ∧ ‖j‖ ≤ T*b^4 ∧ ‖w-u-j‖ ≤ T*b^8 := by
  obtain ⟨C,hC,h⟩ := fastShift_taylor x hB hb (ρ := 1/5) (by norm_num) (by norm_num)
  refine ⟨C*M, by positivity, ?_⟩
  intro b hpos hm u hu hnorm t
  obtain ⟨he,hj,hw⟩ := h (by positivity) hm hu t
  have hp : (b^5)^(1 - (1/5 : ℝ)) = b^4 := by
    rw [← Real.rpow_natCast_mul hpos.le]
    norm_num
  have hq : (b^5)^(2 - 2*(1/5 : ℝ)) = b^8 := by
    rw [← Real.rpow_natCast_mul hpos.le]
    norm_num
  rw [hp] at hj
  rw [hq] at hw
  refine ⟨he, hj.trans ?_, hw.trans ?_⟩
  · rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hC.le) (by positivity)
  · rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hC.le) (by positivity)

private theorem fastShift_column_le {F : RadialGroup.Flow x} {u : x.H.E} {L K : ℝ}
    (h : FastFlowColumn F L u) (hk : L ≤ K) : FastFlowColumn F K u := by
  intro d
  obtain ⟨y,hy,hbound⟩ := h d
  exact ⟨y, hy, hbound.trans hk⟩

private theorem fastShift_smallPair_le {F : RadialGroup.Flow x} {u v : x.H.E} {L K : ℝ}
    (h : FastFlowSmallPair F L u v) (hk : L ≤ K) : FastFlowSmallPair F K u v :=
  fun d y hy => (h d y hy).trans hk

set_option maxHeartbeats 1600000 in
/-- The two free origins can be exchanged before taking the conjugate.
This estimate therefore also controls the reverse reading with its
own incoming and outgoing dates. -/
theorem fastShift_insertion (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) {M : ℝ} (hM : 0 < M) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {r : ℝ}, 2*b^5 * (2*b^5/c.mass)^4 < r → ∀ {u v : x.H.E},
      boundedEnergy x (b^5) u → boundedEnergy x (b^5) v → ‖u‖ ≤ M → ‖v‖ ≤ M →
      x.F.number.P {2} u = u → x.F.number.P {3} v = v →
      fastTwoScalars x u = u → fastTwoScalars x v = 0 →
      (∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 →
        ∀ j, i j ≠ sc ∧ r ≤ ‖c.hbar • k j‖) →
      ∀ (t s : ℝ) (y z : x.H.E),
      HasDerivAt (fun a => L.insert.run a (x.F.free t u)) y 0 →
      HasDerivAt (fun a => L.insert.run a (x.F.free s u)) z 0 →
      let X := delayFreeConjugate x (unitaryOp (L.insert.run 1))
      let W := delayFreeConjugate x (unitaryOp (L.shift.run 1))
      ‖⟪X s (W s v), X t (W t u)⟫_ℂ -
        (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ)‖ ≤ C * b^16 := by
  have hB := L.shifts.small.1
  obtain ⟨T,hT,hshift⟩ := fastShift_window x hB hp.half hM
  obtain ⟨η,hη,P,hP,hcol⟩ := fastInsertion_column L hp h g hgain
  obtain ⟨ε,hε,Q,hQ,hsix⟩ := fastSix_insertion L hp h
  let K := T + P*M + P*T + 8*Q*T*M
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hTK : T ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ P*M by positivity, show 0 ≤ P*T by positivity,
      show 0 ≤ 8*Q*T*M by positivity]
  have hPM : P*M ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ P*T by positivity, show 0 ≤ 8*Q*T*M by positivity]
  have hPT : P*T ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ P*M by positivity, show 0 ≤ 8*Q*T*M by positivity]
  have hQM : 8*Q*T*M ≤ K := le_add_of_nonneg_left (by positivity)
  obtain ⟨C,hC,hr⟩ := fastFlow_correction L.insert hK
  refine ⟨min (c.mass/4) (min η (ε/2)), by positivity [planck_pos c], C, hC, ?_⟩
  intro b hb hb₁ hsmall r hradius u v heu hev hmu hmv hnu hnv hsu hsv ht t s y z hy hz
  have hm : 4*b^5 ≤ c.mass := by linarith [hsmall.trans (min_le_left _ _)]
  have hboth := hsmall.trans (min_le_right _ _)
  have hη' := hboth.trans (min_le_left _ _)
  have hε' : 2*b^5 ≤ ε := by linarith [hboth.trans (min_le_right _ _)]
  let J := delayFreeConjugate x (hardShiftGatedSkew hB hp.half)
  let W := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hp.half).run 1))
  let j := J t u
  let k := J s v
  obtain ⟨hej,hj,hrj⟩ := hshift hb hm heu hmu t
  obtain ⟨hek,hk,hrk⟩ := hshift hb hm hev hmv s
  obtain ⟨hnj,hsoft⟩ := fastShift_scalar_column p hB hp.half (by positivity) hradius hnu heu hsu t
  have hnk := fastShift_tensor_column p hB hp.half (by positivity) hradius hnv hev ht s
  have hE : b^5 ≤ 2*b^5 := by linarith [pow_pos hb 5]
  have hu' := boundedEnergy_mono hE heu
  have hv' := boundedEnergy_mono hE hev
  have hbase {a : x.H.E} (he : boundedEnergy x (2*b^5) a)
      (hn : finiteCount x 4 a) (ha : ‖a‖ ≤ M) : FastFlowColumn L.insert (K*b^9) a :=
    fastShift_column_le (hcol hb hη' he hn) (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha hP).trans hPM)
        (by positivity))
  have hinc {a : x.H.E} (he : boundedEnergy x (2*b^5) a)
      (hn : finiteCount x 4 a) (ha : ‖a‖ ≤ T*b^4) : FastFlowColumn L.insert (K*b^13) a :=
    fastShift_column_le (hcol hb hη' he hn) (by
      calc
        _ ≤ P*b^9 * (T*b^4) := mul_le_mul_of_nonneg_left ha (by positivity)
        _ = P*T * b^13 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPT (by positivity))
  have hmix {a w : x.H.E} (ha : ‖a‖ ≤ T*b^4) (hw : ‖w‖ ≤ M) :
      Q * (2*b^5)^3 * ‖a‖ * ‖w‖ ≤ K*b^16 := by
    calc
      _ ≤ Q * (2*b^5)^3 * (T*b^4) * M := by gcongr
      _ = 8*Q*T*M * b^19 := by ring
      _ ≤ _ := mul_le_mul hQM (pow_le_pow_of_le_one hb.le hb₁ (by decide))
        (by positivity) hK
  have hjv := hsix (by positivity) hε' hej hv' (.inr ⟨hnj,hnv,r,hsoft,ht⟩)
  have huk := hsix (by positivity) hε' hu' hek (.inl ⟨hnu,hnk⟩)
  have hcu : finiteCount x 4 u := finiteCount_mono (by decide : 2 ≤ 4)
    (fastSharp_finite (by simpa using hnu))
  have hcv : finiteCount x 4 v := finiteCount_mono (by decide : 3 ≤ 4)
    (fastSharp_finite (by simpa using hnv))
  have hcj : finiteCount x 4 j := finiteCount_mono (by decide : 3 ≤ 4)
    (fastSharp_finite (by simpa using hnj))
  have hck : finiteCount x 4 k := fastSharp_finite (by simpa using hnk)
  have hscaled (n : ℕ) := mul_le_mul_of_nonneg_right hTK (pow_nonneg hb.le n)
  have hresult := hr hb hb₁ t s u v j k (W t u-u-j) (W s v-v-k)
    (hj.trans (hscaled 4)) (hk.trans (hscaled 4)) (hrj.trans (hscaled 8)) (hrk.trans (hscaled 8))
    (hbase hu' hcu hmu) (hbase hv' hcv hmv) (hinc hej hcj hj) (hinc hek hck hk)
    (fastShift_smallPair_le hjv (hmix hj hmv))
    (fastShift_smallPair_le huk (by rw [mul_right_comm _ ‖u‖]; exact hmix hk hmu)) y z hy hz
  have hw : ⟪W s v, W t u⟫_ℂ = 0 := fastShift_orthogonal hB hp.half hsu hsv t s
  dsimp only at hresult
  rw [show u+j+(W t u-u-j) = W t u by abel,
    show v+k+(W s v-v-k) = W s v by abel, hw, sub_zero] at hresult
  rw [Fields.rareReturn_hardShift_flow_eq_of_data L hB hp.half hp.shifts]
  exact hresult

end QG.Scalar.Scattering
