import QG.Scalar.Scattering.SoftLimits.Packets.SoftFlowExpansion
import QG.Scalar.Scattering.Clustering.FastConversionShift

/-! The two-date insertion expansion for the installed lower shift. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private fastShift_window fastShift_column_le from QG.Scalar.Scattering.Clustering.FastShiftInsertion
open private fastConversion_shift_finiteCount from QG.Scalar.Scattering.Clustering.FastConversionShift

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- After subtracting the product of the two shifted columns, the lower
pairing differs from the insertion and its two linear shift corrections
by at most a constant times `b^16`. -/
theorem softShift_expansion (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) {M : ℝ} (hM : 0 < M) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      ‖u‖ ≤ M → ‖v‖ ≤ M → x.F.number.P {2} u = u →
      (x.F.number.P {2} v = v ∨ x.F.number.P {3} v = v) →
      ∀ t : Dates,
        let X := delayFreeConjugate x (unitaryOp (L.insert.run 1))
        let W := delayFreeConjugate x (unitaryOp (L.shift.run 1))
        let J := delayFreeConjugate x (hardShiftGatedSkew L.shifts.small.1 hp.half)
        ‖(⟪X t.outgoing (W t.outgoing v), X t.incoming (W t.incoming u)⟫_ℂ -
            ⟪W t.outgoing v, W t.incoming u⟫_ℂ) / Complex.I -
          (datedInsertion L.insert t u v + datedInsertion L.insert t (J t.incoming u) v +
            datedInsertion L.insert t u (J t.outgoing v))‖ ≤ C * b^16 := by
  have hB := L.shifts.small.1
  obtain ⟨T, hT, hshift⟩ := fastShift_window x hB hp.half hM
  obtain ⟨η₀, hη₀, P, hP, hcol⟩ := fastInsertion_column L hp h g hgain
  let K := T + P*M + P*T
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hTK : T ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg hP hM.le, mul_nonneg hP hT]
  have hPM : P*M ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg hP hT]
  have hPT : P*T ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg hP hM.le]
  obtain ⟨C, hC, hexpand⟩ := softFlow_expansion L.insert hK
  refine ⟨min (c.mass/4) η₀, by positivity [planck_pos c], C, hC, ?_⟩
  intro b hb hb₁ hsmall u v heu hev hmu hmv hnu hnv t
  have hm : 4*b^5 ≤ c.mass := by linarith [hsmall.trans (min_le_left _ _)]
  have hη := hsmall.trans (min_le_right _ _)
  let J := delayFreeConjugate x (hardShiftGatedSkew hB hp.half)
  let W := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hp.half).run 1))
  let j := J t.incoming u
  let k := J t.outgoing v
  obtain ⟨hej, hj, hrj⟩ := hshift hb hm heu hmu t.incoming
  obtain ⟨hek, hk, hrk⟩ := hshift hb hm hev hmv t.outgoing
  have hcounts {a : x.H.E} {n : ℕ} (hn : n ≤ 1)
      (ha : x.F.number.P {((2+n : ℕ) : ℝ)} a = a) (s : ℝ) :
      finiteCount x 4 a ∧ finiteCount x 4 (J s a) :=
    ⟨finiteCount_mono (by omega : 2+n ≤ 4) (fastSharp_finite ha),
      fastConversion_shift_finiteCount hB hp.half hn ha s⟩
  obtain ⟨hcu, hcj⟩ := hcounts (n := 0) (by decide) (by simpa using hnu) t.incoming
  have hvk : finiteCount x 4 v ∧ finiteCount x 4 k := by
    rcases hnv with hv | hv
    · exact hcounts (n := 0) (by decide) (by simpa using hv) t.outgoing
    · exact hcounts (n := 1) (by decide) (by simpa using hv) t.outgoing
  obtain ⟨hcv, hck⟩ := hvk
  have hE : b^5 ≤ 2*b^5 := by linarith [pow_pos hb 5]
  have hbase {a : x.H.E} (he : boundedEnergy x (b^5) a)
      (hn : finiteCount x 4 a) (ha : ‖a‖ ≤ M) : FastFlowColumn L.insert (K*b^9) a :=
    fastShift_column_le (hcol hb hη (boundedEnergy_mono hE he) hn) (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha hP).trans hPM)
        (by positivity))
  have hinc {a : x.H.E} (he : boundedEnergy x (2*b^5) a)
      (hn : finiteCount x 4 a) (ha : ‖a‖ ≤ T*b^4) : FastFlowColumn L.insert (K*b^13) a :=
    fastShift_column_le (hcol hb hη he hn) (by
      calc
        _ ≤ P*b^9 * (T*b^4) := mul_le_mul_of_nonneg_left ha (by positivity)
        _ = P*T * b^13 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPT (by positivity))
  have hscaled (n : ℕ) := mul_le_mul_of_nonneg_right hTK (pow_nonneg hb.le n)
  have hresult := hexpand hb hb₁ t u v j k (W t.incoming u-u-j) (W t.outgoing v-v-k)
    (hj.trans (hscaled 4)) (hk.trans (hscaled 4)) (hrj.trans (hscaled 8)) (hrk.trans (hscaled 8))
    (hbase heu hcu hmu) (hbase hev hcv hmv) (hinc hej hcj hj) (hinc hek hck hk)
  dsimp only at hresult
  rw [show u+j+(W t.incoming u-u-j) = W t.incoming u by abel,
    show v+k+(W t.outgoing v-v-k) = W t.outgoing v by abel] at hresult
  rw [Fields.rareReturn_hardShift_flow_eq_of_data L hB hp.half hp.shifts]
  exact hresult

end QG.Scalar.Scattering
