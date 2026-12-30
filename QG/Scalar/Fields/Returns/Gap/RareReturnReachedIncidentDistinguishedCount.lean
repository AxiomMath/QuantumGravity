import QG.Scalar.Fields.Transfers.MovingDistinguishedInstalledRow
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer

/-! Signed ordinary-number transfer of the original guarded distinguished row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Scattering
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private movingDistinguishedJoin movingDistinguishedJoin_preserving
  from QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates

variable {H : Hilbert} {d e n : ℕ}

private theorem distinguished_additive_commutes_number (S : Sectors H) (h : ℝ)
    {J : Set ℝ} (hJ : MeasurableSet J) {a : Space3 → ℝ} (ha : Measurable a)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : H.E) :
    let Q := (S.fock h).number.P J
    let A := (sharpAdditiveObservable a ha).spectral S
    A.bounded f (Q v) = Q (A.bounded f v) := by
  intro Q A
  apply S.ext
  intro j
  filter_upwards [(sharpAdditiveObservable a ha).spectral_bounded S hf j (Q v),
    (sharpAdditiveObservable a ha).spectral_bounded S hf j v,
    (S.fock h).count J hJ j v, (S.fock h).count J hJ j (A.bounded f v)]
    with k h₁ h₂ h₃ h₄
  change S.wave j (Q v) k = (if (j : ℝ) ∈ J then S.wave j v k else 0) at h₃
  change S.wave j (Q (A.bounded f v)) k =
    (if (j : ℝ) ∈ J then S.wave j (A.bounded f v) k else 0) at h₄
  rw [h₁, h₄, h₃, h₂]
  split <;> simp

private theorem distinguished_prepare_commutes_number (S : Sectors H) (h : ℝ)
    (G : MovingDistinguishedGuard) {J : Set ℝ} (hJ : MeasurableSet J) (v : H.E) :
    G.prepare S ((S.fock h).number.P J v) = (S.fock h).number.P J (G.prepare S v) := by
  simp only [MovingDistinguishedGuard.prepare, MovingDistinguishedGuard.softOp,
    ContinuousLinearMap.comp_apply]
  rw [distinguished_additive_commutes_number S h hJ G.softMeas G.softProfile_borel,
    distinguished_additive_commutes_number S h hJ G.hardMeas
      ⟨G.hardProfile_meas, G.hardNorm, G.hardProfile_bound⟩]

private theorem distinguished_guarded_number_wave (S : Sectors H) (h : ℝ)
    (G : MovingDistinguishedGuard) {J : Set ℝ} (hJ : MeasurableSet J) (v : H.E) :
    ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      movingDistinguishedDividedWave G.hard G.soft
        (S.wave (1+(d+n)) (G.prepare S ((S.fock h).number.P J v))) p =
      if (((1+(d+n)) : ℕ) : ℝ) ∈ J then
        movingDistinguishedDividedWave G.hard G.soft
          (S.wave (1+(d+n)) (G.prepare S v)) p else 0 := by
  rw [distinguished_prepare_commutes_number S h G hJ]
  let v' := G.prepare S v
  let P := (movingDistinguishedJoin d n).trans (joinEquiv 1 (d+n))
  have hJ' : MeasurePreserving (joinEquiv 1 (d+n)) ((dm 1).prod (dm (d+n))) (dm (1+(d+n))) := by
    simpa only [funext (joinEquiv_apply (d := 1) (n := d+n)), Function.uncurry_def] using
      join_preserving 1 (d+n)
  have hP := (hJ'.comp (movingDistinguishedJoin_preserving d n)).quasiMeasurePreserving
  have hWave := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Shell (1+(d+n))))) (ν := (Measure.count : Measure (Spins (1+(d+n)))))).ae
    ((S.fock h).count J hJ (1+(d+n)) v')
  filter_upwards [hP.ae hWave] with p hp
  change S.wave (1+(d+n)) ((S.fock h).number.P J v') (P p).1 =
    if (((1+(d+n)) : ℕ) : ℝ) ∈ J then S.wave (1+(d+n)) v' (P p).1 else 0 at hp
  by_cases hj : (((1+(d+n)) : ℕ) : ℝ) ∈ J
  · rw [ite_eq_left hj] at hp ⊢
    simp only [P, v', MeasurableEquiv.trans_apply] at hp
    simp only [movingDistinguishedDividedWave, movingDistinguishedSoftWave,
      movingDistinguishedCoordinates, movingDistinguishedWave, raw, ← joinEquiv_apply, hp]
  · rw [ite_eq_right hj] at hp ⊢
    simp only [P, v', MeasurableEquiv.trans_apply] at hp
    simp only [movingDistinguishedDividedWave, movingDistinguishedSoftWave,
      movingDistinguishedCoordinates, movingDistinguishedWave, raw, ← joinEquiv_apply, hp,
      Pi.zero_apply, mul_zero]

set_option maxHeartbeats 950000 in
/-- The original number cut following the row equals the translated cut
preceding it. The hard particle and all spectators cancel in the cut shift. -/
theorem movingDistinguished_numberCut_shift (S : Sectors H) (h : ℝ)
    (G₁ G₂ : MovingDistinguishedGuard)
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (hq : Measurable q) (K : ∀ n, MovingDistinguishedKernel d e n) (T : Op H)
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
      (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft q K)
    (b : ℝ) :
    let N := (S.fock h).number
    N.P (Iic (b+((d : ℝ)-e))) * T = T * N.P (Iic b) := by
  intro N
  let P := N.P (Iic b)
  let Q := N.P (Iic (b+((d : ℝ)-e)))
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  change ⟪u, Q (T v)⟫_ℂ = ⟪u, T (P v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, (N.symm _ measurableSet_Iic).adjoint_eq, hT, hT]
  unfold movingDistinguishedDividedForm
  apply tsum_congr
  intro n
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure e
  let U (u : H.E) := movingDistinguishedDividedWave G₁.hard G₁.soft
    (S.wave (1+(d+n)) (G₁.prepare S u))
  let V (v : H.E) := movingDistinguishedDividedWave G₂.hard G₂.soft
    (S.wave (1+(e+n)) (G₂.prepare S v))
  let Vf (p : MovingDistinguishedActive e × (Space3 × Modes n)) :=
    if (((1+(e+n)) : ℕ) : ℝ) ≤ b then V v p else 0
  have hV : movingDistinguishedTransfer ν q (K n) (V (P v)) =ᵐ[μ.prod (volume.prod (dm n))]
      movingDistinguishedTransfer ν q (K n) Vf :=
    movingDistinguishedTransfer_congr μ ν (dm n) hq (K n)
      (distinguished_guarded_number_wave S h G₂ measurableSet_Iic v)
  change (∫ p, conj (U (Q u) p) * movingDistinguishedTransfer ν q (K n) (V v) p
      ∂μ.prod (volume.prod (dm n))) =
    ∫ p, conj (U u p) * movingDistinguishedTransfer ν q (K n) (V (P v)) p
      ∂μ.prod (volume.prod (dm n))
  apply integral_congr_ae
  filter_upwards [distinguished_guarded_number_wave (d := d) (n := n) S h G₁
    (measurableSet_Iic (a := b+((d : ℝ)-e))) u, hV] with p hu hv
  change U (Q u) p =
    (if (((1+(d+n)) : ℕ) : ℝ) ≤ b+((d : ℝ)-e) then U u p else 0) at hu
  have hCut : (((1+(d+n)) : ℕ) : ℝ) ≤ b+((d : ℝ)-e) ↔
      (((1+(e+n)) : ℕ) : ℝ) ≤ b := by
    push_cast
    constructor <;> intro hp <;> linarith
  simp only [hu, hCut, hv]
  by_cases hb : (((1+(e+n)) : ℕ) : ℝ) ≤ b
  · simp only [ite_eq_left hb, Vf]
  · simp only [ite_eq_right hb, Vf, map_zero, zero_mul, mul_zero,
      movingDistinguishedTransfer, integral_zero]

/-- Realization via the original Fock waves preserves every ordinary number cut. -/
theorem movingDistinguished_original_numberCut {h : ℝ} (F : Fock H h)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    ((fockCoordinates F).fock h).number.P J = F.number.P J := by
  ext v : 1
  apply (fockCoordinates F).ext
  intro n
  exact Filter.EventuallyEq.trans (((fockCoordinates F).fock h).count J hJ n v)
    (Filter.EventuallyEq.symm (F.count J hJ n v))

/-- The guarded row on the actual Fock space has signed count width
`d-e`. The reversed row has signed width `e-d`. -/
theorem movingDistinguished_original_numberTransfer {h : ℝ} (F : Fock H h)
    (G₁ G₂ : MovingDistinguishedGuard)
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (hq : Measurable q) (K : ∀ n, MovingDistinguishedKernel d e n) (T : Op H)
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm (fockCoordinates F)
      (G₁.prepare (fockCoordinates F) u) (G₂.prepare (fockCoordinates F) v)
      G₁.hard G₂.hard G₁.soft G₂.soft q K) :
    TrialTransferUp F.number T ((d : ℝ)-e) ∧
      TrialTransferUp F.number (star T) ((e : ℝ)-d) := by
  have hShift (b : ℝ) : F.number.P (Iic (b+((d : ℝ)-e))) * T =
      T * F.number.P (Iic b) := by
    simpa only [movingDistinguished_original_numberCut F measurableSet_Iic] using
      movingDistinguished_numberCut_shift (fockCoordinates F) h G₁ G₂ q hq K T hT b
  constructor
  · intro b
    rw [hShift b, mul_assoc, ← F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  · intro b
    have hb := congrArg star (hShift (b+((e : ℝ)-d)))
    rw [show b+((e : ℝ)-d)+((d : ℝ)-e) = b by ring] at hb
    simp only [star_mul, (F.number.symm _ measurableSet_Iic).star_eq] at hb
    rw [← hb, mul_assoc, ← F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

/-- The self-adjoint pair of physical rows costs the absolute difference
of the two active soft counts. -/
theorem movingDistinguished_original_paired_numberTransfer {h : ℝ} (F : Fock H h)
    (G₁ G₂ : MovingDistinguishedGuard)
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (hq : Measurable q) (K : ∀ n, MovingDistinguishedKernel d e n) (T : Op H)
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm (fockCoordinates F)
      (G₁.prepare (fockCoordinates F) u) (G₂.prepare (fockCoordinates F) v)
      G₁.hard G₂.hard G₁.soft G₂.soft q K) :
    TrialTransferUp F.number (T+T.adjoint) |(d : ℝ)-e| := by
  obtain ⟨hUp,hDown⟩ := movingDistinguished_original_numberTransfer F G₁ G₂ q hq K T hT
  have hRev : (e : ℝ)-d ≤ |(d : ℝ)-e| := by
    rw [← neg_sub]
    exact neg_le_abs _
  exact (hUp.mono (le_abs_self _)).add (hDown.mono hRev)

end QG.Scalar.Fields
