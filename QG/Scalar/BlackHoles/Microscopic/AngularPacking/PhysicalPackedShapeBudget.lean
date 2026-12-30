import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedRadialBudget
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockInverseSelection

/-! The literal live and spent packed shape reads preserve the radial budget. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPackedShapeBudget

open QG.Canonical.BH.IdleLaw (Opening)
open QG.Canonical.PolygonView (Shapes)
open PhysicalPackedCoefficientSynthesis (keyIntegral keyShape)
open private positiveMeasure conj_memLp tensor_memLp shape_memLp
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private keyed keyed_ae norm_keyed_sum_sq norm_toLp_sq
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedRadialBudget
open private pulse_norm_sq_integral from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockInverseSelection

private abbrev BinIndex {s : IdleLaw.Setting} (p : Packed s) :=
  Σ j : Fin p.bins, Fin (p.size j)

private theorem intervals_apart {s : IdleLaw.Setting} (p : Packed s) :
    Pairwise (fun j k => Disjoint (p.I j) (p.I k)) := by
  have hpw : 0 ≤ p.width :=
    (div_nonneg (Real.rpow_nonneg (by unfold r; positivity) _) (by norm_num)).trans p.small.1.1
  have aux {i j : Fin p.bins} (h : i < j) : Disjoint (p.I i) (p.I j) := by
    rw [p.slices i, p.slices j, Set.disjoint_left]
    intro y hi hj
    have hcast : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hj.1.trans' (add_le_add_right
      (mul_le_mul_of_nonneg_right hcast hpw) _))) hi.2
  intro i j h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact aux hij
  · exact (aux hji).symm

private theorem bins_gram {s : IdleLaw.Setting} (p : Packed s) (a b : BinIndex p) :
    waveGram (p.v a.1 a.2) (p.v b.1 b.2) = if a = b then 1 else 0 := by
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  by_cases h : a = b
  · subst b
    rw [(p.columns a).1]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  · have hne : (⟨a,i⟩ : BinIndex p) ≠ ⟨b,j⟩ := fun he => h (congrArg Sigma.fst he)
    rw [ite_eq_right hne, waveGram, ← integral_zero (α := ℝ) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ((p.columns a).2.1 i).2,
      ae_restrict_of_ae ((p.columns b).2.1 j).2] with η hi hj
    by_cases ha : η ∈ p.I a
    · have hb := fun hb => Set.disjoint_left.mp (intervals_apart p h) ha hb
      have hz : p.v b j η = 0 := hj.trans (indicator_of_notMem hb _)
      simp [hz]
    · have hz : p.v a i η = 0 := hi.trans (indicator_of_notMem ha _)
      simp [hz]

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι]

omit [CompleteSpace E] in
private theorem vectorSum_memLp {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (a : ι → A → ℂ) (ha : ∀ j, MemLp (a j) 2 μ) (v : ι → E) :
    MemLp (fun q => ∑ j, a j q • v j) 2 μ := by
  exact memLp_finsetSum _ fun j _ => (ha j).smul (memLp_top_const (v j))

omit [CompleteSpace E] in
private theorem vectorSum_norm_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (a : ι → A → ℂ) (ha : ∀ j, MemLp (a j) 2 μ)
    (hGram : ∀ j k, (∫ q, conj (a j q) * a k q ∂μ) = if j = k then 1 else 0)
    (v : ι → E) : (∫ q, ‖∑ j, a j q • v j‖ ^ 2 ∂μ) = ∑ j, ‖v j‖ ^ 2 := by
  let h := vectorSum_memLp a ha v
  rw [← norm_toLp_sq h, ← norm_keyed_sum_sq a ha hGram v]
  congr 2
  apply Lp.ext
  filter_upwards [h.coeFn_toLp, Lp.coeFn_finsetSum Finset.univ (fun j => keyed (ha j) (v j)),
    ae_all_iff.mpr (fun j => keyed_ae (ha j) (v j))] with q h₁ h₂ h₃
  rw [h₁, h₂, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (h₃ j).symm

private theorem keyIntegral_vectorSum {a : ι → Wave} (ha : ∀ j, MemLp (a j) 2 positiveMeasure)
    {b : Wave} (hb : MemLp b 2 positiveMeasure) (v : ι → E) :
    keyIntegral b (fun η => ∑ j, a j η • v j) = ∑ j, waveGram b (a j) • v j := by
  have hi (j : ι) : Integrable (fun η => conj (b η) * a j η) positiveMeasure :=
    memLp_one_iff_integrable.mp ((conj_memLp hb).fun_mul (ha j))
  unfold keyIntegral
  simp_rw [Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ (fun j _ => (hi j).smul_const (v j))]
  simp only [integral_smul_const, waveGram]

end Hilbert

section Physical

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} (P : Opening B s)

private abbrev shapeMeasure : Measure (ℝ × Shape41) := volume.prod volume

private def liveShape (a : Fin 2) (e : PartnerFrame.Signs) (j : BinIndex P.packed)
    (q : ℝ × Shape41) : ℂ :=
  P.packed.pulse j.1 q.1 * P.polygonShapes.live a e j.1 j.2 q.2

private theorem liveShape_memLp (a : Fin 2) (e : PartnerFrame.Signs) (j : BinIndex P.packed) :
    MemLp (liveShape P a e j) 2 shapeMeasure := by
  have hp := (P.packed.middle j.1).1.1
  have hPulse : MemLp (P.packed.pulse j.1) 2 volume :=
    (hp.1 0).continuous.memLp_of_hasCompactSupport hp.2.1
  have hLive := P.polygonShapes.liveLaw a e j.1 j.2
  unfold liveShape
  simpa only [smul_eq_mul, mul_comm] using
    tensor_memLp hPulse (shape_memLp (hLive.1 0).continuous hLive.2.2.1)

private theorem liveShape_gram (a : Fin 2) (e : PartnerFrame.Signs) (j k : BinIndex P.packed) :
    (∫ q, conj (liveShape P a e j q) * liveShape P a e k q ∂shapeMeasure) =
      if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    have he (q : ℝ × Shape41) :
        conj (liveShape P a e j q) * liveShape P a e j q =
          ((‖P.packed.pulse j.1 q.1‖ ^ 2 * ‖P.polygonShapes.live a e j.1 j.2 q.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', liveShape, norm_mul, ← Complex.ofReal_pow, mul_pow]
    simp_rw [he]
    rw [integral_complex_ofReal]
    change ((∫ q : ℝ × Shape41,
      ‖P.packed.pulse j.1 q.1‖ ^ 2 * ‖P.polygonShapes.live a e j.1 j.2 q.2‖ ^ 2
      ∂(volume.prod volume) : ℝ) : ℂ) = 1
    rw [integral_prod_mul (fun ζ => ‖P.packed.pulse j.1 ζ‖ ^ 2)
      (fun y => ‖P.polygonShapes.live a e j.1 j.2 y‖ ^ 2), pulse_norm_sq_integral,
      (P.polygonShapes.liveLaw a e j.1 j.2).2.1]
    norm_num
  · rw [ite_eq_right h, ← integral_zero (α := ℝ × Shape41) (G := ℂ)]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by
      by_cases hj : P.polygonShapes.live a e j.1 j.2 q.2 = 0
      · simp [liveShape, hj]
      · have hk : P.polygonShapes.live a e k.1 k.2 q.2 = 0 := by
          by_contra! hk
          exact Set.disjoint_left.mp ((P.polygonShapes.liveLaw a e j.1 j.2).2.2.2.2 k.1 k.2 h)
            (subset_tsupport _ hj) (subset_tsupport _ hk)
        simp [liveShape, hk]

/-- The live placement of a radial key sum spends at most its input norm.
The same original bin and shape families are used on every resident row. -/
theorem live_norm_sq_le (a : Fin 2) (m k : ℕ) (e : PartnerFrame.Signs)
    (hk : ∀ j, MemLp (P.packed.key j) 2 positiveMeasure)
    (u : Fin P.packed.n → x.H.E) :
    (∫ q, ‖∑ j, keyShape P (.resident a m k) e j q.1 q.2 • u j‖ ^ 2 ∂shapeMeasure) ≤
      ∑ j, ‖u j‖ ^ 2 := by
  let h (j : BinIndex P.packed) := ((P.packed.columns j.1).2.1 j.2).1.restrict (Ioi (0 : ℝ))
  let f (η : ℝ) := ∑ j, P.packed.key j η • u j
  let v (j : BinIndex P.packed) := keyIntegral (P.packed.v j.1 j.2) f
  have hEq (q : ℝ × Shape41) :
      (∑ j, keyShape P (.resident a m k) e j q.1 q.2 • u j) =
        ∑ j, liveShape P a e j q • v j := by
    simp only [v, f, keyIntegral_vectorSum hk (h _), liveShape,
      keyShape, Shapes.liveWave, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      congr 1
      ring
  simp_rw [hEq]
  have hl : ∀ j k : BinIndex P.packed,
      (∫ q, conj (liveShape P a e j q) * liveShape P a e k q ∂shapeMeasure) =
        @ite ℂ (j = k) (Classical.propDecidable _) 1 0 := fun j k => by
    by_cases h : j = k <;> simp only [liveShape_gram, h, ite_true, ite_false]
  rw [vectorSum_norm_sq _ (liveShape_memLp P a e) hl]
  have hf : MemLp f 2 positiveMeasure := vectorSum_memLp _ hk _
  refine (PhysicalPackedRadialBudget.keyIntegral_sum_sq_le _
    h (fun j k => by by_cases h : j = k <;> simp only [bins_gram, h, ite_true, ite_false]) hf).trans_eq ?_
  rw [norm_toLp_sq hf]
  exact vectorSum_norm_sq _ hk (fun j l => by
    change waveGram (P.packed.key j) (P.packed.key l) = _
    by_cases h : j = l <;> simp only [P.packed.unit, h, ite_true, ite_false]) u

/-- The spent shape has its original terminal phase and retains the full
projected radial norm. The undated slot uses phase delay zero. -/
theorem spent_norm_sq (a : Fin 3) (date : Option ℕ) (e : PartnerFrame.Signs)
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume)
    (hpos : ∀ j, ∀ᵐ η ∂volume, η ∉ Ioi (0 : ℝ) → P.packed.key j η = 0)
    (u : Fin P.packed.n → x.H.E) :
    (∫ q, ‖∑ j, keyShape P (.departed a date) e j q.1 q.2 • u j‖ ^ 2 ∂shapeMeasure) =
      ∑ j, ‖u j‖ ^ 2 := by
  let S := P.polygonShapes.spent a e date
  let W (η : ℝ) := ∑ j, P.packed.key j η • u j
  have he (q : ℝ × Shape41) :
      ‖∑ j, keyShape P (.departed a date) e j q.1 q.2 • u j‖ ^ 2 =
        ‖W q.1‖ ^ 2 * ‖S q.2‖ ^ 2 := by
    have hsum :
        (∑ j, keyShape P (.departed a date) e j q.1 q.2 • u j) =
          (clockLeave P.d date q.1 * S q.2) • W q.1 := by
      simp only [W, keyShape, Finset.smul_sum, smul_smul, S]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_right_comm]
    rw [hsum, norm_smul, norm_mul, show ‖clockLeave P.d date q.1‖ = 1 from
      QG.Scalar.Barriers.norm_cis _, one_mul, mul_pow, mul_comm]
  simp_rw [he]
  change (∫ q : ℝ × Shape41, ‖W q.1‖ ^ 2 * ‖S q.2‖ ^ 2 ∂(volume.prod volume)) = _
  rw [integral_prod_mul (fun ζ => ‖W ζ‖ ^ 2) (fun y => ‖S y‖ ^ 2),
    show (∫ y, ‖S y‖ ^ 2) = 1 from
    (P.polygonShapes.spentLaw a e date).2.1, mul_one]
  apply vectorSum_norm_sq _ hk _ u
  intro j k
  have h : (∫ q, conj (P.packed.key j q) * P.packed.key k q) =
      waveGram (P.packed.key j) (P.packed.key k) := by
    rw [waveGram, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hpos j] with q hq
    by_cases hq' : q ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hq']
    · simp [hq hq', indicator_of_notMem hq']
  rw [h]
  by_cases h : j = k <;> simp only [P.packed.unit, h, ite_true, ite_false]

end Physical

end QG.Scalar.Microscopic.PhysicalPackedShapeBudget
