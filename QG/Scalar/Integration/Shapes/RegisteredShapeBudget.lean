import QG.Scalar.Integration.Shapes.RegisteredShapeWave
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedSignedBudget

/-! The forward signed shape synthesis is contractive on the original polygon measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.EmissionRadial (slotWave)
open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (keyIntegral)
open QG.Scalar.Microscopic.PhysicalPackedRadialBudget (keyIntegral_sum_sq_le)
open private positiveMeasure tensor_memLp shape_memLp
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private norm_toLp_sq from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedRadialBudget
open private BinIndex bins_gram shapeMeasure vectorSum_memLp vectorSum_norm_sq keyIntegral_vectorSum
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedShapeBudget
open private pulse_norm_sq_integral from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockInverseSelection
open private norm_sum_sq_of_orthogonal from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram
open private slotWave_memLp from QG.Scalar.Integration.Shapes.RegisteredShapeWave

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {μ : Measure Mat3}
  {shape : Shape41 → Order} {A : Chart s μ shape} {p : Packed s}

section SlotEstimates

variable (M : Shapes A p) (d : Mesh s)

private def liveShape (a : Fin 2) (e : PartnerFrame.Signs) (j : BinIndex p)
    (q : ℝ × Shape41) : ℂ :=
  p.pulse j.1 q.1 * M.live a e j.1 j.2 q.2

private theorem liveShape_memLp (a : Fin 2) (e : PartnerFrame.Signs) (j : BinIndex p) :
    MemLp (liveShape M a e j) 2 shapeMeasure := by
  have hp := (p.middle j.1).1.1
  have hPulse : MemLp (p.pulse j.1) 2 volume :=
    (hp.1 0).continuous.memLp_of_hasCompactSupport hp.2.1
  have hLive := M.liveLaw a e j.1 j.2
  unfold liveShape
  simpa only [smul_eq_mul, mul_comm] using
    tensor_memLp hPulse (shape_memLp (hLive.1 0).continuous hLive.2.2.1)

private theorem liveShape_gram (a : Fin 2) (e : PartnerFrame.Signs) (j k : BinIndex p) :
    (∫ q, conj (liveShape M a e j q) * liveShape M a e k q ∂shapeMeasure) =
      if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    have he (q : ℝ × Shape41) :
        conj (liveShape M a e j q) * liveShape M a e j q =
          ((‖p.pulse j.1 q.1‖ ^ 2 * ‖M.live a e j.1 j.2 q.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', liveShape, norm_mul, ← Complex.ofReal_pow, mul_pow]
    simp_rw [he]
    rw [integral_complex_ofReal]
    change ((∫ q : ℝ × Shape41,
      ‖p.pulse j.1 q.1‖ ^ 2 * ‖M.live a e j.1 j.2 q.2‖ ^ 2
      ∂(volume.prod volume) : ℝ) : ℂ) = 1
    rw [integral_prod_mul (fun ζ => ‖p.pulse j.1 ζ‖ ^ 2)
      (fun y => ‖M.live a e j.1 j.2 y‖ ^ 2), pulse_norm_sq_integral,
      (M.liveLaw a e j.1 j.2).2.1]
    norm_num
  · rw [ite_eq_right h, ← integral_zero (α := ℝ × Shape41) (G := ℂ)]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by
      by_cases hj : M.live a e j.1 j.2 q.2 = 0
      · simp [liveShape, hj]
      · have hk : M.live a e k.1 k.2 q.2 = 0 := by
          by_contra! hk
          exact Set.disjoint_left.mp ((M.liveLaw a e j.1 j.2).2.2.2.2 k.1 k.2 h)
            (subset_tsupport _ hj) (subset_tsupport _ hk)
        simp [liveShape, hk]

/-- The live placement of a radial key sum spends at most its input norm.
The same original bin and shape families are used on every resident row. -/
private theorem live_norm_sq_le (a : Fin 2) (m k : ℕ) (e : PartnerFrame.Signs)
    (hk : ∀ j, MemLp (p.key j) 2 positiveMeasure)
    (u : Fin p.n → x.H.E) :
    (∫ q, ‖∑ j, slotWave M d (.resident a m k) e j q.1 q.2 • u j‖ ^ 2 ∂shapeMeasure) ≤
      ∑ j, ‖u j‖ ^ 2 := by
  let h (j : BinIndex p) := ((p.columns j.1).2.1 j.2).1.restrict (Ioi (0 : ℝ))
  let f (η : ℝ) := ∑ j, p.key j η • u j
  let v (j : BinIndex p) := keyIntegral (p.v j.1 j.2) f
  have hEq (q : ℝ × Shape41) :
      (∑ j, slotWave M d (.resident a m k) e j q.1 q.2 • u j) =
        ∑ j, liveShape M a e j q • v j := by
    simp only [v, f, keyIntegral_vectorSum hk (h _), liveShape,
      slotWave, Shapes.liveWave, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      congr 1
      ring
  simp_rw [hEq]
  have hl : ∀ j k : BinIndex p,
      (∫ q, conj (liveShape M a e j q) * liveShape M a e k q ∂shapeMeasure) =
        @ite ℂ (j = k) (Classical.propDecidable _) 1 0 := fun j k => by
    by_cases h : j = k <;> simp only [liveShape_gram, h, ite_true, ite_false]
  rw [vectorSum_norm_sq _ (liveShape_memLp M a e) hl]
  have hf : MemLp f 2 positiveMeasure := vectorSum_memLp _ hk _
  refine (keyIntegral_sum_sq_le _
    h (fun j k => by by_cases h : j = k <;> simp only [bins_gram, h, ite_true, ite_false]) hf).trans_eq ?_
  rw [norm_toLp_sq hf]
  exact vectorSum_norm_sq _ hk (fun j l => by
    change waveGram (p.key j) (p.key l) = _
    by_cases h : j = l <;> simp only [p.unit, h, ite_true, ite_false]) u

/-- The spent shape has its original terminal phase and retains the full
projected radial norm. The undated slot uses phase delay zero. -/
private theorem spent_norm_sq (a : Fin 3) (date : Option ℕ) (e : PartnerFrame.Signs)
    (hk : ∀ j, MemLp (p.key j) 2 volume)
    (hpos : ∀ j, ∀ᵐ η ∂volume, η ∉ Ioi (0 : ℝ) → p.key j η = 0)
    (u : Fin p.n → x.H.E) :
    (∫ q, ‖∑ j, slotWave M d (.departed a date) e j q.1 q.2 • u j‖ ^ 2 ∂shapeMeasure) =
      ∑ j, ‖u j‖ ^ 2 := by
  let S := M.spent a e date
  let W (η : ℝ) := ∑ j, p.key j η • u j
  have he (q : ℝ × Shape41) :
      ‖∑ j, slotWave M d (.departed a date) e j q.1 q.2 • u j‖ ^ 2 =
        ‖W q.1‖ ^ 2 * ‖S q.2‖ ^ 2 := by
    have hsum :
        (∑ j, slotWave M d (.departed a date) e j q.1 q.2 • u j) =
          (clockLeave d date q.1 * S q.2) • W q.1 := by
      simp only [W, slotWave, Finset.smul_sum, smul_smul, S]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_right_comm]
    rw [hsum, norm_smul, norm_mul, show ‖clockLeave d date q.1‖ = 1 from
      QG.Scalar.Barriers.norm_cis _, one_mul, mul_pow, mul_comm]
  simp_rw [he]
  change (∫ q : ℝ × Shape41, ‖W q.1‖ ^ 2 * ‖S q.2‖ ^ 2 ∂(volume.prod volume)) = _
  rw [integral_prod_mul (fun ζ => ‖W ζ‖ ^ 2) (fun y => ‖S y‖ ^ 2),
    show (∫ y, ‖S y‖ ^ 2) = 1 from
    (M.spentLaw a e date).2.1, mul_one]
  apply vectorSum_norm_sq _ hk _ u
  intro j k
  have h : (∫ q, conj (p.key j q) * p.key k q) =
      waveGram (p.key j) (p.key k) := by
    rw [waveGram, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hpos j] with q hq
    by_cases hq' : q ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hq']
    · simp [hq hq', indicator_of_notMem hq']
  rw [h]
  by_cases h : j = k <;> simp only [p.unit, h, ite_true, ite_false]

private theorem slotWave_eq_zero_of_sign_ne (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin p.n) (ζ : ℝ) (y : Shape41) (h : A.signs y ≠ e) :
    slotWave M d z e j ζ y = 0 := by
  cases z with
  | resident a n l =>
    simp only [slotWave, Shapes.liveWave]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro i _
    have hz : M.live a e k i y = 0 := by
      by_contra! hn
      exact h (((M.liveLaw a e k i).2.2.2.1 y (subset_tsupport _ hn)).2.1)
    rw [hz, mul_zero]
  | departed a date =>
    have hz : M.spent a e date y = 0 := by
      by_contra! hn
      exact h (((M.spentLaw a e date).2.2.2 y (subset_tsupport _ hn)).2.1)
    simp only [slotWave, hz, mul_zero]

end SlotEstimates

/-- For a single slot, the four forward sign channels spend at most
their total coefficient norm on the original Haar and Cartesian measure. -/
theorem slotWave_sum_norm_sq_le (x : Realized c) [IsProbabilityMeasure μ]
    (M : Shapes A p) (d : Mesh s) (z : Slot)
    (hk : ∀ j, MemLp (p.key j) 2 volume)
    (hpos : ∀ j, ∀ᵐ η ∂volume, η ∉ Ioi (0 : ℝ) → p.key j η = 0)
    (F : PartnerFrame.Signs → Fin p.n → Lp x.H.E 2 (μ.prod (volume : Measure Space3)))
    (U : Lp x.H.E 2 (polygonMeasure μ))
    (hU : ∀ᵐ y ∂polygonMeasure μ,
      U y = ∑ e, ∑ j, slotWave M d z e j y.2.2.1 y.2.2.2 • F e j (y.1, y.2.1)) :
    ‖U‖ ^ 2 ≤ ∑ e, ∑ j, ‖F e j‖ ^ 2 := by
  let ν := μ.prod (volume : Measure Space3)
  let ρ : (Mat3 × Space3) × (ℝ × Shape41) ≃ᵐ QG.Scalar.Microscopic.PhysicalPolygonRead.Base :=
    MeasurableEquiv.prodAssoc
  have hρ : MeasurePreserving ρ (ν.prod shapeMeasure) (polygonMeasure μ) :=
    measurePreserving_prodAssoc μ (volume : Measure Space3) shapeMeasure
  let V (e : PartnerFrame.Signs) (q : (Mat3 × Space3) × (ℝ × Shape41)) :=
    ∑ j, slotWave M d z e j q.2.1 q.2.2 • F e j q.1
  have hV (e : PartnerFrame.Signs) : MemLp (V e) 2 (ν.prod shapeMeasure) :=
    memLp_finsetSum _ fun j _ => tensor_memLp (Lp.memLp (F e j))
      (slotWave_memLp M d z e j (hk j))
  have hOrth (q : (Mat3 × Space3) × (ℝ × Shape41)) :
      ‖∑ e, V e q‖ ^ 2 = ∑ e, ‖V e q‖ ^ 2 := by
    have hZero (e : PartnerFrame.Signs) (hne : A.signs q.2.2 ≠ e) :
        V e q = 0 := Finset.sum_eq_zero fun j _ => by
      rw [slotWave_eq_zero_of_sign_ne M d z e j _ _ hne, zero_smul]
    apply norm_sum_sq_of_orthogonal
    intro e e' hne
    by_cases h : A.signs q.2.2 = e
    · rw [hZero e' (h ▸ hne), inner_zero_right]
    · rw [hZero e h, inner_zero_left]
  have hPart (e : PartnerFrame.Signs) (q : Mat3 × Space3) :
      (∫ y, ‖V e (q, y)‖ ^ 2 ∂shapeMeasure) ≤ ∑ j, ‖F e j q‖ ^ 2 := by
    cases z with
    | resident a m k =>
        exact live_norm_sq_le M d a m k e (fun j => (hk j).restrict _) (fun j => F e j q)
    | departed a date =>
        exact (spent_norm_sq M d a date e hk hpos (fun j => F e j q)).le
  have hRows : ∀ᵐ q ∂ν.prod shapeMeasure, U (ρ q) = ∑ e, V e q :=
    hρ.quasiMeasurePreserving.ae hU
  calc
    ‖U‖ ^ 2 = ∫ y, ‖U y‖ ^ 2 ∂polygonMeasure μ := by
      simpa only [Lp.toLp_coeFn] using norm_toLp_sq (Lp.memLp U)
    _ = ∫ q, ∑ e, ‖V e q‖ ^ 2 ∂ν.prod shapeMeasure := by
      rw [← hρ.integral_comp' (fun y => ‖U y‖ ^ 2)]
      apply integral_congr_ae
      exact hRows.mono fun q hq => by
        change ‖U (ρ q)‖ ^ 2 = _
        rw [hq, hOrth]
    _ = ∑ e, ∫ q, ∫ y, ‖V e (q, y)‖ ^ 2 ∂shapeMeasure ∂ν := by
      rw [integral_finsetSum _ (fun e _ => (hV e).integrable_norm_pow (by decide))]
      exact Finset.sum_congr rfl fun e _ => integral_prod _ ((hV e).integrable_norm_pow (by decide))
    _ ≤ ∑ e, ∫ q, ∑ j, ‖F e j q‖ ^ 2 ∂ν := by
      apply Finset.sum_le_sum
      intro e _
      exact integral_mono_ae ((hV e).integrable_norm_pow (by decide)).integral_prod_left
        (integrable_finsetSum _ fun j _ => (Lp.memLp (F e j)).integrable_norm_pow (by decide))
        (Eventually.of_forall (hPart e))
    _ = ∑ e, ∑ j, ‖F e j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_finsetSum _ (fun j _ => (Lp.memLp (F e j)).integrable_norm_pow (by decide))]
      exact Finset.sum_congr rfl fun j _ => by
        simpa only [Lp.toLp_coeFn] using (norm_toLp_sq (Lp.memLp (F e j))).symm

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
