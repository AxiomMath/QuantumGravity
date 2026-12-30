import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCauchy
import QG.Scalar.Fields.Peierls.WaitLegendreMomentum
import QG.Scalar.Fields.Slices.WaitSourceTrace

/-! The harmonic first jet for ADM density data on a spatial slice. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Geometry QG.Canonical
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM

open private matSmooth_det matSmooth_inv shift_differentiableAt affineCauchyExtension
  affineCauchyExtension_contDiff affineCauchyExtension_at affineCauchyExtension_time
  affineCauchyExtension_space from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCauchy

open private shiftLowerRate metricRate lapseRate shiftRate assembledMetricRate rawMetricRate
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricCauchyRates

/-- The spatial rates are derivatives of the prescribed configuration. -/
structure DensityCauchySpatialRates (H : Space3 → DensityValues) (D : Space3 → DensityRates)
    (φ : Function3) : Prop where
  metric (x : Space3) (k i j : Axis) :
    (D x).metricGrad k i j = partialD (fun y => (H y).metric i j) k x
  lapse (x : Space3) (k : Axis) :
    (D x).lapseGrad k = partialD (fun y => (H y).lapseCorrection) k x
  shift (x : Space3) (k j : Axis) :
    (D x).shiftGrad k j = partialD (fun y => (H y).shift j) k x
  scalar (x : Space3) (k : Axis) :
    (D x).scalarGrad k = partialD φ k x

/-- The assembled metric of the datum. -/
def densityCauchyMetric (H : DensityValues) : Tensor :=
  assemble H.metric (1 + H.lapseCorrection) H.shift

/-- Wave completion of the compatible canonical metric rates. -/
def densityCauchyMetricJet (c : Constants) (H : DensityValues) (D : DensityRates) :
    Index → Tensor :=
  harmonicCauchyJet (densityCauchyMetric H)⁻¹ (rawMetricCauchyJet c H D)

/-- Scalar gradient obtained by inverting the canonical momentum. -/
def densityCauchyScalarJet (H : DensityValues) (D : DensityRates) : Index → ℝ :=
  Fin.cases ((1 + H.lapseCorrection) * D.scalarMomentum / Real.sqrt H.metric.det +
    ∑ j, H.shift j * D.scalarGrad j) D.scalarGrad

/-- Complete first-jet readout at the entrance. -/
structure HasDensityCauchyJet (c : Constants) (H : Space3 → DensityValues)
    (D : Space3 → DensityRates) (φ : Function3) (τ : ℝ) (Z : Development) : Prop where
  metric (x : Space3) : Z.1 (τ, x) = densityCauchyMetric (H x)
  scalar (x : Space3) : Z.2 (τ, x) = φ x
  metricRate (x : Space3) (k : Index) :
    Gauge.matrixD Z.1 k (τ, x) = densityCauchyMetricJet c (H x) (D x) k
  scalarRate (x : Space3) (k : Index) :
    d4 Z.2 k (τ, x) = densityCauchyScalarJet (H x) (D x) k

theorem HasDensityCauchyJet.jetEq {c : Constants} {H D φ τ T Z F}
    (hZ : HasDensityCauchyJet c H D φ τ Z) (hF : HasDensityCauchyJet c H D φ T F)
    (x : Space3) : CarrierCauchyJetEq Z F (τ, x) (T, x) :=
  ⟨(hZ.metric x).trans (hF.metric x).symm, (hZ.scalar x).trans (hF.scalar x).symm,
    fun k => (hZ.metricRate x k).trans (hF.metricRate x k).symm,
    fun k => (hZ.scalarRate x k).trans (hF.scalarRate x k).symm⟩

private theorem rawMetricCauchyJet_space_of_density (c : Constants)
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (hRates : DensityCauchySpatialRates H D φ) (x : Space3)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => (H y).metric i j) x)
    (hL : DifferentiableAt ℝ (fun y => (H y).lapseCorrection) x)
    (hV : ∀ j, DifferentiableAt ℝ (fun y => (H y).shift j) x) (k : Axis) :
    rawMetricCauchyJet c (H x) (D x) k.succ = matD (fun y => densityCauchyMetric (H y)) k x := by
  let h (y : Space3) := (H y).metric
  let N (y : Space3) := 1 + (H y).lapseCorrection
  let V (j : Axis) (y : Space3) := (H y).shift j
  let b (i : Axis) : Function3 := fun y => ∑ j, h y i j * V j y
  have hN : DifferentiableAt ℝ N x := hL.const_add 1
  have hb (i : Axis) : DifferentiableAt ℝ (b i) x :=
    DifferentiableAt.fun_sum fun j _ => (hh i j).mul (hV j)
  have hDb (i : Axis) : partialD (b i) k x = shiftLowerRate (H x) k i (D x).entry := by
    change partialD (fun y => ∑ j, h y i j * V j y) k x = _
    rw [partialD_sum Finset.univ (f := fun j y => h y i j * V j y)
      (fun j _ => (hh i j).mul (hV j))]
    simp only [shiftLowerRate, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, shiftRate, LinearMap.proj_apply, DensityRates.entry, hRates.shift]
    exact Finset.sum_congr rfl fun j _ => by
      rw [partialD_mul (hh i j) (hV j)]
      change _ = (H x).shift j * (D x).metricGrad k i j +
        (H x).metric i j * partialD (fun y => (H y).shift j) k x
      rw [hRates.metric]
      exact add_comm _ _
  have hDN : partialD N k x = (D x).lapseGrad k := by
    rw [hRates.lapse]
    simp only [N, partialD, fderiv_const_add]
  have h00 : partialD (fun y => -N y ^ 2 + ∑ i, b i y * V i y) k x =
      ((-2 * N x) • lapseRate k +
        ∑ i, (V i x • shiftLowerRate (H x) k i + b i x • shiftRate k i)) (D x).entry := by
    have hprod (i : Axis) := (hb i).mul (hV i)
    have hsum : DifferentiableAt ℝ (fun y => ∑ i, b i y * V i y) x :=
      DifferentiableAt.fun_sum fun i _ => hprod i
    have hadd : partialD (fun y => -N y ^ 2 + ∑ i, b i y * V i y) k x =
        partialD (fun y => -(N y ^ 2)) k x + partialD (fun y => ∑ i, b i y * V i y) k x := by
      have hleft : DifferentiableAt ℝ (fun y => -(N y ^ 2)) x := (hN.pow 2).neg
      simp [partialD, fderiv_fun_add hleft hsum]
    have hpow : partialD (fun y => -(N y ^ 2)) k x = -2 * N x * partialD N k x := by
      rw [show (fun y => -(N y ^ 2)) = fun y => (-1 : ℝ) * (N y * N y) by
        funext y; ring, partialD_scale]
      change -1 * partialD (fun y => N y * N y) k x = _
      rw [partialD_mul hN hN (f := N) (g := N)]
      ring
    rw [hadd, hpow, hDN, partialD_sum Finset.univ (f := fun i y => b i y * V i y) (fun i _ => hprod i)]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      lapseRate, shiftRate, LinearMap.proj_apply, DensityRates.entry]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [partialD_mul (hb i) (hV i) (f := b i) (g := V i), hDb i, hRates.shift]
      exact add_comm _ _
  ext i j
  symm
  exact Fin.cases (Fin.cases h00 (fun j => hDb j) j)
    (fun i => Fin.cases (hDb i) (fun j => (hRates.metric x k i j).symm) j) i

private theorem densityCauchyMetric_smooth {n : ℕ} {H : Space3 → DensityValues}
    (hH : ∀ x, DensityValuesSmoothAt H n x) :
    MatSmooth n (fun x => densityCauchyMetric (H x)) := by
  have hh : MatSmooth n (fun x => (H x).metric) :=
    fun i j => contDiff_iff_contDiffAt.mpr fun x => (hH x).metric i j
  have hN : ContDiff ℝ n (fun x => 1 + (H x).lapseCorrection) :=
    contDiff_const.add (contDiff_iff_contDiffAt.mpr fun x => (hH x).lapse)
  have hV (j : Axis) : ContDiff ℝ n (fun x => (H x).shift j) :=
    contDiff_iff_contDiffAt.mpr fun x => (hH x).shift j
  have hb (i : Axis) : ContDiff ℝ n (fun x => ∑ j, (H x).metric i j * (H x).shift j) :=
    ContDiff.sum fun j _ => (hh i j).mul (hV j)
  intro i j
  exact Fin.cases
    (Fin.cases ((hN.pow 2).neg.add (ContDiff.sum fun k _ => (hb k).mul (hV k))) hb j)
    (fun i => Fin.cases (hb i) (hh i) j) i

private theorem densityCauchyVelocity_smooth {n : ℕ} (c : Constants)
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (hn : 1 ≤ n) (hH : ∀ x, DensityValuesSmoothAt H (n+1 : ℕ) x)
    (hD : ∀ x, DensityRatesSmoothAt D n x) (hRates : DensityCauchySpatialRates H D φ)
    (hm : ∀ x, (H x).metric.PosDef ∧ 0 < 1 + (H x).lapseCorrection) :
    MatSmooth n (fun x => densityCauchyMetricJet c (H x) (D x) 0) ∧
      ContDiff ℝ n (fun x => densityCauchyScalarJet (H x) (D x) 0) := by
  have hHn (x : Space3) : DensityValuesSmoothAt H n x := by
    have hle : (n : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
    exact ⟨fun i j => ((hH x).metric i j).of_le hle,
      (hH x).lapse.of_le hle, fun i => ((hH x).shift i).of_le hle⟩
  have hG := densityCauchyMetric_smooth hH
  have hGn := hG.of_le (Nat.le_succ n)
  have hGsym x : (densityCauchyMetric (H x)).IsSymm :=
    ADM.assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hm x).1.1)
  have hB := matSmooth_inv hGn (fun x => by
    rw [densityCauchyMetric, ADM.det_assemble _ _ _ (isHermitian_iff_isSymm.mp (hm x).1.1)]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hm x).2.ne')) (hm x).1.det_pos.ne')
  have hh : MatSmooth n (fun x => (H x).metric) := fun i j => hGn i.succ j.succ
  have hN : ContDiff ℝ n (fun x => 1 + (H x).lapseCorrection) :=
    contDiff_const.add (contDiff_iff_contDiffAt.mpr fun x => (hHn x).lapse)
  have hV (i : Axis) : ContDiff ℝ n (fun x => (H x).shift i) :=
    contDiff_iff_contDiffAt.mpr fun x => (hHn x).shift i
  have hP (i j : Axis) : ContDiff ℝ n (fun x => (D x).momentum i j) :=
    contDiff_iff_contDiffAt.mpr fun x => (hD x).momentum i j
  have hVolume := (matSmooth_det hh).sqrt (fun x => (hm x).1.det_pos.ne')
  have hv (x : Space3) : Real.sqrt (H x).metric.det ≠ 0 :=
    (Real.sqrt_pos.mpr (hm x).1.det_pos).ne'
  have hDot : ContDiff ℝ n (fun x => dot3 (H x).metric (D x).momentum) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hh i j).mul (hP i j)
  have hK (i j : Axis) : ContDiff ℝ n (fun x => ADM.canonicalSecondForm c.gamma
      (H x).metric (D x).momentum i j) :=
    (contDiff_const.div hVolume hv).mul
      (((hh.mul hP).mul hh i j).sub ((hDot.div_const 2).mul (hh i j)))
  have hU (i j : Axis) : ContDiff ℝ n (fun x => 2 * (1 + (H x).lapseCorrection) *
      ADM.canonicalSecondForm c.gamma (H x).metric (D x).momentum i j +
        metricLieOfRates (H x) (D x) i j) := by
    simp only [metricLieOfRates, Matrix.of_apply]
    exact ((contDiff_const.mul hN).mul (hK i j)).add (ContDiff.sum fun k _ =>
      (((hV k).mul (contDiff_iff_contDiffAt.mpr fun x => (hD x).metric k i j)).add
        ((hh k j).mul (contDiff_iff_contDiffAt.mpr fun x => (hD x).shift i k))).add
        ((hh i k).mul (contDiff_iff_contDiffAt.mpr fun x => (hD x).shift j k)))
  have hJ (k : Index) : MatSmooth n (fun x => rawMetricCauchyJet c (H x) (D x) k) := by
    intro i j
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [rawMetricCauchyJet_time, Matrix.of_apply]
      exact Fin.cases contDiff_const (fun i => Fin.cases contDiff_const (hU i) j) i
    · have hle : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
      have he (x : Space3) := rawMetricCauchyJet_space_of_density c hRates x
        (fun i j => ((hHn x).metric i j |>.of_le hle).differentiableAt one_ne_zero)
        (((hHn x).lapse.of_le hle).differentiableAt one_ne_zero)
        (fun j => (((hHn x).shift j).of_le hle).differentiableAt one_ne_zero) k
      rw [funext fun x => congrArg (fun M : Tensor => M i j) (he x)]
      exact hG.diff k i j
  refine ⟨harmonicCauchyJet_matSmooth hB hJ (fun x => ?_) 0, ?_⟩
  · rw [densityCauchyMetric, inverse_assemble_time_time _ _ _ (hm x).1 (hm x).2]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ (hm x).2.ne')
  · have hπ : ContDiff ℝ n (fun x => (D x).scalarMomentum) :=
      contDiff_iff_contDiffAt.mpr fun x => (hD x).scalarMomentum
    exact ((hN.mul hπ).div hVolume hv).add (ContDiff.sum fun i _ =>
      (hV i).mul (contDiff_iff_contDiffAt.mpr fun x => (hD x).scalarGrad i))

/-- Realize the given ADM density jet on the whole slice at any chosen date.
The extension is used only for its prescribed first jet. -/
theorem exists_density_harmonicCauchyExtension {n : ℕ} (hn : 1 ≤ n) (c : Constants)
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3} (τ : ℝ)
    (hH : ∀ x, DensityValuesSmoothAt H (n+1 : ℕ) x)
    (hD : ∀ x, DensityRatesSmoothAt D n x) (hφ : ContDiff ℝ n φ)
    (hRates : DensityCauchySpatialRates H D φ)
    (hm : ∀ x, (H x).metric.PosDef ∧ 0 < 1 + (H x).lapseCorrection)
    (hP : ∀ x, (D x).momentum.IsSymm) :
    ∃ Z : Development, HasDensityCauchyJet c H D φ τ Z ∧
      (∀ x, waveGauge Z.1 (τ, x)) ∧ (∀ p, (Z.1 p).IsSymm) ∧
      (∀ i j, ContDiff ℝ n (fun p => Z.1 p i j)) ∧ ContDiff ℝ n Z.2 := by
  let g (x : Space3) := densityCauchyMetric (H x)
  let J (x : Space3) := densityCauchyMetricJet c (H x) (D x)
  let ψ (x : Space3) := densityCauchyScalarJet (H x) (D x) 0
  let Z : Development :=
    (fun p => Matrix.of fun i j => affineCauchyExtension τ (fun x => g x i j) (fun x => J x 0 i j) p,
      affineCauchyExtension τ φ ψ)
  have hG := (densityCauchyMetric_smooth hH).of_le (Nat.le_succ n)
  obtain ⟨hJ, hψ⟩ := densityCauchyVelocity_smooth c hn hH hD hRates hm
  have hle : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hle' : (1 : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast hn.trans (Nat.le_succ n)
  have hSpace (x : Space3) (k : Axis) : rawMetricCauchyJet c (H x) (D x) k.succ = matD g k x :=
    rawMetricCauchyJet_space_of_density c hRates x
      (fun i j => (((hH x).metric i j).of_le hle').differentiableAt one_ne_zero)
      (((hH x).lapse.of_le hle').differentiableAt one_ne_zero)
      (fun j => (((hH x).shift j).of_le hle').differentiableAt one_ne_zero) k
  have hGsym (x : Space3) : (g x).IsSymm :=
    ADM.assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hm x).1.1)
  have hRawSym (x : Space3) (k : Index) : (rawMetricCauchyJet c (H x) (D x) k).IsSymm := by
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [rawMetricCauchyJet_time]
      apply Matrix.IsSymm.ext
      intro i j
      refine Fin.cases (Fin.cases rfl (fun _ => rfl) j)
        (fun i => Fin.cases rfl (fun j => ?_) j) i
      have hh (x : Space3) := isHermitian_iff_isSymm.mp (hm x).1.1
      have hProduct : ((H x).metric * (D x).momentum * (H x).metric).IsSymm := by
        rw [Matrix.IsSymm, transpose_mul, transpose_mul, (hh x).eq, (hP x).eq, Matrix.mul_assoc]
      have hK : (ADM.canonicalSecondForm c.gamma (H x).metric (D x).momentum).IsSymm :=
        (hProduct.sub ((hh x).smul _)).smul _
      have he : (fun y => (H y).metric j i) = fun y => (H y).metric i j :=
        funext fun y => (hh y).apply i j
      simp only [Matrix.of_apply, Fin.cases_succ, hK.apply i j, metricLieOfRates,
        hRates.metric, he]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by
        rw [(hh x).apply l j, (hh x).apply i l, add_right_comm]
    · rw [hSpace x k]
      apply Matrix.IsSymm.ext
      intro i j
      have he : (fun y => g y j i) = fun y => g y i j :=
        funext fun y => (hGsym y).apply i j
      simp only [matD_apply, he]
  have hSymm (p : ScalarModel.Four) : (Z.1 p).IsSymm :=
    (hGsym p.2).add ((harmonicCauchyJet_symm _ _ (hRawSym p.2) 0).smul (p.1 - τ))
  have hJet : HasDensityCauchyJet c H D φ τ Z := by
    constructor
    · intro x
      ext i j
      exact affineCauchyExtension_at τ (fun y => g y i j) (fun y => J y 0 i j) x
    · exact affineCauchyExtension_at τ φ ψ
    · intro x k
      ext i j
      refine Fin.cases ?_ (fun k => ?_) k
      · exact affineCauchyExtension_time τ (hG.of_le hn i j) (hJ.of_le hn i j) x
      · rw [densityCauchyMetricJet, harmonicCauchyJet_spatial, hSpace x k]
        exact affineCauchyExtension_space τ (hG.of_le hn i j) (hJ.of_le hn i j) x k
    · intro x k
      refine Fin.cases ?_ (fun k => ?_) k
      · exact affineCauchyExtension_time τ (hφ.of_le hle) (hψ.of_le hle) x
      · exact (affineCauchyExtension_space τ (hφ.of_le hle) (hψ.of_le hle) x k).trans
          (hRates.scalar x k).symm
  refine ⟨Z, hJet, ?_, hSymm, fun i j => affineCauchyExtension_contDiff τ (hG i j) (hJ i j),
    affineCauchyExtension_contDiff τ hφ hψ⟩
  intro x
  have hinv : IsUnit (Z.1 (τ,x)).det := by
    rw [hJet.metric, densityCauchyMetric, ADM.det_assemble _ _ _
      (isHermitian_iff_isSymm.mp (hm x).1.1)]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hm x).2.ne')) (hm x).1.det_pos.ne')
  have hSource (i : Index) : Gauge.harmonicSource Z.1 i (τ,x) = 0 := by
    change cauchyHarmonicSource (Z.1 (τ,x))⁻¹ (fun k => Gauge.matrixD Z.1 k (τ,x)) i = 0
    simp only [hJet.metric, hJet.metricRate, densityCauchyMetricJet]
    apply harmonicCauchyJet_source_zero _ (hGsym x).inv
    change (densityCauchyMetric (H x))⁻¹ 0 0 ≠ 0
    rw [densityCauchyMetric, inverse_assemble_time_time _ _ _ (hm x).1 (hm x).2]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ (hm x).2.ne')
  let Γ (i : Index) := Gauge.contractedConnection Z.1 i (τ,x)
  have hmul : Z.1 (τ,x) *ᵥ Γ = 0 := by
    funext i
    exact (Gauge.harmonicSource_eq_lowered hinv (Eventually.of_forall hSymm) i).symm.trans (hSource i)
  have hzero := congrArg (fun v => (Z.1 (τ,x))⁻¹ *ᵥ v) hmul
  rw [mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec, mulVec_zero] at hzero
  exact fun i => congrFun hzero i

open private matrix_inv_contDiffAt_one from QG.Scalar.Fields.Slices.WaitSourceTrace

/-- Any differentiable realization has the actual canonical ADM readouts. -/
theorem HasDensityCauchyJet.offerDensity {c : Constants} {H D φ τ Z}
    (hZ : HasDensityCauchyJet c H D φ τ Z)
    (hg : ∀ x i j, ContDiffAt ℝ 1 (fun p => Z.1 p i j) (τ,x))
    (hRates : DensityCauchySpatialRates H D φ)
    (hm : ∀ x, (H x).metric.PosDef ∧ 0 < 1 + (H x).lapseCorrection)
    (x : Space3) :
    offerDensityValues Z (τ,x) = H x ∧ offerDensityRates c Z (τ,x) = D x := by
  let p : ScalarModel.Four := (τ,x)
  have hBlock (y : Space3) : spatialBlock (Z.1 (τ,y)) = (H y).metric := by
    rw [hZ.metric, densityCauchyMetric, Energy.spatialBlock_assemble]
  have hLapse (y : Space3) : lapseOf (Z.1 (τ,y)) = 1 + (H y).lapseCorrection := by
    rw [hZ.metric, densityCauchyMetric, Energy.lapseOf_assemble _ _ _ (hm y).1 (hm y).2]
  have hShift (y : Space3) : shiftOf (Z.1 (τ,y)) = (H y).shift := by
    rw [hZ.metric, densityCauchyMetric, Energy.shiftOf_assemble _ _ _ (hm y).1]
  have hDet : IsUnit (Z.1 p).det := by
    change IsUnit (Z.1 (τ,x)).det
    rw [hZ.metric, densityCauchyMetric, ADM.det_assemble _ _ _
      (isHermitian_iff_isSymm.mp (hm x).1.1)]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hm x).2.ne')) (hm x).1.det_pos.ne')
  have hInv₀ : (Z.1 p)⁻¹ 0 0 ≠ 0 := by
    change (Z.1 (τ,x))⁻¹ 0 0 ≠ 0
    rw [hZ.metric, densityCauchyMetric, inverse_assemble_time_time _ _ _ (hm x).1 (hm x).2]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ (hm x).2.ne')
  have hInv := matrix_inv_contDiffAt_one ((contDiffAt_metric_iff).mpr (hg x)) hDet
  have hLapseDiff : DifferentiableAt ℝ (fun q => lapseOf (Z.1 q)) p := by
    have hi := (contDiffAt_metric_iff.mp hInv) 0 0
    exact (((hi.inv hInv₀).neg).sqrt (neg_ne_zero.mpr (inv_ne_zero hInv₀))).differentiableAt one_ne_zero
  have hMetricD (k i j : Axis) :
      d4 (fun q => Z.1 q i.succ j.succ) k.succ (τ,x) = (D x).metricGrad k i j := by
    rw [ADM.d4_space ((hg x i.succ j.succ).differentiableAt one_ne_zero) k, hRates.metric]
    exact congrArg (fun f => partialD f k x)
      (funext fun y => congrArg (fun h : Mat3 => h i j) (hBlock y))
  have hLapseD (k : Axis) :
      d4 (fun q => lapseOf (Z.1 q)) k.succ (τ,x) = (D x).lapseGrad k := by
    rw [ADM.d4_space hLapseDiff k, funext hLapse, hRates.lapse]
    simp only [partialD, fderiv_const_add]
  have hShiftD (k j : Axis) :
      d4 (fun q => shiftOf (Z.1 q) j) k.succ (τ,x) = (D x).shiftGrad k j := by
    rw [ADM.d4_space (shift_differentiableAt
      (fun a b => (hg x a b).differentiableAt one_ne_zero) (by rw [hBlock]; exact (hm x).1) j) k, hRates.shift]
    exact congrArg (fun f => partialD f k x)
      (funext fun y => congrFun (hShift y) j)
  have hK : Kslice Z.1 (τ,x) = canonicalSecondForm c.gamma (H x).metric (D x).momentum := by
    ext i j
    have ht := congrArg (fun M : Tensor => M i.succ j.succ) (hZ.metricRate x 0)
    simp only [Gauge.matrixD_apply, densityCauchyMetricJet, harmonicCauchyJet_spatialVelocity,
      rawMetricCauchyJet_time, Matrix.of_apply, Fin.cases_succ] at ht
    simp only [Kslice, Matrix.of_apply, hBlock, hLapse, hShift, hMetricD, hShiftD, ht,
      metricLieOfRates, add_sub_cancel_right]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (hm x).2.ne')
  have hMomentum : densitized c Z.1 (τ,x) = (D x).momentum := by
    unfold densitized
    rw [hBlock, hK]
    have hh := isHermitian_iff_isSymm.mp (hm x).1.1
    simp only [dot3_trace, hh.inv.eq]
    exact legendreMomentum_canonicalSecondForm _ _ _ (gamma_pos c).ne' (hm x).1
  have hScalar : scalarPi Z (τ,x) = (D x).scalarMomentum := by
    simp only [scalarPi, hBlock, hLapse, hShift, hZ.scalarRate, densityCauchyScalarJet,
      Fin.cases_zero, Fin.cases_succ, add_sub_cancel_right]
    field_simp [(hm x).2.ne', (Real.sqrt_pos.mpr (hm x).1.det_pos).ne']
  constructor
  · cases he : H x
    simp [offerDensityValues, hBlock, hLapse, hShift, he]
  · cases he : D x
    simp only [offerDensityRates, hMetricD, hMomentum, hScalar, hZ.scalarRate,
      densityCauchyScalarJet, Fin.cases_succ, hLapseD, hShiftD, he]

end QG.Scalar.Geometry.AuxiliaryPrice
