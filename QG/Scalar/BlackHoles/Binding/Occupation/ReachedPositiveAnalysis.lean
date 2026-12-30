import QG.Canonical.BlackHoles.ReachedInverse
import QG.Witness.Apparatus
import QG.Witness.MatrixEntries
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The positive late Hilbert analysis of the reached ordinary field. -/

noncomputable section

namespace QG.Scalar.Binding.ReachedDyadSupport

open Filter MeasureTheory QG.ScalarModel QG.Canonical.ReleasedColumn
open scoped Classical ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

variable {H : Hilbert}

private abbrev L2 := Lp H.E 2 (volume : Measure Space3)

/-- The Hilbert-valued Fourier extension agrees with the Bochner transform
on integrable square-integrable functions. -/
private theorem fourier_ae (u : L2 (H := H)) (hu : Integrable (⇑u)) :
    ((𝓕 u : L2 (H := H)) : Space3 → H.E) =ᵐ[volume]
      𝓕 (⇑u : Space3 → H.E) := by
  have hcont : Continuous (𝓕 (⇑u : Space3 → H.E)) := by
    have he : (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr hu).toLp :
        Space3 → H.E) = 𝓕 (⇑u : Space3 → H.E) :=
      Real.fourierTransform_toLp _
    rw [← he]
    exact BoundedContinuousFunction.continuous _
  symm
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num))
  intro g hg hgc
  let G := (hgc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  change (∫ x, G x • 𝓕 (⇑u : Space3 → H.E) x) = ∫ x, G x • (𝓕 u) x
  have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
    ext x y
    exact real_inner_comm x y
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Space3) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner G.integrable hu
  rw [hflip] at hswap
  have hdist := congrArg (fun T : TemperedDistribution Space3 H.E => T G)
    (Lp.fourier_toTemperedDistribution_eq u)
  have ht : (∫ x, 𝓕 (⇑G : Space3 → ℂ) x • u x) = ∫ x, G x • (𝓕 u) x := by
    simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.fourier_coe] using hdist
  exact hswap.symm.trans ht

private def momentumScale : ℝ := (2 * Real.pi)⁻¹

private def momentumNormalization : ℝ := (2 * Real.pi) ^ (-3/2 : ℝ)

private theorem momentumScale_ne : momentumScale ≠ 0 := by
  unfold momentumScale
  exact inv_ne_zero (by positivity)

private theorem momentumNormalization_ne : momentumNormalization ≠ 0 := by
  unfold momentumNormalization
  positivity

private theorem momentum_formula (f : Space3 → H.E) (p : Space3) :
    momentumFourier (H := H) f p = momentumNormalization • (𝓕 f) (momentumScale • p) := by
  rw [momentumFourier, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro X
  have hphase : -2 * Real.pi * ⟪X, momentumScale • p⟫_ℝ = -⟪X,p⟫_ℝ := by
    rw [real_inner_smul_right, ← mul_assoc, show -2 * Real.pi * momentumScale = -1 by
      unfold momentumScale
      field_simp, neg_one_mul]
  simp only [hphase, cis, mul_comm Complex.I]

private def cropped (f : Space3 → H.E) (n : ℕ) (X : Space3) : H.E :=
  if ‖X‖ ≤ n then f X else 0

private theorem cropped_memLp {f : Space3 → H.E} (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (cropped f n) 2 volume :=
  hf.indicator (measurableSet_le continuous_norm.measurable measurable_const).nullMeasurableSet

private theorem cropped_integrable {f : Space3 → H.E} (hf : MemLp f 2 volume) (n : ℕ) :
    Integrable (cropped f n) := by
  let E := Metric.closedBall (0 : Space3) n
  let _ : IsFiniteMeasure ((volume : Measure Space3).restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have h : IntegrableOn f E := (hf.restrict E).integrable (by norm_num)
  have he : E.indicator f = cropped f n := by
    funext p
    simp only [Set.indicator_apply, E, Metric.mem_closedBall, dist_zero_right, cropped]
  rw [← he]
  exact h.integrable_indicator measurableSet_closedBall

private theorem cropped_tendsto {f : Space3 → H.E} (hf : MemLp f 2 volume) :
    Tendsto (fun n => (cropped_memLp hf n).toLp _) atTop (𝓝 (hf.toLp f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  let D (n : ℕ) (p : Space3) := ‖cropped f n p - f p‖ ^ 2
  have hI : Integrable (fun p => ‖f p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hlim : Tendsto (fun n => ∫ p, D n p) atTop (𝓝 (0 : ℝ)) := by
    rw [← integral_zero]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖f p‖ ^ 2) ?_ hI ?_ ?_
    · intro n
      exact ((cropped_memLp hf n).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow _
    · intro n
      exact ae_of_all _ fun p => by
        by_cases h : ‖p‖ ≤ (n : ℝ) <;> simp [D, cropped, h]
    · exact ae_of_all _ fun p => by
        obtain ⟨m, hm⟩ := exists_nat_ge ‖p‖
        apply tendsto_const_nhds.congr'
        exact (eventually_ge_atTop m).mono fun n hn => by
          have h : ‖p‖ ≤ (n : ℝ) := hm.trans (by exact_mod_cast hn)
          simp [D, cropped, h]
  have hroot := (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp hlim
  have hroot' : Tendsto (fun n => (∫ p, D n p) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using hroot
  refine hroot'.congr fun n => ?_
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  change _ = lpNorm (cropped f n - f) 2 volume
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    ((cropped_memLp hf n).sub hf).aestronglyMeasurable]
  simp only [D, ENNReal.toReal_ofNat, Real.rpow_ofNat, Pi.sub_apply]

private theorem cropped_fourier_ae {f : Space3 → H.E} (hf : MemLp f 2 volume) (n : ℕ) :
    momentumFourier (H := H) (cropped f n) =ᵐ[volume] fun p =>
      momentumNormalization • (𝓕 ((cropped_memLp hf n).toLp _) : L2 (H := H))
        (momentumScale • p) := by
  let u := (cropped_memLp hf n).toLp (cropped f n)
  have hu := (cropped_integrable hf n).congr (cropped_memLp hf n).coeFn_toLp.symm
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    momentumScale_ne).ae (fourier_ae u hu)] with p hp
  rw [momentum_formula, hp, Real.fourier_congr_ae (cropped_memLp hf n).coeFn_toLp]

private theorem crop_fourier_unique {f : Space3 → H.E} (hf : MemLp f 2 volume)
    {s : ℕ → ℕ} (hs : StrictMono s)
    (hz : ∀ᵐ p : Space3 ∂volume,
      Tendsto (fun n => momentumFourier (H := H) (cropped f (s n)) p) atTop (𝓝 0)) :
    f =ᵐ[volume] 0 := by
  let U := Lp.fourierTransformₗᵢ Space3 H.E
  let g := hf.toLp f
  have hLp : Tendsto (fun n => U ((cropped_memLp hf (s n)).toLp _)) atTop (𝓝 (U g)) :=
    (U.continuous.tendsto g).comp ((cropped_tendsto hf).comp hs.tendsto_atTop)
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hU : ∀ᵐ p : Space3 ∂volume, U g (momentumScale • p) = 0 := by
    filter_upwards [hz, ae_all_iff.mpr (fun n : ℕ => cropped_fourier_ae hf (s (k n))),
      (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) momentumScale_ne).ae hae]
      with p hp heq ht
    have hcomp := hp.comp hk.tendsto_atTop
    have hlim := ((continuous_const_smul momentumNormalization).tendsto
      (U g (momentumScale • p))).comp ht
    have hz' : momentumNormalization • U g (momentumScale • p) = 0 := by
      refine tendsto_nhds_unique hlim ?_
      exact hcomp.congr (fun n => heq n)
    exact (smul_eq_zero.mp hz').resolve_left momentumNormalization_ne
  have hUzero : U g = 0 := by
    apply Lp.ext
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero momentumScale_ne)).ae hU, Lp.coeFn_zero H.E 2 (volume : Measure Space3)]
      with p hp hzero
    rw [smul_smul, mul_inv_cancel₀ momentumScale_ne, one_smul] at hp
    exact hp.trans hzero.symm
  have hg : g = 0 := U.injective (hUzero.trans (map_zero U).symm)
  refine hf.coeFn_toLp.symm.trans ?_
  change (⇑g : Space3 → H.E) =ᵐ[volume] 0
  rw [hg]
  exact Lp.coeFn_zero H.E 2 (volume : Measure Space3)

local instance (K : Hilbert) : MeasurableSpace K.E := borel _
local instance (K : Hilbert) : BorelSpace K.E := ⟨rfl⟩

private theorem ae_memLp_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {g : X × Y → H.E} (hg : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => g (x,y)) 2 ν := by
  let M (x : X) := ∫⁻ y : Y, ‖g (x,y)‖ₑ ^ (2 : ℝ) ∂ν
  have he : (∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) ∂μ.prod ν) = eLpNorm g 2 (μ.prod ν) ^ (2 : ℝ) :=
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg.aestronglyMeasurable).symm
  have hm : AEMeasurable M μ :=
    (hg.aestronglyMeasurable.aemeasurable.enorm.pow_const _).lintegral_prod_right'
  have hmfin : (∫⁻ x, M x ∂μ) ≠ (∞ : ℝ≥0∞) := by
    rw [← lintegral_prod _ (hg.aestronglyMeasurable.aemeasurable.enorm.pow_const _), he]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg.ne
  filter_upwards [hg.aestronglyMeasurable.prodMk_left, ae_lt_top' hm hmfin] with x hx hfin
  change eLpNorm (fun y => g (x,y)) 2 ν < (∞ : ℝ≥0∞)
  have hh := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hx
  change eLpNorm (fun y => g (x,y)) 2 ν ^ (2 : ℝ) = M x at hh
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.top_rpow_of_pos (by norm_num)] at hh
  exact hfin.ne hh.symm

/-- The stated momentum support forces support in the same dyad before
the centre Fourier transform. This holds for any label measure, with
Lebesgue measures on the age and centre variables. -/
theorem completed_support {c : Constants} {x : Realized c} (μ : Measure QG.ScalarModel.BH.Front.Fine)
    (j : ℕ) (u : Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))))
    (hu : completedMomentum μ j u) :
    ∀ᵐ p : ReleaseIndex ∂μ.prod volume, p.1.1.1 ≠ j → u p = 0 := by
  obtain ⟨g, _, hsupport, hlim⟩ := hu
  obtain ⟨s, hs, hseq⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    hlim).exists_seq_tendsto_ae
  have hv := Lp.memLp u
  let W := hv.aestronglyMeasurable.mk (⇑u)
  have hw : ∀ᵐ p : ReleaseIndex ∂μ.prod volume, u p = W p := hv.aestronglyMeasurable.ae_eq_mk
  have hmeas : MeasurableSet {p : ReleaseIndex | p.1.1.1 ≠ j → W p = 0} := by
    have hdyad : MeasurableSet {p : ReleaseIndex | p.1.1.1 = j} :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)) (measurableSet_singleton j)
    have hz : MeasurableSet {p : ReleaseIndex | W p = 0} :=
      measurableSet_eq_fun hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const
    convert hdyad.union hz using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hW : ∀ᵐ p : ReleaseIndex ∂μ.prod volume, p.1.1.1 ≠ j → W p = 0 := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    filter_upwards [ae_memLp_section hv, Measure.ae_ae_of_ae_prod hsupport,
      Measure.ae_ae_of_ae_prod hseq, Measure.ae_ae_of_ae_prod hw] with q hq hg ht hWq
    change ∀ᵐ p : ℝ × Space3 ∂(volume : Measure ℝ).prod (volume : Measure Space3),
      q.1.1 ≠ j → W (q,p) = 0
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × Space3 =>
      q.1.1 ≠ j → W (q,p) = 0) (measurable_prodMk_left hmeas)).mpr
    filter_upwards [ae_memLp_section hq, Measure.ae_ae_of_ae_prod hg,
      Measure.ae_ae_of_ae_prod ht, Measure.ae_ae_of_ae_prod hWq] with t ht2 hgt htt hWt
    by_cases hqj : q.1.1 ≠ j
    · have hzero : ∀ᵐ p : Space3 ∂volume,
          Tendsto (fun n => momentumFourier (H := x.H) (cropped (fun Y => u (q,t,Y)) (s n)) p)
            atTop (𝓝 0) := by
        filter_upwards [hgt, htt] with p hp hp'
        have hp0 : g (q,t,p) = 0 := by
          by_contra hn
          exact hqj (hp hn).1
        rwa [hp0] at hp'
      filter_upwards [crop_fourier_unique ht2 hs hzero, hWt] with p hp hWp _
      exact hWp.symm.trans hp
    · exact ae_of_all _ fun _ h => (hqj h).elim
  filter_upwards [hW, hw] with p hp hWp hj
  exact hWp.trans (hp hj)


end QG.Scalar.Binding.ReachedDyadSupport

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analyse analysed bandProject blockVector)
open scoped Classical ComplexConjugate InnerProductSpace ENNReal
open QG.Canonical.ReachedInverse QG.Canonical.IncidentCalibration
open QG.Canonical.IncidentCalibration.TerminalDecoder

namespace QG.Scalar.Binding.ReachedPositiveAnalysis

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} (a : QG.Canonical.BH.Inputs B) (R : ℝ)

private def cut (j : ℕ) : Op (B.clock.H j) :=
  (B.clock.join j).right.pull (B.clock.line.X.P (Set.Ioi (3 * Δ B.clock.s j)))

private theorem leftMul {H K L : Hilbert} (S : Split H K L) (P Q : Op H) :
    S.left.pull (P * Q) = S.left.pull P * S.left.pull Q := by
  apply onTotal (QG.Witness.pairTotal S)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, Split.first]

private theorem cutProject (j : ℕ) : IsStarProjection (cut (B := B) j) := by
  let A := B.clock.line.X
  let I := Set.Ioi (3 * Δ B.clock.s j)
  have hi : MeasurableSet I := measurableSet_Ioi
  have hp : A.P I * A.P I = A.P I := by rw [← A.inter I I hi hi, Set.inter_self]
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · show cut (B := B) j * cut (B := B) j = cut (B := B) j
    apply onTotal (QG.Witness.pairTotal (B.clock.join j))
    rintro ⟨u, v⟩
    simp only [cut, mul_apply_eq_comp, Split.second]
    exact congrArg ((B.clock.join j).pair u) (DFunLike.congr_fun hp v)
  · change ((B.clock.join j).right.pull (A.P I)).adjoint = _
    rw [← QG.Witness.pullAdjoint, (A.symm I hi).adjoint_eq]
    rfl

private theorem positiveStoreNorm (j : ℕ) (hj : B.clock.s.floor ≤ j)
    (v : (B.clock.H j).E) :
    ‖(a.released.completed j hj).positive true v‖ ^ 2 +
      ‖(a.released.completed j hj).store v‖ ^ 2 = ‖v‖ ^ 2 := by
  let K := B.clockEntry.reversal j hj
  let C := a.released.completed j hj
  let N := K.negativeJoined
  let A := QG.Canonical.ClockEntry.originalJoined B.clock j + K.positiveJoined
  have hNself : N.adjoint = N := by
    unfold N QG.Canonical.ClockEntry.Reversal.negativeJoined
    rw [← QG.Witness.pullAdjoint, K.negativeProjection.1.adjoint_eq]
  have hNid : N * N = N := by
    unfold N QG.Canonical.ClockEntry.Reversal.negativeJoined
    rw [← leftMul, K.negativeProjection.2]
  have hAN : A + N = 1 := K.joinedSum
  have hA : A = 1 - N := eq_sub_of_add_eq hAN
  have hord : ⟪A v, N v⟫_ℂ = 0 := by
    have hh : N (A v) = 0 := by
      rw [hA, sub_apply, one_apply_eq_self, map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hNid v).symm
    rw [← N.adjoint_inner_left, hNself, hh, inner_zero_left]
  have hvec : A v + N v = v := by
    simpa only [A, add_apply, one_apply_eq_self] using DFunLike.congr_fun hAN v
  change ‖C.coefficient v‖ ^ 2 + ‖C.store v‖ ^ 2 = _
  rw [C.norm, C.unusedNorm]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hord
  rw [hvec] at h
  simpa only [pow_two] using h.symm

private def band (R : ℝ) : Finset ℕ :=
  (Finset.range (⌈4 * R⌉₊ + 1)).filter fun j => active R j ∧ B.clock.s.floor ≤ j

private theorem mem_band {j : ℕ} :
    j ∈ band (B := B) R ↔ active R j ∧ B.clock.s.floor ≤ j := by
  rw [band, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  have hr : (j : ℝ) ≤ r j := by
    unfold r
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := j)))
  have hb := le_trans (hr.trans hj.1.2) (Nat.le_ceil (4 * R))
  exact Nat.lt_succ_of_le (by exact_mod_cast hb)

private def row (j : ℕ) (v : x.H.E) : x.H.E :=
  (f.regular.trans f.particle) (B.clock.put j (lateBlock B j v))

private theorem latePart_eq (v : x.H.E) :
    latePart B R v = ∑ j ∈ band (B := B) R, row (B := B) j v := by
  unfold latePart
  rw [tsum_eq_sum (s := band (B := B) R)]
  · exact Finset.sum_congr rfl fun j hj => ite_eq_left ((mem_band R).mp hj)
  · intro j hj
    exact ite_eq_right (fun h => hj ((mem_band R).mpr h))

private theorem row_inner_self (j : ℕ) (v : x.H.E) :
    ⟪row (B := B) j v, v⟫_ℂ = ⟪row (B := B) j v, row (B := B) j v⟫_ℂ := by
  let U := f.regular.trans f.particle
  let W := B.clock.put j
  let P := cut (B := B) j
  let b := blockVector B.clock j v
  have hP : P (P b) = P b :=
    DFunLike.congr_fun (cutProject (B := B) j).isIdempotentElem.eq b
  have hAdj : P.adjoint = P := (cutProject (B := B) j).isSelfAdjoint.adjoint_eq
  change ⟪U (W (P b)), v⟫_ℂ = ⟪U (W (P b)), U (W (P b))⟫_ℂ
  calc
    _ = ⟪W (P b), U.symm v⟫_ℂ := by
      conv_lhs => rw [← U.apply_symm_apply v, U.inner_map_map]
    _ = ⟪P b, b⟫_ℂ := (W.toContinuousLinearMap.adjoint_inner_right _ _).symm
    _ = ⟪P b, P b⟫_ℂ := by rw [← P.adjoint_inner_left, hAdj, hP]
    _ = _ := by rw [U.inner_map_map, W.inner_map_map]

private theorem row_inner_ne {i j : ℕ} (h : i ≠ j) (v : x.H.E) :
    ⟪row (B := B) i v, row (B := B) j v⟫_ℂ = 0 := by
  unfold row
  rw [LinearIsometryEquiv.inner_map_map]
  exact B.clock.separate i j h _ _

private theorem row_sum_inner (s : Finset ℕ) (v : x.H.E) :
    ⟪∑ i ∈ s, row (B := B) i v, ∑ i ∈ s, row (B := B) i v⟫_ℂ =
      ∑ j ∈ s, ⟪row (B := B) j v, row (B := B) j v⟫_ℂ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_sum]
  exact Finset.sum_eq_single_of_mem j hj fun i _ h => row_inner_ne h.symm v

private theorem row_split (v : x.H.E) :
    ‖v‖ ^ 2 = (∑ j ∈ band (B := B) R, ‖lateBlock B j v‖ ^ 2) +
      ‖v - latePart B R v‖ ^ 2 := by
  let s := band (B := B) R
  let y := ∑ j ∈ s, row (B := B) j v
  have hy : latePart B R v = y := latePart_eq R v
  have ho : ⟪y, v - y⟫_ℂ = 0 := by
    rw [inner_sub_right, show ⟪y, y⟫_ℂ = _ from row_sum_inner s v]
    change (⟪∑ j ∈ s, row (B := B) j v, v⟫_ℂ -
      ∑ j ∈ s, ⟪row (B := B) j v, row (B := B) j v⟫_ℂ) = 0
    rw [sum_inner, Finset.sum_congr rfl (fun j _ => row_inner_self j v), sub_self]
  have hnorm : ‖y‖ ^ 2 = ∑ j ∈ s, ‖lateBlock B j v‖ ^ 2 := by
    have he := congrArg Complex.re (row_sum_inner (B := B) s v)
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq] at he
    rw [Complex.re_sum] at he
    change ‖y‖ ^ 2 = _
    rw [he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, row,
      LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
  rw [hy, ← hnorm]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (v - y) ho
  rw [add_comm y (v - y), sub_add_cancel] at he
  simpa only [pow_two] using he

abbrev ReleaseIndex := QG.Canonical.ReleasedColumn.ReleaseIndex

def dyad (j : ℕ) : Set ReleaseIndex := {p | p.1.1.1 = j}

private theorem measurable_dyad (j : ℕ) : MeasurableSet (dyad j) :=
  (measurable_fst.comp (measurable_fst.comp measurable_fst)) (measurableSet_singleton j)

private theorem cut_commutes_left (j : ℕ) (A : Op x.H) :
    Commute (cut (B := B) j) ((B.clock.join j).left.pull A) := by
  apply onTotal (QG.Witness.pairTotal (B.clock.join j))
  rintro ⟨u, v⟩
  simp only [cut, mul_apply_eq_comp, Split.first, Split.second]

private theorem cut_line (j : ℕ) {v : (B.clock.H j).E} {y : ℝ → x.H.E}
    (hy : LineFibre B.clock j v y) :
    LineFibre B.clock j (cut (B := B) j v) ((Set.Ioi (3 * Δ B.clock.s j)).indicator y) := by
  let E := Set.Ioi (3 * Δ B.clock.s j)
  let P := cut (B := B) j
  have hE : MeasurableSet E := measurableSet_Ioi
  refine ⟨hy.1.indicator hE.nullMeasurableSet, ?_⟩
  intro u b
  change ⟪(B.clock.join j).pair u b, P v⟫_ℂ = _
  rw [← P.adjoint_inner_left, (cutProject (B := B) j).isSelfAdjoint.adjoint_eq]
  change ⟪(B.clock.join j).right.pull (B.clock.line.X.P E) ((B.clock.join j).pair u b), v⟫_ℂ = _
  rw [Split.second, hy.2]
  apply integral_congr_ae
  filter_upwards [B.clock.line.position E hE b] with t ht
  rw [ht]
  change conj (E.indicator (B.clock.line.Y b) t) * ⟪u, y t⟫_ℂ =
    conj (B.clock.line.Y b t) * ⟪u, E.indicator y t⟫_ℂ
  by_cases hm : t ∈ E <;> simp [hm]

private theorem dropTime_ae (μ : Measure Front.Fine) {P : Front.Fine × Space3 → Prop}
    (h : ∀ᵐ q ∂μ.prod volume, P q) :
    ∀ᵐ p : ReleaseIndex ∂μ.prod volume, P (p.1, p.2.2) := by
  obtain ⟨N, hN, hm, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have havoid : ∀ᵐ q ∂μ.prod (volume : Measure Space3), q ∉ N := by
    apply ae_iff.mpr
    convert hnull using 2
    ext q
    simp
  have hpre : MeasurableSet {p : ReleaseIndex | (p.1, p.2.2) ∉ N} :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hm.compl
  have havoid' : ∀ᵐ p : ReleaseIndex ∂μ.prod volume, (p.1, p.2.2) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hpre).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod havoid] with q hq
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Space3))).ae hq
  exact havoid'.mono (fun _ hmem => not_not.mp fun hp => hmem (hN hp))

/-- The ordinary released branch intertwines the clock-position projection
with the actual delay cut under its native product measure. -/
theorem original_cut (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : (B.clock.H j).E) :
    (a.released.completed j hj).coefficient
        (QG.Canonical.ClockEntry.originalJoined B.clock j (cut (B := B) j v))
      =ᵐ[sectionMeasure a (r j)] fun p =>
        if p.2.1 ∈ aboveDelay B.clock.s j then
          (a.released.completed j hj).coefficient
            (QG.Canonical.ClockEntry.originalJoined B.clock j v) p else 0 := by
  let C := a.released.completed j hj
  let O := QG.Canonical.ClockEntry.originalJoined B.clock j
  have hc : O (cut (B := B) j v) = cut (B := B) j (O v) :=
    (DFunLike.congr_fun (cut_commutes_left (B := B) j
      (bandProject B.clock.data j)).eq v).symm
  obtain ⟨y, hy⟩ := C.line (O v)
  have hcut : LineFibre B.clock j (O (cut (B := B) j v))
      ((Set.Ioi (3 * Δ B.clock.s j)).indicator y) := hc ▸ cut_line j hy
  filter_upwards [C.original v y hy, C.original (cut (B := B) j v) _ hcut] with p hp hq
  rw [hq, hp]
  by_cases hd : p.2.1 ∈ aboveDelay B.clock.s j
  · have hm : clockSpeed B.clock.s j * p.2.1 ∈ Set.Ioi (3 * Δ B.clock.s j) := hd
    simp [hd, analysed, Set.indicator_of_mem hm]
  · have hm : clockSpeed B.clock.s j * p.2.1 ∉ Set.Ioi (3 * Δ B.clock.s j) := hd
    by_cases hdj : p.1.1.1 = j <;>
      simp [hd, hdj, analysed, Set.indicator_of_notMem hm]

/-- The added positive branch has the same actual delay cut. -/
theorem added_cut (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : (B.clock.H j).E) :
    (a.released.completed j hj).coefficient
        ((B.clockEntry.reversal j hj).positiveJoined (cut (B := B) j v))
      =ᵐ[sectionMeasure a (r j)] fun p =>
        if p.2.1 ∈ aboveDelay B.clock.s j then
          (a.released.completed j hj).coefficient
            ((B.clockEntry.reversal j hj).positiveJoined v) p else 0 := by
  let C := a.released.completed j hj
  let K := B.clockEntry.reversal j hj
  have hc : K.positiveJoined (cut (B := B) j v) = cut (B := B) j (K.positiveJoined v) :=
    (DFunLike.congr_fun (cut_commutes_left (B := B) j K.positive).eq v).symm
  obtain ⟨y, hy⟩ := C.line (K.positiveJoined v)
  have hcut : LineFibre B.clock j (K.positiveJoined (cut (B := B) j v))
      ((Set.Ioi (3 * Δ B.clock.s j)).indicator y) := hc ▸ cut_line j hy
  have hz : ∀ᵐ q ∂(a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3),
      C.added (0 : x.H.E) q = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero x.H.E 2 _
  filter_upwards [C.addedLine v y hy, C.addedLine (cut (B := B) j v) _ hcut,
    dropTime_ae _ hz] with p hp hq hzero
  rw [hq, hp]
  by_cases hd : p.2.1 ∈ aboveDelay B.clock.s j
  · have hm : clockSpeed B.clock.s j * p.2.1 ∈ Set.Ioi (3 * Δ B.clock.s j) := hd
    simp [hd, Set.indicator_of_mem hm]
  · have hm : clockSpeed B.clock.s j * p.2.1 ∉ Set.Ioi (3 * Δ B.clock.s j) := hd
    rw [ite_eq_right hd]
    change Real.sqrt (clockSpeed B.clock.s j) •
      C.added (forward 1 (-p.2.1) (r j) •
        (Set.Ioi (3 * Δ B.clock.s j)).indicator y (clockSpeed B.clock.s j * p.2.1))
        (p.1, p.2.2) = 0
    simp only [Set.indicator_of_notMem hm, smul_zero, hzero]

private theorem coefficient_branches (j : ℕ) (hj : B.clock.s.floor ≤ j)
    (v : (B.clock.H j).E) :
    (a.released.completed j hj).coefficient v =
      (a.released.completed j hj).coefficient (QG.Canonical.ClockEntry.originalJoined B.clock j v) +
      (a.released.completed j hj).coefficient ((B.clockEntry.reversal j hj).positiveJoined v) := by
  let K := B.clockEntry.reversal j hj
  let C := a.released.completed j hj
  let O := QG.Canonical.ClockEntry.originalJoined B.clock j
  let A := O + K.positiveJoined
  let N := K.negativeJoined
  have hAN : A + N = 1 := K.joinedSum
  have hNid : N * N = N := by
    unfold N QG.Canonical.ClockEntry.Reversal.negativeJoined
    rw [← leftMul, K.negativeProjection.2]
  have hzero : A (N v) = 0 := by
    rw [show A = 1 - N from eq_sub_of_add_eq hAN, sub_apply, one_apply_eq_self]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hNid v).symm
  have hC : C.coefficient (N v) = 0 := by
    apply norm_eq_zero.mp
    rw [C.norm, show (QG.Canonical.ClockEntry.originalJoined B.clock j + K.positiveJoined) (N v) =
      0 from hzero, norm_zero]
  have hv : (O v + K.positiveJoined v) + N v = v := by
    simpa only [A, add_apply, one_apply_eq_self] using DFunLike.congr_fun hAN v
  conv_lhs => rw [← hv, map_add, map_add, hC, add_zero]

private theorem coefficient_branches_ae (j : ℕ) (hj : B.clock.s.floor ≤ j)
    (v : (B.clock.H j).E) :
    (a.released.completed j hj).coefficient v =ᵐ[sectionMeasure a (r j)] fun p =>
      (a.released.completed j hj).coefficient (QG.Canonical.ClockEntry.originalJoined B.clock j v) p +
      (a.released.completed j hj).coefficient ((B.clockEntry.reversal j hj).positiveJoined v) p :=
  (coefficient_branches a j hj v).symm ▸ Lp.coeFn_add _ _

/-- The complete positive read converts the projection on the installed
clock line into its delay cutoff, on the native released measure. -/
theorem positive_cut (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : (B.clock.H j).E) :
    (a.released.completed j hj).positive true (cut (B := B) j v)
      =ᵐ[sectionMeasure a (r j)] fun p =>
        if p.2.1 ∈ aboveDelay B.clock.s j then
          (a.released.completed j hj).positive true v p else 0 := by
  filter_upwards [coefficient_branches_ae a j hj (cut (B := B) j v),
    coefficient_branches_ae a j hj v, original_cut a j hj v, added_cut a j hj v]
    with p hc hv ho ha
  simp only [QG.Canonical.ReleasedColumn.CompletedInput.positive, ite_true]
  rw [hc, hv, ho, ha]
  split <;> simp

/-- The native released charts agree with the common-radius chart on
each active dyad. The coefficient identity records support and the
positive time-cut action. -/
structure ReleasedSections where
  measure : ∀ j, active R j → B.clock.s.floor ≤ j →
    (sectionMeasure a R).restrict (dyad j) = (sectionMeasure a (r j)).restrict (dyad j)
  positive : ∀ j, active R j → ∀ (hj : B.clock.s.floor ≤ j) (v : (B.clock.H j).E),
    (a.released.completed j hj).positive true (cut (B := B) j v)
      =ᵐ[sectionMeasure a (r j)] (dyad j).indicator (fun p =>
        if p.2.1 ∈ aboveDelay B.clock.s j then (a.released.completed j hj).positive true v p else 0)

/-- The incident calibration identifies the native and common-radius
label measures. The canonical completed momentum range supplies native
dyad support before the centre Fourier transform. -/
theorem ReleasedSections.ofCommonMeasure
    (S : QG.Canonical.IncidentCalibration.OnInputs a) : ReleasedSections a R where
  measure j _ _ := by
    change ((a.released.placement R).labelMeasure.prod volume).restrict (dyad j) =
      ((a.released.placement (r j)).labelMeasure.prod volume).restrict (dyad j)
    rw [S.commonMeasure R j]
  positive j _ hj v := by
    let C := a.released.completed j hj
    have hm : QG.Canonical.ReleasedColumn.completedMomentum
        (a.released.placement (r j)).labelMeasure j (C.coefficient v) := by
      have h := Set.mem_range_self (f := C.coefficient) v
      rw [C.full] at h
      exact h
    have hs := ReachedDyadSupport.completed_support
      (a.released.placement (r j)).labelMeasure j (C.coefficient v) hm
    filter_upwards [positive_cut a j hj v, hs] with p hcut hp
    by_cases hd : p ∈ dyad j
    · rwa [Set.indicator_of_mem hd]
    · rw [Set.indicator_of_notMem hd, hcut]
      have hzero : (a.released.completed j hj).positive true v p = 0 := hp hd
      rw [hzero, ite_self]

variable (D : ReleasedSections a R)

private abbrev Band := ↥(band (B := B) R)

private theorem band_active (j : Band (B := B) R) : active R j.val :=
  ((mem_band R).mp j.property).1

private theorem band_floor (j : Band (B := B) R) : B.clock.s.floor ≤ j.val :=
  ((mem_band R).mp j.property).2

private def native (j : Band (B := B) R) (v : (B.clock.H j.val).E) :
    Lp x.H.E 2 (sectionMeasure a (r j.val)) :=
  (a.released.completed j.val (band_floor R j)).positive true (cut (B := B) j.val v)

include D in
private theorem onRow_mem (j : Band (B := B) R) (v : (B.clock.H j.val).E) :
    MemLp ((dyad j.val).indicator (native a R j v)) 2 (sectionMeasure a R) := by
  rw [memLp_indicator_iff_restrict (measurable_dyad j.val).nullMeasurableSet,
    D.measure j.val (band_active R j) (band_floor R j)]
  exact (Lp.memLp _).mono_measure Measure.restrict_le_self

private def measured (j : Band (B := B) R) (v : (B.clock.H j.val).E) :
    Lp x.H.E 2 (sectionMeasure a R) :=
  (onRow_mem a R D j v).toLp _

private theorem measured_coe (j : Band (B := B) R) (v : (B.clock.H j.val).E) :
    measured a R D j v =ᵐ[sectionMeasure a R] (dyad j.val).indicator (native a R j v) :=
  (onRow_mem a R D j v).coeFn_toLp

include D in
private theorem native_diagonal (j : Band (B := B) R) (v : (B.clock.H j.val).E) :
    (dyad j.val).indicator (native a R j v) =ᵐ[sectionMeasure a (r j.val)] native a R j v := by
  filter_upwards [D.positive j.val (band_active R j) (band_floor R j) v] with p hp
  change native a R j v p = _ at hp
  by_cases hm : p ∈ dyad j.val
  · exact Set.indicator_of_mem hm _
  · rw [Set.indicator_of_notMem hm, hp, Set.indicator_of_notMem hm]

private theorem measured_norm (j : Band (B := B) R) (v : (B.clock.H j.val).E) :
    ‖measured a R D j v‖ = ‖native a R j v‖ := by
  rw [measured, Lp.norm_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurable_dyad j.val).nullMeasurableSet,
    D.measure j.val (band_active R j) (band_floor R j),
    ← eLpNorm_indicator_eq_eLpNorm_restrict (measurable_dyad j.val).nullMeasurableSet,
    eLpNorm_congr_ae (native_diagonal a R D j v), Lp.norm_def]

include D in
private theorem diagonal_congr (j : Band (B := B) R) {g h : ReleaseIndex → x.H.E}
    (he : g =ᵐ[sectionMeasure a (r j.val)] h) :
    (dyad j.val).indicator g =ᵐ[sectionMeasure a R] (dyad j.val).indicator h := by
  apply (ae_eq_restrict_iff_indicator_ae_eq (measurable_dyad j.val)).mp
  rw [D.measure j.val (band_active R j) (band_floor R j)]
  exact ae_mono Measure.restrict_le_self he

private def nativeLinear (j : Band (B := B) R) :
    (B.clock.H j.val).E →L[ℂ] Lp x.H.E 2 (sectionMeasure a (r j.val)) :=
  (a.released.completed j.val (band_floor R j)).coefficient.comp (cut (B := B) j.val)

private def measuredLinear (j : Band (B := B) R) :
    (B.clock.H j.val).E →ₗ[ℂ] Lp x.H.E 2 (sectionMeasure a R) where
  toFun := measured a R D j
  map_add' u v := by
    have hn : native a R j (u + v) = native a R j u + native a R j v :=
      map_add (nativeLinear a R j) u v
    have he : native a R j (u + v) =ᵐ[sectionMeasure a (r j.val)]
        (fun p => native a R j u p + native a R j v p) :=
      hn.symm ▸ Lp.coeFn_add _ _
    apply Lp.ext
    filter_upwards [measured_coe a R D j (u + v), measured_coe a R D j u,
      measured_coe a R D j v, Lp.coeFn_add (measured a R D j u) (measured a R D j v),
      diagonal_congr a R D j he] with p h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5]
    by_cases hp : p ∈ dyad j.val <;> simp [hp]
  map_smul' k v := by
    have hn : native a R j (k • v) = k • native a R j v :=
      map_smul (nativeLinear a R j) k v
    have he : native a R j (k • v) =ᵐ[sectionMeasure a (r j.val)]
        (fun p => k • native a R j v p) :=
      hn.symm ▸ Lp.coeFn_smul k _
    apply Lp.ext
    filter_upwards [measured_coe a R D j (k • v), measured_coe a R D j v,
      Lp.coeFn_smul k (measured a R D j v), diagonal_congr a R D j he] with p h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h3, Pi.smul_apply, h2, h4]
    by_cases hp : p ∈ dyad j.val <;> simp [hp]

private def blockInput (j : ℕ) : x.H.E →L[ℂ] (B.clock.H j).E :=
  (B.clock.put j).toContinuousLinearMap.adjoint.comp
    ((unitaryOp (f.regular.trans f.particle).symm).comp (unitaryOp x.J))

private def physicalMap : x.H.E →ₗ[ℂ] Lp x.H.E 2 (sectionMeasure a R) :=
  ∑ j : Band (B := B) R, (measuredLinear a R D j).comp (blockInput j.val).toLinearMap

private theorem measured_late (j : Band (B := B) R) (v : (B.clock.H j.val).E) :
    measured a R D j v =ᵐ[sectionMeasure a R] (dyad j.val).indicator
      (fun p => if p.2.1 ∈ aboveDelay B.clock.s j.val then
        (a.released.completed j.val (band_floor R j)).positive true v p else 0) := by
  refine (measured_coe a R D j v).trans ?_
  have hn := D.positive j.val (band_active R j) (band_floor R j) v
  have hh := diagonal_congr a R D j hn
  filter_upwards [hh] with p hp
  by_cases hd : p ∈ dyad j.val
  · simp only [Set.indicator_of_mem hd] at hp ⊢
    exact hp
  · simp [hd]

private theorem sum_read (v : x.H.E) :
    physicalMap a R D v =ᵐ[sectionMeasure a R] QG.Canonical.ReachedInverse.coefficient a R false (x.J v) := by
  have hRows := ae_all_iff.mpr (fun j : Band (B := B) R =>
    measured_late a R D j (blockInput j.val v))
  simp only [physicalMap, LinearMap.sum_apply, LinearMap.comp_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Band (B := B) R =>
      measured a R D j (blockInput j.val v)), hRows] with p hp hr
  change (∑ j : Band (B := B) R, measured a R D j (blockInput j.val v)) p = _
  rw [hp, Finset.sum_apply]
  let i := p.1.1.1
  by_cases hi : i ∈ band (B := B) R
  · let j : Band (B := B) R := ⟨i, hi⟩
    rw [Finset.sum_eq_single j (fun k _ hkj => ?_) (by simp)]
    · have hj := (mem_band R).mp hi
      rw [hr j, Set.indicator_of_mem (show p ∈ dyad j.val from rfl)]
      have ha : active R p.1.1.1 := hj.1
      have hf : B.clock.s.floor ≤ p.1.1.1 := hj.2
      simp only [QG.Canonical.ReachedInverse.coefficient, dite_eq_left hf, ha,
        true_and, Bool.false_eq_true, ite_false]
      rfl
    · have hne : p ∉ dyad k.val := fun hk => hkj (Subtype.ext hk.symm)
      rw [hr k, Set.indicator_of_notMem hne]
  · rw [Finset.sum_eq_zero]
    · by_cases hf : B.clock.s.floor ≤ p.1.1.1
      · have ha : ¬ active R p.1.1.1 := fun h => hi ((mem_band R).mpr ⟨h, hf⟩)
        simp [QG.Canonical.ReachedInverse.coefficient, hf, ha]
      · simp [QG.Canonical.ReachedInverse.coefficient, hf]
    · intro k _
      have hne : p ∉ dyad k.val := by
        intro h
        apply hi
        change p.1.1.1 ∈ band (B := B) R
        rw [show p.1.1.1 = k.val from h]
        exact k.property
      rw [hr k, Set.indicator_of_notMem hne]

private theorem measured_apart {i j : Band (B := B) R} (hij : i ≠ j)
    (v : (B.clock.H i.val).E) (w : (B.clock.H j.val).E) :
    ⟪measured a R D i v, measured a R D j w⟫_ℂ = 0 := by
  rw [L2.inner_def, ← integral_zero]
  apply integral_congr_ae
  filter_upwards [measured_coe a R D i v, measured_coe a R D j w] with p hi hj
  rw [hi, hj]
  by_cases hp : p ∈ dyad i.val
  · have hq : p ∉ dyad j.val := fun hq => hij (Subtype.ext (hp.symm.trans hq))
    rw [Set.indicator_of_notMem hq, inner_zero_right]
  · rw [Set.indicator_of_notMem hp, inner_zero_left]

private theorem physicalNorm (v : x.H.E) :
    ‖physicalMap a R D v‖ ^ 2 =
      ∑ j : Band (B := B) R, ‖native a R j (blockInput j.val v)‖ ^ 2 := by
  let g (j : Band (B := B) R) := measured a R D j (blockInput j.val v)
  have he : ⟪physicalMap a R D v, physicalMap a R D v⟫_ℂ =
      ∑ j, ⟪g j, g j⟫_ℂ := by
    simp only [physicalMap, LinearMap.sum_apply, LinearMap.comp_apply]
    change ⟪∑ j, g j, ∑ j, g j⟫_ℂ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem j hj fun i _ h => measured_apart a R D h.symm _ _
  have hs := congrArg Complex.re he
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.re_sum] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, measured_norm a R D]

private abbrev Stores := lp (fun j : Band (B := B) R =>
  (a.released.completed j.val (band_floor R j)).unused.E) 2

private def stored (j : Band (B := B) R) :
    x.H.E →L[ℂ] (a.released.completed j.val (band_floor R j)).unused.E :=
  (a.released.completed j.val (band_floor R j)).store.comp
    ((cut (B := B) j.val).comp (blockInput j.val))

private def storeMap : x.H.E →ₗ[ℂ] Stores a R :=
  ∑ j : Band (B := B) R,
    (lp.singleContinuousLinearMap ℂ _ 2 j).toLinearMap.comp (stored a R j).toLinearMap

private theorem storeMap_apply (v : x.H.E) (j : Band (B := B) R) :
    storeMap a R v j = stored a R j v := by
  simp only [storeMap, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j (fun i _ hij => lp.single_apply_ne _ _ _ hij.symm) (by simp)]
  exact lp.single_apply_self _ _ _

private def outsideMap : x.H.E →ₗ[ℂ] x.H.E :=
  LinearMap.id - ∑ j : Band (B := B) R,
    (unitaryOp x.J.symm).toLinearMap.comp
      ((unitaryOp (f.regular.trans f.particle)).toLinearMap.comp
        ((B.clock.put j.val).toLinearMap.comp
          ((cut (B := B) j.val).toLinearMap.comp (blockInput j.val).toLinearMap)))

private theorem outsideMap_apply (v : x.H.E) :
    outsideMap (B := B) R v = v - ordinary x (latePart B R (x.J v)) := by
  rw [latePart_eq]
  simp only [outsideMap, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, ordinary, map_sum]
  congr 1
  exact Finset.sum_coe_sort (band (B := B) R)
    (fun j => ordinary x (row (B := B) j (x.J v)))

/-- The uncropped Hilbert carrier of the analysis, with the labelled field,
the active unused stores and the ordinary outside field. -/
abbrev Carrier := WithLp 2 (Lp x.H.E 2 (sectionMeasure a R) × WithLp 2 (Stores a R × x.H.E))

private def analyse : x.H.E →ₗ[ℂ] Carrier a R :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((physicalMap a R D).prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
        ((storeMap a R).prod (outsideMap (B := B) R))))

private theorem storesNorm (z : Stores a R) :
    ‖z‖ ^ 2 = ∑ j : Band (B := B) R, ‖z j‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z
  simpa using h

private theorem analyseNorm (v : x.H.E) : ‖analyse a R D v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖physicalMap a R D v‖ ^ 2 + (‖storeMap a R v‖ ^ 2 + ‖outsideMap (B := B) R v‖ ^ 2) = _
  rw [physicalNorm a R D, storesNorm a R, outsideMap_apply]
  simp only [storeMap_apply]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  have hsum : (∑ j : Band (B := B) R,
      (‖native a R j (blockInput j.val v)‖ ^ 2 + ‖stored a R j v‖ ^ 2)) =
      ∑ j ∈ band (B := B) R, ‖lateBlock B j (x.J v)‖ ^ 2 := by
    calc
      _ = ∑ j : Band (B := B) R, ‖lateBlock B j.val (x.J v)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => positiveStoreNorm a j.val (band_floor R j) _
      _ = _ := Finset.sum_coe_sort (band (B := B) R)
        (fun j => ‖lateBlock B j (x.J v)‖ ^ 2)
  rw [hsum]
  have hc := row_split (B := B) R (x.J v)
  rw [x.J.norm_map] at hc
  have hh : ‖v - ordinary x (latePart B R (x.J v))‖ = ‖x.J v - latePart B R (x.J v)‖ := by
    rw [← x.J.norm_map (v - ordinary x (latePart B R (x.J v))), map_sub,
      ordinary, x.J.apply_symm_apply]
  rw [hh]
  exact hc.symm

/-- The physical positive late inverse, before any event or vacancy test. -/
def U : x.H.E →ₗᵢ[ℂ] Carrier a R where
  toLinearMap := analyse a R D
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (analyseNorm a R D v)

def read : Carrier a R →L[ℂ] Lp x.H.E 2 (sectionMeasure a R) :=
  WithLp.fstL 2 ℂ _ _

def unused (j : ℕ) (hj : B.clock.s.floor ≤ j) :
    Carrier a R →L[ℂ] (a.released.completed j hj).unused.E :=
  if h : j ∈ band (B := B) R then
    (lp.evalCLM ℂ (fun k : Band (B := B) R =>
      (a.released.completed k.val (band_floor R k)).unused.E) 2 ⟨j, h⟩).comp
      ((WithLp.fstL 2 ℂ (Stores a R) x.H.E).comp
        (WithLp.sndL 2 ℂ (Lp x.H.E 2 (sectionMeasure a R)) (WithLp 2 (Stores a R × x.H.E))))
  else 0

def outside : Carrier a R →L[ℂ] x.H.E :=
  (WithLp.sndL 2 ℂ _ _).comp (WithLp.sndL 2 ℂ _ _)

theorem completeRead (v : x.H.E) :
    read a R (U a R D v) =ᵐ[sectionMeasure a R] QG.Canonical.ReachedInverse.coefficient a R false (x.J v) :=
  sum_read a R D v

theorem unusedRead (v : x.H.E) (j : ℕ) (hj : B.clock.s.floor ≤ j) :
    unused a R j hj (U a R D v) =
      if active R j then (a.released.completed j hj).store (lateBlock B j (x.J v)) else 0 := by
  by_cases h : active R j
  · rw [unused, dite_eq_left ((mem_band R).mpr ⟨h, hj⟩), ite_eq_left h]
    exact storeMap_apply a R v ⟨j, (mem_band R).mpr ⟨h, hj⟩⟩
  · rw [unused, dite_eq_right (fun hj' => h ((mem_band R).mp hj').1), ite_eq_right h, zero_apply]

theorem outsideRead (v : x.H.E) :
    outside a R (U a R D v) = v - ordinary x (latePart B R (x.J v)) :=
  outsideMap_apply (B := B) R v

/-- Every vector in the analysis carrier has the full three-term
squared norm. Inactive and below-floor stores are absent, equivalently
their coordinates in the full dyad sum are zero. -/
theorem normSplit (y : Carrier a R) :
    ‖y‖ ^ 2 = ‖read a R y‖ ^ 2 +
      (∑' j, if hj : B.clock.s.floor ≤ j then ‖unused a R j hj y‖ ^ 2 else 0) +
      ‖outside a R y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, storesNorm a R]
  have he :
      (∑' j, if hj : B.clock.s.floor ≤ j then ‖unused a R j hj y‖ ^ 2 else 0) =
        ∑ j : Band (B := B) R, ‖y.snd.fst j‖ ^ 2 := by
    rw [tsum_eq_sum (s := band (B := B) R)]
    · have hs := Finset.sum_coe_sort (band (B := B) R) (fun j : ℕ =>
          if hj : B.clock.s.floor ≤ j then ‖unused a R j hj y‖ ^ 2 else 0)
      rw [← hs]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left (band_floor R j), unused, dite_eq_left j.property]
      rfl
    · intro j hj
      split
      · simp [unused, hj]
      · rfl
  rw [he]
  change ‖y.fst‖ ^ 2 + (_ + ‖y.snd.snd‖ ^ 2) = ‖y.fst‖ ^ 2 + _ + ‖y.snd.snd‖ ^ 2
  rw [add_assoc]


end QG.Scalar.Binding.ReachedPositiveAnalysis
