import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLeakage

/-! Uniform coarse rounding tails from the relative price of the exact shell
compression. The one-step estimate is sufficient for the coarse partition. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum
  (boundedSpectrum boundedSpectrum_operator boundedSpectrum_commutes boundedSpectrum_law_support)
open private trialEnergyClamp trialEnergyClamp_bounded trialEnergyClamp_continuous
  coarseTrialEnergy_selfAdjoint coarseSpatialCut_freeEnergy coarseSpatialCut_projection from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private event_union event_projection from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open QG.Scalar.Fields (bounded_commutes_of_events)

variable {H : Hilbert}

private theorem boundedCut_contract (A : Spectrum H) {B : Set ℝ} (hB : MeasurableSet B) :
    ‖A.P B‖ ≤ 1 :=
  (show IsStarProjection (A.P B) from
    ⟨(event_projection A hB).2, (event_projection A hB).1⟩).norm_le _

private def inverseAbove (f : ℝ → ℝ) (u : ℝ) : ℝ → ℂ :=
  (Ici u).indicator fun e => ((f e)⁻¹ : ℝ)

private theorem inverseAbove_pointwise_norm {f : ℝ → ℝ} {u a : ℝ} (ha : 0 < a)
    (hle : ∀ e ∈ Ici u, a ≤ f e) (e : ℝ) : ‖inverseAbove f u e‖ ≤ a⁻¹ := by
  by_cases he : e ∈ Ici u
  · have h := hle e he
    rw [inverseAbove, indicator_of_mem he, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans h))]
    exact inv_anti₀ ha h
  · rw [inverseAbove, indicator_of_notMem he, norm_zero]
    positivity

private theorem inverseAbove_bb {f : ℝ → ℝ} (hf : Measurable f) {u a : ℝ} (ha : 0 < a)
    (hle : ∀ e ∈ Ici u, a ≤ f e) : IsBoundedBorel (inverseAbove f u) :=
  ⟨(Complex.measurable_ofReal.comp hf.inv).indicator measurableSet_Ici, a⁻¹,
    inverseAbove_pointwise_norm ha hle⟩

private theorem inverseAbove_norm (A : Spectrum H) {f : ℝ → ℝ} (hf : Measurable f)
    {u a : ℝ} (ha : 0 < a) (hle : ∀ e ∈ Ici u, a ≤ f e) :
    ‖A.bounded (inverseAbove f u)‖ ≤ a⁻¹ :=
  boundedNorm A (inverseAbove_bb hf ha hle) (by positivity) (inverseAbove_pointwise_norm ha hle)

private theorem inverseAbove_fix (A : Spectrum H) {f : ℝ → ℝ} (hf : Measurable f) {u a : ℝ}
    (ha : 0 < a) (hle : ∀ e ∈ Ici u, a ≤ f e) :
    A.bounded (inverseAbove f u) * A.P (Ici u) = A.bounded (inverseAbove f u) := by
  have hmul : inverseAbove f u * ind (Ici u) = inverseAbove f u := by
    ext e
    by_cases he : e ∈ Ici u <;> simp [ind, inverseAbove, he]
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, ← boundedInd A measurableSet_Ici,
    boundedMul A (inverseAbove_bb hf ha hle) (indBB measurableSet_Ici), hmul]

private theorem inverseAbove_selfAdjoint (A : Spectrum H) {f : ℝ → ℝ} (hf : Measurable f) {u a : ℝ}
    (ha : 0 < a) (hle : ∀ e ∈ Ici u, a ≤ f e) :
    IsSelfAdjoint (A.bounded (inverseAbove f u)) := by
  change (A.bounded (inverseAbove f u)).adjoint = A.bounded (inverseAbove f u)
  rw [boundedAdj A (inverseAbove_bb hf ha hle)]
  congr 1
  ext e
  change star (inverseAbove f u e) = inverseAbove f u e
  by_cases he : e ∈ Ici u <;> simp [inverseAbove, he]

private theorem inverseAbove_mul (A : Spectrum H) {f : ℝ → ℝ} (hf : Measurable f)
    (hfBB : IsBoundedBorel (fun e => (f e : ℂ))) {u a : ℝ} (ha : 0 < a)
    (hle : ∀ e ∈ Ici u, a ≤ f e) :
    A.bounded (inverseAbove f u) * A.bounded (fun e => (f e : ℂ)) = A.P (Ici u) := by
  have hmul : inverseAbove f u * (fun e => (f e : ℂ)) = ind (Ici u) := by
    ext e
    by_cases he : e ∈ Ici u
    · have hn : f e ≠ 0 := (ha.trans_le (hle e he)).ne'
      simp [inverseAbove, ind, he, hn]
    · simp [inverseAbove, ind, he]
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, boundedMul A (inverseAbove_bb hf ha hle) hfBB, hmul, boundedInd A measurableSet_Ici]

private theorem trialCut_inverse {T : Op H} (hT : IsSelfAdjoint T) {b : ℝ} (hb : 0 < b) :
    let A := boundedSpectrum T hT
    let D := A.bounded (inverseAbove id b)
    T * D = A.P (Ici b) ∧ A.P (Ici b) * D = D ∧ ‖D‖ ≤ b⁻¹ := by
  intro A D
  have hle (e : ℝ) (he : e ∈ Ici b) : b ≤ id e := he
  have hf := inverseAbove_bb measurable_id hb hle
  have hmul : freq * inverseAbove id b = ind (Ici b) := by
    ext e
    by_cases he : e ∈ Ici b
    · have hn : e ≠ 0 := (hb.trans_le he).ne'
      simp [inverseAbove, freq, ind, he, hn]
    · simp [inverseAbove, freq, ind, he]
  have hProd : T * D = A.P (Ici b) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := (graphProduct hf.1 freqMeas (graphBounded A hf v)).mpr (by
      rw [hmul]
      exact graphBounded A (indBB measurableSet_Ici) v)
    change Graph A.operator (D v) _ at h
    rw [show A.operator = everywhere T from boundedSpectrum_operator T hT, everywhereGraph,
      boundedInd A measurableSet_Ici] at h
    exact h
  have hFix := inverseAbove_fix A measurable_id hb hle
  have hSelf := inverseAbove_selfAdjoint A measurable_id hb hle
  have hAdj := congrArg star hFix
  rw [star_mul, (A.symm _ measurableSet_Ici).star_eq, hSelf.star_eq] at hAdj
  exact ⟨hProd, hAdj, inverseAbove_norm A measurable_id hb hle⟩

private theorem boundedEnergy_cut_commutes (T : Op H) (hT : IsSelfAdjoint T)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Commute T ((boundedSpectrum T hT).P B) := by
  let A := boundedSpectrum T hT
  apply ContinuousLinearMap.ext
  intro v
  have hv : Graph A.operator v (T v) := by
    rw [boundedSpectrum_operator T hT, everywhereGraph]
  have h := boundedPreserves freqMeas (indBB hB) hv
  change Graph A.operator _ _ at h
  rw [boundedSpectrum_operator T hT, everywhereGraph, boundedInd A hB] at h
  exact h

private theorem boundedEnergy_low_cut_bound (T : Op H) (hT : IsSelfAdjoint T) {b : ℝ}
    (hb : 0 < b) (hLower : algebraMap ℝ (Op H) (-b) ≤ T) :
    ‖T * (boundedSpectrum T hT).P (Iio b)‖ ≤ b := by
  let A := boundedSpectrum T hT
  let f : ℝ → ℂ := (Iio b).indicator fun e => (max (-b) e : ℝ)
  have hfNorm (e : ℝ) : ‖f e‖ ≤ b := by
    by_cases he : e ∈ Iio b
    · dsimp only [f]
      rw [indicator_of_mem he, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (le_of_lt he)⟩
    · dsimp only [f]
      rw [indicator_of_notMem he, norm_zero]
      exact hb.le
  have hf : IsBoundedBorel f :=
    ⟨(Complex.measurable_ofReal.comp (measurable_const.max measurable_id)).indicator measurableSet_Iio,
      b, hfNorm⟩
  have heq : T * A.P (Iio b) = A.bounded f := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : ∀ᵐ e ∂A.law v, e ∈ spectrum ℝ T := by
      rw [ae_iff]
      exact boundedSpectrum_law_support T hT v
    have he : freq * ind (Iio b) =ᵐ[A.law v] f := by
      filter_upwards [hv] with e he
      have hl := (algebraMap_le_iff_le_spectrum hT).mp hLower e he
      by_cases h : e ∈ Iio b <;> simp [freq, ind, f, h, max_eq_right hl]
    let hi := indBB (X := ℝ) (measurableSet_Iio (a := b))
    have h := (graphProduct hi.1 freqMeas (graphBounded A hi v)).mpr
      ((graphCongr A (freqMeas.mul hi.1) hf.1 he).mpr (graphBounded A hf v))
    change Graph A.operator _ _ at h
    rw [boundedSpectrum_operator T hT, everywhereGraph, boundedInd A measurableSet_Iio] at h
    exact h
  rw [heq]
  exact boundedNorm A hf hb.le hfNorm

private theorem complement_upper_cut (A : Spectrum H) (b : ℝ) :
    1 - A.P (Iio b) = A.P (Ici b) := by
  have hset : Iio b ∪ Ici b = univ := by
    ext e
    exact ⟨fun _ => mem_univ _, fun _ => lt_or_ge e b⟩
  have h := event_union A (measurableSet_Iio (a := b)) (measurableSet_Ici (a := b))
    (disjoint_left.mpr fun e he hf => (show e < b from he).not_ge hf)
  rw [hset, A.unit] at h
  exact sub_eq_of_eq_add ((add_comm _ _).trans h).symm

variable {c : Constants} (x : Realized c)
variable {r ζ : ℝ} {C : ℕ → Op x.H} (S : TrialShellBounds x.F.energy C r ζ)

open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

private theorem freeEnergyCap_nonneg {b : ℝ} (hb : 0 < b) : 0 ≤ coarseFreeEnergy x b := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨coarseFreeEnergy_selfAdjoint x hb, fun v => ?_⟩
  change 0 ≤ (⟪coarseFreeEnergy x b v, v⟫_ℂ).re
  rw [← inner_conj_symm, Complex.conj_re, coarseFreeEnergy, boundedDiag _ (trialEnergyClamp_bounded hb),
    integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun _ => le_max_left _ _

private theorem freeEnergyCap_norm {b : ℝ} (hb : 0 < b) : ‖coarseFreeEnergy x b‖ ≤ 32*b := by
  apply boundedNorm _ (trialEnergyClamp_bounded hb) (by positivity)
  intro e
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ trialEnergyClamp b e from le_max_left _ _)]
  exact max_le (by positivity) (min_le_right _ _)

private theorem freeEnergyCap_commutes {b : ℝ} (hb : 0 < b) {B : Set ℝ} (hB : MeasurableSet B) :
    Commute (x.F.energy.P B) (coarseFreeEnergy x b) :=
  bounded_commutes_of_events x.F.energy _ (fun _ hU => projectionsCommute x.F.energy hB hU)
    (trialEnergyClamp_bounded hb)

private theorem freeEnergyCap_low_norm {b : ℝ} (hb : 0 < b) :
    ‖x.F.energy.P (Iio (b/2)) * coarseFreeEnergy x b‖ ≤ b/2 := by
  let A := x.F.energy
  let g : ℝ → ℂ := fun e => (trialEnergyClamp b e : ℂ)
  let hi := indBB (X := ℝ) (measurableSet_Iio (a := b/2))
  have hOp : A.P (Iio (b/2)) * coarseFreeEnergy x b = A.bounded (ind (Iio (b/2)) * g) := by
    apply ContinuousLinearMap.ext
    intro v
    change A.P (Iio (b/2)) (A.bounded g v) = _
    rw [← boundedInd A measurableSet_Iio, boundedMul A hi (trialEnergyClamp_bounded hb)]
  change ‖A.P (Iio (b/2)) * coarseFreeEnergy x b‖ ≤ b/2
  rw [hOp]
  apply boundedNorm A (bbMul hi (trialEnergyClamp_bounded hb)) (by positivity)
  intro e
  change ‖ind (Iio (b/2)) e * (trialEnergyClamp b e : ℂ)‖ ≤ b/2
  by_cases h : e ∈ Iio (b/2)
  · have hone : ind (Iio (b/2)) e = 1 := by simp [ind, h]
    rw [hone, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ trialEnergyClamp b e from le_max_left _ _)]
    exact max_le (by positivity) ((min_le_left _ _).trans (le_of_lt h))
  · have hzero : ind (Iio (b/2)) e = 0 := by simp [ind, h]
    rw [hzero, zero_mul, norm_zero]
    positivity

/-- The bounded compression at the coarse boundary has the original applied
relative estimate against the clamped physical energy on the whole space. -/
theorem coarseShellCompression_relativeCap {b : ℝ} (hb : 0 < b) (v : x.H.E) :
    ‖S.compression (32*b) v‖ ≤ ζ * ‖coarseFreeEnergy x b v‖ := by
  let Y := x.F.energy.P (Iic (32*b))
  have hY := coarseFreeEnergy_graph x hb v
  let u : x.F.energy.operator.domain := ⟨Y v, hY.choose⟩
  have he := S.operator_relative u
  change ‖(x.F.energy.operator u + S.interaction u) - x.F.energy.operator u‖ ≤
    ζ * ‖x.F.energy.operator u‖ at he
  rw [add_sub_cancel_left] at he
  have hComm := DFunLike.congr_fun (freeEnergyCap_commutes x hb (measurableSet_Iic (a := 32*b))).eq v
  rw [S.compression_apply hY.choose]
  change ‖Y (S.interaction u)‖ ≤ _
  calc
    _ ≤ ‖S.interaction u‖ := (fromSpectral x.F.energy).toEvents.contract measurableSet_Iic _
    _ ≤ ζ * ‖x.F.energy.operator u‖ := he
    _ = ζ * ‖coarseFreeEnergy x b (Y v)‖ := by rw [show x.F.energy.operator u = _ from hY.choose_spec]
    _ ≤ ζ * ‖coarseFreeEnergy x b v‖ := by
      change Y (coarseFreeEnergy x b v) = coarseFreeEnergy x b (Y v) at hComm
      rw [← hComm]
      exact mul_le_mul_of_nonneg_left
        ((fromSpectral x.F.energy).toEvents.contract measurableSet_Iic _) S.price_nonneg

private theorem coarseShellCompression_norm {b : ℝ} (hb : 0 < b) :
    ‖S.compression (32*b)‖ ≤ 32*b*ζ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [S.price_nonneg])
  intro v
  calc
    _ ≤ ζ * ‖coarseFreeEnergy x b v‖ := coarseShellCompression_relativeCap x S hb v
    _ ≤ ζ * ((32*b) * ‖v‖) := mul_le_mul_of_nonneg_left
      ((coarseFreeEnergy x b).le_of_opNorm_le (freeEnergyCap_norm x hb) v) S.price_nonneg
    _ = _ := by ring

private theorem coarseShellTrial_lowerBound {b : ℝ} (hb : 0 < b) (s : ℝ) {ε : ℝ}
    (hε : ‖(s : ℂ) • (S.compression (32*b) * S.compression (32*b))‖ ≤ ε)
    (hsmall : 32*b*ζ + ε ≤ b) :
    algebraMap ℝ (Op x.H) (-b) ≤ coarseTrialEnergy x b (S.compression (32*b)) s := by
  let C₀ := S.compression (32*b)
  let T := coarseTrialEnergy x b C₀ s
  let E := coarseFreeEnergy x b
  let K := T - E
  have hK : K = C₀ + (s : ℂ) • (C₀*C₀) := by
    change E + C₀ + (s : ℂ) • (C₀*C₀) - E = _
    abel
  have hKsa : IsSelfAdjoint K :=
    (coarseTrialEnergy_selfAdjoint x hb (S.compression_selfAdjoint (32*b)) s).sub
      (coarseFreeEnergy_selfAdjoint x hb)
  have hKn : ‖K‖ ≤ b := by
    rw [hK]
    exact ((norm_add_le _ _).trans
      (add_le_add (coarseShellCompression_norm x S hb) hε)).trans hsmall
  have hUpper : -K ≤ algebraMap ℝ (Op x.H) b := by
    apply (le_algebraMap_iff_spectrum_le hKsa.neg).mpr
    intro e he
    have h := (le_algebraMap_iff_spectrum_le hKsa.neg).mp
      hKsa.neg.le_algebraMap_norm_self e he
    exact h.trans (by simpa only [norm_neg] using hKn)
  have hLower : algebraMap ℝ (Op x.H) (-b) ≤ K := by
    simpa only [map_neg, neg_neg] using neg_le_neg hUpper
  exact hLower.trans (show K ≤ T from sub_le_self _ (freeEnergyCap_nonneg x hb))

private theorem norm_mul_reverse {E F : Op H} (hE : IsSelfAdjoint E) (hF : IsSelfAdjoint F) :
    ‖E * F‖ = ‖F * E‖ := by
  rw [← norm_star (E * F), star_mul, hE.star_eq, hF.star_eq]

private theorem spatiallyCut_tails {b : ℝ} (hb : 0 < b) (P : Op x.H) (hP : IsSelfAdjoint P) :
    let L := x.F.energy.P (Iio (b/2))
    let U := x.F.energy.P (Ici (2*b))
    ‖(1 - P * coarseSpatialCut x b) * L‖ ≤ ‖L * (1-P)‖ ∧
      ‖(P * coarseSpatialCut x b) * U‖ ≤ ‖U * P‖ := by
  intro L U
  let X := coarseSpatialCut x b
  let B := x.F.energy.P (Iio b)
  have hX := coarseSpatialCut_projection x b
  have hXB : X * B = B := by
    simpa only [star_mul, (x.F.energy.symm _ measurableSet_Iio).star_eq, hX.1.star_eq]
      using congrArg star (coarseSpatialCut_freeEnergy x b)
  have hBL : B * L = L := by
    change x.F.energy.P (Iio b) * x.F.energy.P (Iio (b/2)) = _
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iio,
      inter_eq_right.mpr (Iio_subset_Iio (by linarith))]
  have hXL : X * L = L := by
    calc
      _ = X * (B * L) := by rw [hBL]
      _ = _ := by rw [← mul_assoc, hXB, hBL]
  have hXU : Commute X U := by
    change Commute (coarseSpatialCut x b) (x.F.energy.P (Ici (2*b)))
    rw [x.F.totalEnergy _ measurableSet_Ici]
    exact projectionsCommute x.F.charge (measurableSet_lt measurable_snd.norm measurable_const)
      (measurable_fst measurableSet_Ici)
  have hXn : ‖X‖ ≤ 1 := (show IsStarProjection X from ⟨hX.2, hX.1⟩).norm_le _
  constructor
  · have he : (1-P*X)*L = (1-P)*L := by rw [sub_mul, sub_mul, mul_assoc P X L, hXL]
    have hLsa : IsSelfAdjoint L := x.F.energy.symm _ measurableSet_Iio
    rw [he, norm_mul_reverse ((show IsSelfAdjoint (1 : Op x.H) from star_one _).sub hP) hLsa]
  · calc
      _ = ‖(P * U) * X‖ := by rw [mul_assoc, hXU.eq, ← mul_assoc]
      _ ≤ ‖P * U‖ := (norm_mul_le _ _).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hXn (norm_nonneg (P * U)))
      _ = _ := norm_mul_reverse hP (x.F.energy.symm _ measurableSet_Ici)

set_option maxHeartbeats 800000 in
/-- Both tails of the exact bounded coarse cut, with the manuscript's square cost kept
separate from the shell-relative price. This one-step estimate gives the rounding threshold
at sufficiently small shell price. -/
theorem coarseShellTrial_tails {b : ℝ} (hb : 0 < b) (s : ℝ) {ε : ℝ}
    (hε : ‖(s : ℂ) • (S.compression (32*b) * S.compression (32*b))‖ ≤ ε)
    (hsmall : 32*b*ζ + ε ≤ b) :
    let P := coarseTrialJointCut x hb (S.compression_selfAdjoint (32*b)) s
    ‖(1 - P) * x.F.energy.P (Iio (b/2))‖ ≤ ζ + 2*ε/b ∧
      ‖P * x.F.energy.P (Ici (2*b))‖ ≤ 2*ζ + ε/b := by
  intro P
  let C₀ := S.compression (32*b)
  let E := coarseFreeEnergy x b
  let T := coarseTrialEnergy x b C₀ s
  let Δ := (s : ℂ) • (C₀*C₀)
  let hT := coarseTrialEnergy_selfAdjoint x hb (S.compression_selfAdjoint (32*b)) s
  let B := boundedSpectrum T hT
  let W := B.P (Iio b)
  let L := x.F.energy.P (Iio (b/2))
  let U := x.F.energy.P (Ici (2*b))
  let Uinv := x.F.energy.bounded (inverseAbove (trialEnergyClamp b) (2*b))
  let Linv := B.bounded (inverseAbove id b)
  have hεn := (norm_nonneg _).trans hε
  have hK : T-E = C₀+Δ := by
    change E + C₀ + Δ - E = _
    abel
  have hEsa : IsSelfAdjoint E := coarseFreeEnergy_selfAdjoint x hb
  have hCsa : IsSelfAdjoint C₀ := S.compression_selfAdjoint (32*b)
  have hLsa : IsSelfAdjoint L := x.F.energy.symm (Iio (b/2)) measurableSet_Iio
  have hEbound (v : x.H.E) : ‖C₀ v‖ ≤ ζ * ‖E v‖ := coarseShellCompression_relativeCap x S hb v
  have hW := event_projection B (measurableSet_Iio (a := b))
  have hWn := boundedCut_contract B (measurableSet_Iio (a := b))
  have hQc : 1-W = B.P (Ici b) := complement_upper_cut B b
  have hQn : ‖1-W‖ ≤ 1 := by
    rw [hQc]
    exact boundedCut_contract B measurableSet_Ici
  have huClamp (e : ℝ) (he : e ∈ Ici (2*b)) : 2*b ≤ trialEnergyClamp b e := by
    exact (le_min he (by linarith)).trans (le_max_right _ _)
  have huPos : 0 < 2*b := by positivity
  have huMeas := (trialEnergyClamp_continuous b).measurable
  have huSelf : IsSelfAdjoint Uinv := inverseAbove_selfAdjoint x.F.energy huMeas huPos huClamp
  have huNorm := inverseAbove_norm x.F.energy huMeas huPos huClamp
  have huFix : Uinv * U = Uinv := inverseAbove_fix x.F.energy huMeas huPos huClamp
  have huMul : Uinv * E = U :=
    inverseAbove_mul x.F.energy huMeas (trialEnergyClamp_bounded hb) huPos huClamp
  have hEu : E * Uinv = U := by
    have hU : IsSelfAdjoint U := x.F.energy.symm _ measurableSet_Ici
    simpa only [star_mul, hEsa.star_eq, huSelf.star_eq, hU.star_eq] using congrArg star huMul
  have hCu : ‖C₀ * Uinv‖ ≤ ζ := by
    apply ContinuousLinearMap.opNorm_le_bound _ S.price_nonneg
    intro v
    change ‖C₀ (Uinv v)‖ ≤ _
    calc
      _ ≤ ζ * ‖E (Uinv v)‖ := hEbound _
      _ = ζ * ‖U v‖ := by rw [show E (Uinv v) = _ from DFunLike.congr_fun hEu v]
      _ ≤ ζ * ‖v‖ := mul_le_mul_of_nonneg_left
        ((fromSpectral x.F.energy).toEvents.contract measurableSet_Ici _) S.price_nonneg
  have hKu : ‖Uinv * (T-E)‖ ≤ ζ + ε/(2*b) := by
    rw [hK, mul_add]
    apply (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul_reverse huSelf hCsa]
      exact hCu
    · rw [div_eq_inv_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul huNorm hε (norm_nonneg _) (by positivity))
  have hTn : ‖T * W‖ ≤ b := boundedEnergy_low_cut_bound T hT hb
    (coarseShellTrial_lowerBound x S hb s hε hsmall)
  have hUpper : ‖U * W‖ ≤ 2*ζ + ε/b := by
    have hu := upperTrialTail_step E T W U 1 Uinv hW (boundedEnergy_cut_commutes T hT measurableSet_Iio)
      huMul huFix (mul_one _).symm (a := (2*b)⁻¹) (b := b) (ζ := ζ+ε/(2*b)) (by positivity)
      (by field_simp; linarith) huNorm hTn hKu
    rw [one_mul] at hu
    have hratio : (ζ + ε/(2*b)) / (1 - (2*b)⁻¹ * b) = 2*ζ + ε/b := by field_simp; ring
    rw [hratio] at hu
    exact hu.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hWn (by positivity [S.price_nonneg]))
  have hLE : L * E = (L * E) * L := by
    have hLL : L * L = L := (event_projection x.F.energy measurableSet_Iio).2
    have hComm : Commute L E := freeEnergyCap_commutes x hb measurableSet_Iio
    calc
      _ = (L * L) * E := by rw [hLL]
      _ = L * (L * E) := mul_assoc _ _ _
      _ = L * (E * L) := congrArg (L * ·) hComm.eq
      _ = L * E * L := (mul_assoc _ _ _).symm
  have hLEn := freeEnergyCap_low_norm x hb
  have hCL : ‖C₀ * L‖ ≤ ζ*(b/2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [S.price_nonneg])
    intro v
    change ‖C₀ (L v)‖ ≤ _
    have hev := DFunLike.congr_fun (freeEnergyCap_commutes x hb (measurableSet_Iio (a := b/2))).eq v
    change L (E v) = E (L v) at hev
    calc
      _ ≤ ζ * ‖E (L v)‖ := hEbound _
      _ = ζ * ‖(L * E) v‖ := congrArg (fun w => ζ * ‖w‖) hev.symm
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((L * E).le_of_opNorm_le hLEn v) S.price_nonneg
  have hKL : ‖L * (T-E)‖ ≤ ζ*(b/2) + ε := by
    rw [hK, mul_add]
    apply (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul_reverse hLsa hCsa]
      exact hCL
    · have hLn : ‖L‖ ≤ 1 := boundedCut_contract x.F.energy measurableSet_Iio
      have h := mul_le_mul hLn hε (norm_nonneg Δ) zero_le_one
      rw [one_mul] at h
      exact (norm_mul_le _ _).trans h
  obtain ⟨hLowMul, hLowFix, hLowNorm⟩ := trialCut_inverse hT hb
  have hLower : ‖L * (1-W)‖ ≤ ζ + 2*ε/b := by
    have hTD : T * Linv = 1-W := by rw [hQc]; exact hLowMul
    have hQD : (1-W) * Linv = Linv := by rw [hQc]; exact hLowFix
    have h := lowerTrialTail_step E T (1-W) L 1 Linv
      hTD hQD hLE (mul_one _).symm
      (a := b⁻¹) (b := b/2) (ζ := ζ*(b/2)+ε) (by positivity)
      (by field_simp; linarith) hLowNorm hLEn hKL
    rw [one_mul] at h
    have hratio : (ζ*(b/2)+ε)*b⁻¹ / (1 - b⁻¹*(b/2)) = ζ + 2*ε/b := by field_simp; ring
    rw [hratio] at h
    exact h.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hQn (by positivity [S.price_nonneg]))
  have ht := spatiallyCut_tails x hb W hW.1
  exact ⟨ht.1.trans hLower, ht.2.trans hUpper⟩

/-- The exact tail premise consumed by the rounded physical shell assembly. -/
theorem coarseShellTrial_roundingTail {b : ℝ} (hb : 0 < b) (s : ℝ) {ε : ℝ}
    (hε : ‖(s : ℂ) • (S.compression (32*b) * S.compression (32*b))‖ ≤ ε)
    (hsmall : 32*b*ζ + ε ≤ b) (hprice : 3*ζ + 3*ε/b < 1/32) :
    let P := coarseTrialJointCut x hb (S.compression_selfAdjoint (32*b)) s
    ‖(1 - P) * x.F.energy.P (Iio (b/2))‖ + ‖P * x.F.energy.P (Ici (2*b))‖ < 1/32 := by
  intro P
  obtain ⟨hL, hU⟩ := coarseShellTrial_tails x S hb s hε hsmall
  change ‖(1 - P) * x.F.energy.P (Iio (b/2))‖ ≤ ζ + 2*ε/b at hL
  change ‖P * x.F.energy.P (Ici (2*b))‖ ≤ 2*ζ + ε/b at hU
  refine (add_le_add hL hU).trans_lt ?_
  convert hprice using 1
  ring

/-- A uniform sufficient high-start choice for the manuscript square budget.
This directly supplies every tail premise in the rounded shell assembly. -/
theorem coarseShellTrial_roundingTail_exp {b : ℝ} (hb : 16 ≤ b) (s : ℝ)
    (hζ : ζ ≤ 1/200)
    (hε : ‖(s : ℂ) • (S.compression (32*b) * S.compression (32*b))‖ ≤ Real.exp (-b)) :
    let P := coarseTrialJointCut x (show 0 < b by linarith) (S.compression_selfAdjoint (32*b)) s
    ‖(1 - P) * x.F.energy.P (Iio (b/2))‖ + ‖P * x.F.energy.P (Ici (2*b))‖ < 1/32 := by
  have hb₀ : 0 < b := by linarith
  have hExp : Real.exp (-b) ≤ b/200 := by
    calc
      Real.exp (-b) = 1 / Real.exp b := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num)
        (show (16 : ℝ) ≤ Real.exp b from hb.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp b)))
      _ ≤ b/200 := by linarith
  have hCap : 32*b*ζ + Real.exp (-b) ≤ b := by
    have h := mul_le_mul_of_nonneg_left hζ (show 0 ≤ 32*b by positivity)
    linarith
  have hPrice : 3*ζ + 3*Real.exp (-b)/b < 1/32 := by
    have h := (div_le_iff₀ hb₀).2
      (show 3*Real.exp (-b) ≤ (3/200)*b by linarith)
    linarith
  exact coarseShellTrial_roundingTail x S hb₀ s hε hCap hPrice

end QG.Scalar.Scattering
