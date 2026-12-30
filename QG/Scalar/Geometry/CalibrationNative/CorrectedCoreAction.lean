import QG.Scalar.Geometry.CalibrationNative.CorrectedOperatorSeries
import QG.Scalar.Geometry.CalibrationNative.MovingCorrectedFormGraph

/-! Identification of the exact corrected compression on its free spectral core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral
open ScalarModel.BH hiding Windows Compression corrected
open Canonical.BH (Windows Compression corrected)
open private clipBB from QG.Scalar.Fields.Energy.Traces.FittedEnergy
open private correction_selfAdjoint from QG.Scalar.Fields.Energy.Traces.CorrectionColumns

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

private theorem realBounded_selfAdjoint {H : Hilbert} (A : Spectrum H) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hr : star f = f) : IsSelfAdjoint (A.bounded f) := by
  change (A.bounded f).adjoint = A.bounded f
  rw [boundedAdj A hf, hr]

private theorem adjoint_sandwich_selfAdjoint {H : Hilbert} (B F : Op H)
    (hB : IsSelfAdjoint B) : IsSelfAdjoint (F.adjoint * B * F) := by
  simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint] using hB.conjugate F.adjoint

private theorem correctedOperatorRow_selfAdjoint (h : Windows b) (j : ℕ) :
    IsSelfAdjoint (correctedOperatorRow h j) := by
  by_cases hj : s.floor ≤ j
  · simp only [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator, ite_eq_left hj]
    apply IsSelfAdjoint.sub
    · exact IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial _))
        (adjoint_sandwich_selfAdjoint _ _
          (realBounded_selfAdjoint _ (clipBB h hj) (by ext t; simp)))
    · exact IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial _))
        (adjoint_sandwich_selfAdjoint _ _ (correction_selfAdjoint h hj))
  · simp [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator, hj]

private theorem correctedOperatorRow_diag (h : Windows b) (j : ℕ) (y : x.H.E) :
    (⟪y, correctedOperatorRow h j y⟫_ℂ).re = (if s.floor ≤ j then corrected h j y else 0) := by
  by_cases hj : s.floor ≤ j
  · simp only [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator, ite_eq_left hj,
      sub_apply, smul_apply, mul_apply_eq_comp, inner_sub_right, inner_smul_right_eq_smul,
      ContinuousLinearMap.adjoint_inner_right, Complex.sub_re, Complex.smul_re]
    unfold corrected ev
    ring
  · simp [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator, hj]

private theorem selfAdjoint_diag_real {H : Hilbert} (A : Op H) (hA : IsSelfAdjoint A) (v : H.E) :
    ((⟪v, A v⟫_ℂ).re : ℂ) = ⟪v, A v⟫_ℂ := by
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]

/-- The exact sharp/smooth/spatial input used by the installed form. -/
def correctedGuardedInput (d : Compression x J s) : Op x.H := d.G * d.guard.guardOp * d.P

/-- Strong approximation of the corrected operator by spectral free cuts
and finite corrected rows, with the original guard on both sides. -/
def correctedOperatorPartial (d : Compression x J s) (k : ℕ) : Op x.H :=
  let E := x.F.energy.bounded (cut freq k)
  let T := correctedGuardedInput d
  let L := freeWindow x s.lowχ * T
  c.mass⁻¹ • (d.P.adjoint * E * d.P - T.adjoint * E * T + L.adjoint * E * L) +
    T.adjoint * (∑ j ∈ Finset.range k, correctedOperatorRow d.windows j) * T

private theorem lowWindow_borel (c : Constants) (s : Schedule) :
    IsBoundedBorel (fun t => (s.lowχ (t / c.mass) : ℂ)) := by
  refine ⟨((s.inactive.2.1 0).continuous.measurable.comp
    (measurable_id.div_const c.mass)).complex_ofReal, 1, fun t => ?_⟩
  rw [Complex.norm_real]
  by_cases ht : 0 ≤ t / c.mass
  · have hs := s.inactive.2.2.2.2 _ ht
    have hn : 0 ≤ ∑' j, (s.χ j (t / c.mass))^2 := tsum_nonneg (fun _ => sq_nonneg _)
    rw [hs.tsum_eq] at hn
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using sub_nonneg.mp hn)
  · have hl := s.inactive.2.2.1 _ (by
      have hr : 0 ≤ r s.floor / 2 := by unfold r; positivity
      exact (le_of_not_ge ht).trans hr)
    simp [hl]

private theorem cutMean_tendsto {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    (v : H.E) (hv : v ∈ E.root.domain) :
    Tendsto (fun k => ⟪v, E.bounded (cut freq k) v⟫_ℂ) atTop (𝓝 (rawMean E v : ℂ)) := by
  simp only [boundedDiag E (cutBB freqMeas _)]
  have h := tendsto_integral_of_dominated_convergence (μ := E.law v)
    (F := fun k => cut freq k) (f := freq) id
    (fun k => (cutBB freqMeas k).1.aestronglyMeasurable)
    ((rootDom hE v).mp hv) (fun k => by
      filter_upwards [positiveAE hE v] with e he
      by_cases hb : e ∈ band freq k
      · rw [cut, indicator_of_mem hb, freq, Complex.norm_real, Real.norm_of_nonneg he]
        exact le_rfl
      · rw [cut, indicator_of_notMem hb, norm_zero]
        exact he) (by
      apply ae_of_all
      intro e
      obtain ⟨k, hk⟩ := exists_nat_ge ‖freq e‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (indicator_of_mem (show e ∈ band freq n from hk.trans (by exact_mod_cast hn)) _).symm)
  have he : (∫ e, freq e ∂E.law v) = (rawMean E v : ℂ) := by
    unfold freq rawMean ScalarModel.firstMoment
    rw [integral_complex_ofReal]
    rfl
  rw [he] at h
  exact h

private theorem correctedPartial_diag (d : Compression x J s) {v : x.H.E} (hv : core x v) :
    Tendsto (fun k => ⟪v, correctedOperatorPartial d k v⟫_ℂ) atTop (𝓝 (rawMean d.C v : ℂ)) := by
  let T := correctedGuardedInput d
  let L := freeWindow x s.lowχ
  have hForm := d.form.2.2.2.1 v hv
  change d.P v ∈ x.F.energy.root.domain ∧ T v ∈ x.F.energy.root.domain ∧
    v ∈ d.C.root.domain ∧ HasSum (fun j => if s.floor ≤ j then corrected d.windows j (T v) else 0)
      (rawMean d.C v - freePrice x (d.P v) + freePrice x (T v) - freePrice x (L (T v))) at hForm
  have hE := (freeOrbit x.F c.quantum).positive
  have hL : L (T v) ∈ x.F.energy.root.domain := by
    have hb := lowWindow_borel c s
    have h := boundedPreserves (by fun_prop : Measurable (fun e : ℝ => (Real.sqrt e : ℂ)))
      hb (show Graph x.F.energy.root (T v) (x.F.energy.root ⟨_, hForm.2.1⟩) from ⟨hForm.2.1, rfl⟩)
    exact h.choose
  have hp := cutMean_tendsto x.F.energy hE _ hForm.1
  have ht := cutMean_tendsto x.F.energy hE _ hForm.2.1
  have hl := cutMean_tendsto x.F.energy hE _ hL
  have hs := Complex.continuous_ofReal.continuousAt.tendsto.comp hForm.2.2.2.tendsto_sum_nat
  have h := (((hp.sub ht).add hl).const_mul (c.mass⁻¹ : ℂ)).add hs
  have hlm : (c.mass⁻¹ : ℂ) *
      ((rawMean x.F.energy (d.P v) : ℂ) - (rawMean x.F.energy (T v) : ℂ) +
        (rawMean x.F.energy (L (T v)) : ℂ)) +
      ((rawMean d.C v - freePrice x (d.P v) + freePrice x (T v) - freePrice x (L (T v)) : ℝ) : ℂ) =
        (rawMean d.C v : ℂ) := by
    push_cast
    unfold freePrice
    push_cast
    ring
  rw [hlm] at h
  apply h.congr
  intro k
  simp only [correctedOperatorPartial, add_apply, smul_apply, sub_apply, mul_apply_eq_comp,
    inner_add_right, inner_sub_right, inner_smul_right_eq_smul, ContinuousLinearMap.adjoint_inner_right,
    sum_apply, inner_sum, Complex.real_smul]
  congr 1
  · rw [Complex.ofReal_inv]
  · simp only [Function.comp_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← correctedOperatorRow_diag, selfAdjoint_diag_real _ (correctedOperatorRow_selfAdjoint _ _)]

private theorem projection_eq_larger {v : x.H.E} {n m : ℕ} (hn : n ≤ m)
    (h : x.F.energy.P (Iic (n : ℝ)) v = v) : x.F.energy.P (Iic (m : ℝ)) v = v := by
  have hsubset : Iic (n : ℝ) ⊆ Iic (m : ℝ) := Iic_subset_Iic.mpr (by exact_mod_cast hn)
  have he := x.F.energy.inter (Iic (m : ℝ)) (Iic (n : ℝ)) measurableSet_Iic measurableSet_Iic
  rw [inter_eq_right.mpr hsubset] at he
  simpa only [mul_apply_eq_comp, h] using (DFunLike.congr_fun he v).symm

private def freeCore (x : Realized c) : Submodule ℂ x.H.E where
  carrier := {v | core x v}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro u v ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, by rw [map_add, projection_eq_larger (le_max_left _ _) hn,
      projection_eq_larger (le_max_right _ _) hm]⟩
  smul_mem' := by
    rintro a v ⟨n, hn⟩
    exact ⟨n, by rw [map_smul, hn]⟩

private theorem correctedPartial_pair (d : Compression x J s) (u v : freeCore x) :
    let R := d.C.root.toFun.comp (Submodule.inclusion
      (fun _ h => (d.form.2.2.2.1 _ h).2.2.1))
    Tendsto (fun k => ⟪(u : x.H.E), correctedOperatorPartial d k v⟫_ℂ)
      atTop (𝓝 ⟪R u, R v⟫_ℂ) := by
  intro R
  have h (w : freeCore x) :
      Tendsto (fun k => ⟪(w : x.H.E), correctedOperatorPartial d k w⟫_ℂ)
        atTop (𝓝 ⟪R w, R w⟫_ℂ) := by
    have hr : Graph d.C.root w (R w) := ⟨(d.form.2.2.2.1 _ w.property).2.2.1, rfl⟩
    rw [inner_self_eq_norm_sq_to_K]
    have he := QG.Recognition.rootMoment d.form.1 hr
    rw [← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, he]
    exact correctedPartial_diag d w.property
  have ht := (((h (u+v)).sub (h (u-v))).sub
    (((h (u + Complex.I • v)).sub (h (u - Complex.I • v))).const_mul Complex.I)).div_const 4
  have hLim := polarPair (R u) (R v) (R u) (R v)
  simp only [← map_add, ← map_sub, ← map_smul] at hLim
  rw [← hLim] at ht
  apply ht.congr
  intro k
  simpa only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, map_add, map_sub, map_smul]
    using (polarPair (u : x.H.E) (v : x.H.E) (correctedOperatorPartial d k u)
      (correctedOperatorPartial d k v)).symm

/-- The free terms retain the original first projection, guarded input and
low window. The corrected sum acts only in the guarded input slot. -/
def correctedCompressionValue (d : Compression x J s) (p y l v : x.H.E) : x.H.E :=
  let T := correctedGuardedInput d
  let L := freeWindow x s.lowχ * T
  c.mass⁻¹ • (d.P.adjoint p - T.adjoint y + L.adjoint l) +
    T.adjoint (∑' j, correctedOperatorRow d.windows j (T v))

private theorem correctedPartial_strong (d : Compression x J s) {v p y l z : x.H.E}
    (hp : Graph x.F.energy.operator (d.P v) p)
    (hy : Graph x.F.energy.operator (correctedGuardedInput d v) y)
    (hl : Graph x.F.energy.operator ((freeWindow x s.lowχ * correctedGuardedInput d) v) l)
    (hz : Graph (x.F.energy.power 2) (correctedGuardedInput d v) z) :
    Tendsto (fun k => correctedOperatorPartial d k v) atTop
      (𝓝 (correctedCompressionValue d p y l v)) := by
  let T := correctedGuardedInput d
  let L := freeWindow x s.lowχ * T
  have hp' := ((d.P.adjoint.continuous.tendsto p).comp ((graphCuts _ freqMeas _ _).mp hp))
  have hy' := ((T.adjoint.continuous.tendsto y).comp ((graphCuts _ freqMeas _ _).mp hy))
  have hl' := ((L.adjoint.continuous.tendsto l).comp ((graphCuts _ freqMeas _ _).mp hl))
  have hs := (correctedOperatorRow_summable d.windows hz).1.of_norm
  have ht := (T.adjoint.continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat
  simpa only [correctedOperatorPartial, correctedCompressionValue, add_apply, sub_apply, smul_apply,
    mul_apply_eq_comp, Function.comp_def, sum_apply, T, L] using
    (((hp'.sub hy').add hl').const_smul c.mass⁻¹).add ht

/-- The actual installed corrected compression applied to the original core
column, with the three free terms and the absolutely convergent corrected
series in their original places. -/
theorem correctedCompression_operator_graph_on_core
    (d : Compression x J s) {v p y l z : x.H.E} (hv : core x v)
    (hp : Graph x.F.energy.operator (d.P v) p)
    (hy : Graph x.F.energy.operator (correctedGuardedInput d v) y)
    (hl : Graph x.F.energy.operator ((freeWindow x s.lowχ * correctedGuardedInput d) v) l)
    (hz : Graph (x.F.energy.power 2) (correctedGuardedInput d v) z) :
    Graph d.C.operator v (correctedCompressionValue d p y l v) := by
  apply corrected_compression_graph_of_form_core d ((d.form.2.2.2.1 v hv).2.2.1)
  intro u hu
  have hStrong := correctedPartial_strong d hp hy hl hz
  have hPair := correctedPartial_pair d ⟨u, hu⟩ ⟨v, hv⟩
  have he := tendsto_nhds_unique ((tendsto_const_nhds (x := (u : x.H.E))).inner (𝕜 := ℂ) hStrong) hPair
  have h := congrArg (starRingEnd ℂ) he
  simpa only [inner_conj_symm, LinearMap.comp_apply, Submodule.inclusion_apply,
    LinearPMap.toFun_eq_coe] using h

end QG.Scalar.Geometry
