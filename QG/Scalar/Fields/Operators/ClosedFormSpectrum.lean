import QG.Scalar.Fields.Operators.PlateauFit
import QG.Spectral.FormDomain
import QG.Recognition.Vacuum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Reciprocal spectral calculus for densely embedded positive closed forms. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Recognition Spectral

variable {H : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private theorem commute_of_waves (B : Spectrum H) (D : Op H)
    (hD : ∀ t, Commute D (B.bounded (wave t))) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute D (B.bounded f) := by
  apply ContinuousLinearMap.ext
  intro v
  change D (B.bounded f v) = B.bounded f (D v)
  let := B.finite v
  let := B.finite (D v)
  let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  let k : Represents (fromSpectral B).action (D v) (B.law (D v)) := (fromSpectral B).repr (D v)
  rw [boundedEval B hf, boundedEval B hf]
  change D (h.vec f) = k.vec f
  apply (characterTests wave waveBB waveZero waveAdd waveNeg waveDetermines).induction
    (B.law v + B.law (D v)) (fun g => D (h.vec g) = k.vec g)
  · intro t
    have he : D (B.bounded (wave t) v) = B.bounded (wave t) (D v) :=
      DFunLike.congr_fun (hD t).eq v
    rw [boundedEval B (waveBB t), boundedEval B (waveBB t)] at he
    exact he
  · simp [Represents.vec]
  · intro f g hf hg ef eg
    rw [h.add (bbLp _ hf) (bbLp _ hg), k.add (bbLp _ hf) (bbLp _ hg), map_add, ef, eg]
  · intro c f hf ef
    rw [h.smul c (bbLp _ hf), k.smul c (bbLp _ hf), map_smul, ef]
  intro u bu eu hu
  have h₁ := sqMulLimit (Measure.le_add_right (μ := B.law v) le_rfl) bu hf bbOne hu
  have h₂ := sqMulLimit (Measure.le_add_left (μ := B.law (D v)) le_rfl) bu hf bbOne hu
  simp only [mul_one] at h₁ h₂
  exact tendsto_nhds_unique
    (((D.continuous.comp h.iso.continuous).tendsto _ |>.comp h₁).congr eu)
    ((k.iso.continuous.tendsto _).comp h₂)

/-- A dense injective Hilbert-space embedding realizes its positive closed form
by the reciprocal spectral resolution of `JJ*`. Every bounded operator
commuting with `JJ*` commutes with its spectral projections. -/
theorem closedFormSpectrum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {J : V →L[ℂ] H.E} (hi : Function.Injective J) (hd : DenseRange J) :
    ∃ S : Spectrum H, S.operator = formOperator J ∧ S.nonnegative ∧
      S.root.domain = J.range ∧ (∀ u v b, S.form (J u) (J v) b ↔ ⟪u,v⟫_ℂ = b) ∧
      ∀ D : Op H, Commute D (J.comp J.adjoint) →
        ∀ s : Set ℝ, MeasurableSet s → Commute D (S.P s) := by
  let R : Op H := J.comp J.adjoint
  have hRa : IsSelfAdjoint R :=
    (ContinuousLinearMap.isPositive_self_comp_adjoint J).isSelfAdjoint
  have hRi : Function.Injective R :=
    J.self_comp_adjoint_injective_iff.mpr (form_adjoint_injective J hd)
  obtain ⟨B, hB, hphase⟩ := boundedSelfAdjointSpectrum R hRa
  have hRgraph (v w : H.E) : Graph (B.mult freq) v w ↔ R v = w := by
    change Graph B.operator v w ↔ _
    rw [hB, everywhereGraph]
  have hzero (v : H.E) : ∀ᵐ e ∂B.law v, e ≠ 0 := by
    have hproj : B.P {0} v = 0 := by
      apply hRi
      rw [map_zero]
      exact (hRgraph _ _).mp (groundProject B v)
    rw [ae_iff, show {e : ℝ | ¬ e ≠ 0} = {0} by ext e; simp]
    exact (lawZero B (measurableSet_singleton (0 : ℝ)) v).mpr hproj
  let q : ℝ → ℝ := fun e => e⁻¹
  have hq : Measurable q := measurable_inv
  have hf : Measurable (freq ∘ q) := freqMeas.comp hq
  let S : Spectrum H := (marginal B hq).spectral
  have hone (v : H.E) : Graph (B.mult (freq * (freq ∘ q))) v v := by
    refine (graphCongr (g := fun _ => (1 : ℂ)) B (freqMeas.mul hf) measurable_const ?_).mpr ?_
    · filter_upwards [hzero v] with e he
      change (e : ℂ) * ((e⁻¹ : ℝ) : ℂ) = 1
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ he, Complex.ofReal_one]
    · simpa only [one_smul] using graphConst B v (1 : ℂ)
  have he : S.operator = formOperator J := by
    apply graphExt
    intro v w
    rw [formOperator_graph_eq J hd]
    change Graph (S.mult freq) v w ↔ R w = v
    rw [marginalGraph B hq freqMeas]
    constructor
    · intro h
      exact (hRgraph _ _).mp ((graphProduct hf freqMeas h).mpr (hone v))
    · intro hw
      have h := (hRgraph _ _).mpr hw
      apply (graphProduct freqMeas hf h).mpr
      rw [mul_comm]
      exact hone w
  refine ⟨S, he, formOperator_positive hd he, formOperator_root_domain hi hd he,
    formOperator_form hi hd he, ?_⟩
  intro D hD s hs
  change Commute D (B.P (q ⁻¹' s))
  rw [← boundedInd B (hq hs)]
  apply commute_of_waves B D _ (indBB (hq hs))
  intro t
  have hBt : B.bounded (wave t) = exp (((t : ℂ) * Complex.I) • R) :=
    ContinuousLinearMap.ext (hphase t)
  rw [hBt]
  exact (hD.smul_right ((t : ℂ) * Complex.I)).exp_right

/-- A self-adjoint coercive Riesz map defines a positive closed form on the
range of the bounded embedding and gives the exact operator graph there.
Every bounded operator commuting with the two inputs commutes with the
spectral projections. -/
theorem coerciveFormSpectrum (K Q : Op H) (hK : IsSelfAdjoint K)
    (hKi : Function.Injective K) (hKd : DenseRange K)
    (hQ : IsSelfAdjoint Q) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : H.E, c * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re) :
    ∃ S : Spectrum H, S.nonnegative ∧ S.root.domain = K.range ∧
      (∀ x y b, S.form (K x) (K y) b ↔ ⟪x, Q y⟫_ℂ = b) ∧
      (∀ x y, Graph S.operator (K x) y ↔ Q x = K y) ∧
      ∀ D : Op H, Commute D K → Commute D Q →
        ∀ s : Set ℝ, MeasurableSet s → Commute D (S.P s) := by
  have hleft (x : H.E) : ⟪Q x, x⟫_ℂ = ⟪x, Q x⟫_ℂ := hQ.isSymmetric x x
  have hpos : 0 ≤ Q := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hQ, fun x => ?_⟩
    change 0 ≤ (⟪Q x, x⟫_ℂ).re
    rw [hleft]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer x)
  have hQu : IsUnit Q := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map Q
      (c := ⟨c, hc.le⟩) (by exact_mod_cast hc) fun x => ?_
    change ‖x‖ ^ 2 * c ≤ ‖⟪Q x, x⟫_ℂ‖
    rw [mul_comm, hleft]
    exact (hcoer x).trans (Complex.re_le_norm _)
  obtain ⟨U, hU⟩ := (CFC.isUnit_sqrt_iff Q hpos).mpr hQu
  let L : Op H := U
  let M : Op H := ↑U⁻¹
  have hL : L = CFC.sqrt Q := hU
  have hLa : IsSelfAdjoint L := by
    rw [hL]
    exact (CFC.sqrt_nonneg Q).isSelfAdjoint
  have hMa : M.adjoint = M := by
    have hstar : star U = U := Units.ext hLa.star_eq
    change star (↑U⁻¹ : Op H) = ↑U⁻¹
    rw [← Units.coe_star_inv, hstar]
  have hML (x : H.E) : M (L x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun R : Op H => R x) (Units.inv_mul U)
  have hLM (x : H.E) : L (M x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun R : Op H => R x) (Units.mul_inv U)
  have hLL (x : H.E) : L (L x) = Q x := by
    have hsq : L * L = Q := hL.symm ▸ CFC.sqrt_mul_sqrt_self Q hpos
    simpa only [mul_apply_eq_comp] using congrArg (fun R : Op H => R x) hsq
  let J := K.comp M
  have hJx (x : H.E) : J (L x) = K x := by
    change K (M (L x)) = K x
    rw [hML]
  have hJr : J.range = K.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨M y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨L y, hJx y⟩
  have hJi : Function.Injective J := hKi.comp (Function.LeftInverse.injective hLM)
  have hJd : DenseRange J := by
    change Dense (J.range : Set H.E)
    rwa [hJr]
  have hJa : J.adjoint = M.comp K := by
    change (K.comp M).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp, hMa, hK.adjoint_eq]
  obtain ⟨S, he, hnonneg, hdom, hform, hcomm⟩ := closedFormSpectrum hJi hJd
  refine ⟨S, hnonneg, hdom.trans hJr, ?_, ?_, ?_⟩
  · intro x y b
    rw [← hJx x, ← hJx y, hform, ← L.adjoint_inner_right, hLa.adjoint_eq, hLL]
  · intro x y
    rw [he, formOperator_graph_eq J hJd, hJa]
    change K (M (M (K y))) = K x ↔ _
    rw [hKi.eq_iff]
    constructor
    · intro h
      have hh := congrArg (fun t => L (L t)) h
      simpa only [hLM, hLL] using hh.symm
    · intro h
      rw [← h, ← hLL, hML, hML]
  · intro D hDK hDQ
    apply hcomm D
    rw [hJa]
    have hDL : Commute D L := by
      rw [hL, CFC.sqrt_eq_cfc]
      exact (hDQ.symm.cfc_nnreal NNReal.sqrt).symm
    have hDM : Commute D M := hDL.units_inv_right
    exact (hDK.mul_right hDM).mul_right (hDM.mul_right hDK)

end QG.Scalar.Fields
