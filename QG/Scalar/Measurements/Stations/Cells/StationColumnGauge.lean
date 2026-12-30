import QG.Scalar.Geometry.Flow.SignedParameterIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A smooth rotation along the diagonal characteristics of the polar system. -/

noncomputable section

open Matrix Set MeasureTheory
open QG.Scalar.Geometry.Dirichlet (contDiffOn_signedParameterIntegral)
open scoped ContDiff Interval Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "P" => ℝ × ℝ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ

theorem stationColumnGauge {A : P → N} (hA : ContDiff ℝ ∞ A) (hSkew : ∀ p, (A p)ᵀ = -A p) :
    ∃ O : P → N, ContDiff ℝ ∞ O ∧ (∀ p, (O p)ᵀ * O p = 1 ∧ O p * (O p)ᵀ = 1) ∧
      ∀ p, fderiv ℝ O p (1,1) = (2:ℝ) • (A p * O p) := by
  let J : N := !![0, -1; 1, 0]
  have hGenerator (p : P) : A p = A p 1 0 • J := by
    have h00 : A p 0 0 = 0 := by
      have h := congrFun (congrFun (hSkew p) 0) 0
      change A p 0 0 = -A p 0 0 at h
      linarith
    have h11 : A p 1 1 = 0 := by
      have h := congrFun (congrFun (hSkew p) 1) 1
      change A p 1 1 = -A p 1 1 at h
      linarith
    have h01 : A p 0 1 = -A p 1 0 := congrFun (congrFun (hSkew p) 1) 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, h00, h11, h01]
  let entry : N →ₗ[ℝ] ℝ :=
    { toFun := fun B => B 1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hEntry : ContDiff ℝ ∞ (fun p => A p 1 0) :=
    entry.toContinuousLinearMap.contDiff.comp hA
  -- In these coordinates the first component is constant along the characteristic.
  let g (q : P) := 2 * A (q.1 + q.2, q.2) 1 0
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul (hEntry.comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd))
  let phase (p : P) := ∫ r in (0:ℝ)..p.2, g (p.1 - p.2, r)
  have hPhase : ContDiff ℝ ∞ phase := by
    apply contDiff_infty.mpr
    intro n
    rw [← contDiffOn_univ]
    exact contDiffOn_signedParameterIntegral
      (f := fun q : P × ℝ => g (q.1.1 - q.1.2, q.2)) (J := univ)
      isOpen_univ isOpen_univ ordConnected_univ
      ((hg.of_le (by simp)).comp
        ((contDiff_fst.fst.sub contDiff_fst.snd).prodMk contDiff_snd)).contDiffOn
      contDiff_const.contDiffOn contDiff_snd.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
  let rot (θ : ℝ) : N := Real.cos θ • (1 : N) + Real.sin θ • J
  have hRot : ContDiff ℝ ∞ rot :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hJ : J * J = -(1 : N) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two]
  have hRotDeriv (θ : ℝ) : HasDerivAt rot (J * rot θ) θ := by
    have h := ((Real.hasDerivAt_cos θ).smul_const (1 : N)).add
      ((Real.hasDerivAt_sin θ).smul_const J)
    have hValue : J * rot θ = (-Real.sin θ) • (1 : N) + Real.cos θ • J := by
      simp [rot, mul_add, hJ, neg_smul, add_comm]
    rw [hValue]
    exact h
  refine ⟨rot ∘ phase, hRot.comp hPhase, ?_, ?_⟩
  · intro p
    change (rot (phase p))ᵀ * rot (phase p) = 1 ∧ rot (phase p) * (rot (phase p))ᵀ = 1
    have hEntries (θ : ℝ) : rot θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rot, J, Matrix.one_fin_two]
    have hOrth (θ : ℝ) : (rot θ)ᵀ * rot θ = 1 := by
      rw [hEntries]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two] <;>
        nlinarith [Real.sin_sq_add_cos_sq θ]
    exact ⟨hOrth (phase p), mul_eq_one_comm.mp (hOrth (phase p))⟩
  · intro p
    let line (r : ℝ) : P := (p.1 - p.2 + r, r)
    have hLine : HasDerivAt line (1, 1) p.2 := by
      have h : HasDerivAt line (0 + 1, 1) p.2 :=
        ((hasDerivAt_const p.2 (p.1 - p.2)).add (hasDerivAt_id' p.2)).prodMk
          (hasDerivAt_id' p.2)
      simpa only [zero_add] using h
    have hAt : line p.2 = p := by
      apply Prod.ext
      · exact sub_add_cancel p.1 p.2
      · rfl
    have hSlice : Continuous (fun r => g (p.1 - p.2, r)) :=
      hg.continuous.comp (continuous_const.prodMk continuous_id)
    have hIntegral := intervalIntegral.integral_hasDerivAt_right
      (hSlice.intervalIntegrable 0 p.2) (hSlice.stronglyMeasurableAtFilter volume (𝓝 p.2))
      hSlice.continuousAt
    have hAlong : HasDerivAt (phase ∘ line) (2 * A p 1 0) p.2 := by
      simpa [Function.comp_def, phase, line, g, add_sub_cancel_right, sub_add_cancel] using hIntegral
    have hRotationAlong :=
      (hRotDeriv (phase p)).scomp_of_eq p.2 hAlong (congrArg phase hAt.symm)
    have hFrechet := ((hRot.comp hPhase).differentiable (by simp) p).hasFDerivAt
    calc
      fderiv ℝ (rot ∘ phase) p (1,1) =
          (2 * A p 1 0) • (J * rot (phase p)) :=
        (hFrechet.comp_hasDerivAt_of_eq p.2 hLine hAt.symm).unique hRotationAlong
      _ = (2:ℝ) • (A p * (rot ∘ phase) p) := by
        change _ = (2:ℝ) • (A p * rot (phase p))
        conv_rhs => rw [hGenerator p, smul_mul_assoc, smul_smul]

end QG.Scalar.Measurements.Stations
