import QG.Scalar.Scattering.Collision.Angular.MixedPairProjection
import QG.Scalar.Scattering.PairComparison.PairGraphSmall
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! On a bounded energy band the mixed auxiliary evolution is an ordinary
bounded operator exponential. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

theorem mixedPairProjection_finiteCount (u : x.H.E) :
    finiteCount x 2 (mixedPairProjection x u) := (finiteCount_iff 2 _).2 fun n hn => by
  filter_upwards [mixedPairProjection_wave x n u] with k hk
  funext i
  have hi : ¬ mixedPairOccupation i := fun h => (ne_of_gt hn) h.1
  simpa only [ite_eq_right hi, Pi.zero_apply] using hk i

private theorem collision_mixedPair_fixed {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false) {u : x.H.E} (hu : mixedPairProjection x u = u) (t : ℝ) :
    mixedPairProjection x (collision x t u) = collision x t u := by
  rw [← pairCollision_mixedPairProjection x g, hu]

theorem collision_mixedPair_exp {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) {D : ℝ} {u : x.H.E}
    (huD : boundedEnergy x D u) (huP : mixedPairProjection x u = u) (t : ℝ) :
    collision x t u = exp (t • (Complex.I • pairCompression p A hA D 3)) u := by
  let B := pairCompression p A hA D 3
  let U := collisionUnitary x
  have hcount {v : x.H.E} (hP : mixedPairProjection x v = v) : finiteCount x 2 v :=
    hP ▸ mixedPairProjection_finiteCount v
  have hcore {v : x.H.E} (hD : boundedEnergy x D v) (hP : mixedPairProjection x v = v) :
      ∃ w, Graph x.K.operator v w ∧ w = B v := by
    let v' : collisionCoreSubmodule x := ⟨v, 2, D, hD, hcount hP⟩
    let w := x.K.operator ⟨v, g.1 v'.property⟩
    have hg : Graph x.K.operator v w := ⟨g.1 v'.property, rfl⟩
    refine ⟨w, hg, (pairGenerator_core_eq g hA v' hg).trans ?_⟩
    exact (pairCompression_eq_core p A hA v' hD (hcount hP) (by decide : 2 + 1 ≤ 3)).symm
  obtain ⟨w, hg, rfl⟩ := hcore huD huP
  have hB (s : ℝ) : U s (B u) = B (U s u) := by
    have hD : boundedEnergy x D (U s u) := by
      have h := (collision_energy g s (Iic D) measurableSet_Iic u).symm
      simpa only [boundedEnergy, show x.F.energy.P (Iic D) u = u from huD, U] using h
    have hP : mixedPairProjection x (U s u) = U s u := collision_mixedPair_fixed g huP s
    obtain ⟨w, hw, rfl⟩ := hcore hD hP
    exact (graphValue (collisionUnitary_graph hg s) hw.choose).symm.trans
      (graphValue hw hw.choose)
  let V (s : ℝ) : x.H.E := exp (s • (Complex.I • B)) u
  have hV (s : ℝ) : HasDerivAt V (Complex.I • B (V s)) s := by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • B) s
    have he := ((ContinuousLinearMap.apply ℂ x.H.E u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
    simpa only [V, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, mul_apply_eq_comp, smul_apply] using he
  let F (s : ℝ) := U s u - V s
  have hF (s : ℝ) : HasDerivAt F (Complex.I • B (F s)) s := by
    have hu := collisionUnitary_deriv hg s
    change HasDerivAt (fun r => U r u) (Complex.I • U s (B u)) s at hu
    rw [hB] at hu
    simpa only [F, Pi.sub_def, map_sub, smul_sub] using hu.sub (hV s)
  have hnorm (s : ℝ) : HasDerivAt (fun r => ⟪F r, F r⟫_ℂ) 0 s := by
    have hs := ContinuousLinearMap.adjoint_inner_right B (F s) (F s)
    rw [(pairCompression_selfAdjoint p A hA D 3).adjoint_eq] at hs
    change ⟪F s, B (F s)⟫_ℂ = ⟪B (F s), F s⟫_ℂ at hs
    convert (hF s).inner ℂ (hF s) using 1
    simp only [inner_smul_right, inner_smul_left, Complex.conj_I, hs, neg_mul, add_neg_cancel]
  have hzero : U 0 u = u := by
    change x.K.bounded (wave 0) u = u
    rw [waveZero, boundedOne]
  have hf0 : F 0 = 0 := by simp [F, V, hzero]
  have h := is_const_of_deriv_eq_zero (fun s => (hnorm s).differentiableAt)
    (fun s => (hnorm s).deriv) t 0
  rw [hf0, inner_zero_left] at h
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp h)

end QG.Scalar.Scattering
