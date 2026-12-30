import QG.ScalarModel.BlackHoles.SharpGuard
import QG.Scalar.Fields.Occupation.TripleSeries
import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Spectral.Calculus
import QG.Spectral.Compact

/-! A bounded finite-occupation lift of the principal guard's spectral gate. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

private theorem fieldGuard_graph_finiteCount (g : Guard.Cut x s J) {N : ℕ} {z : x.H.E}
    (hz : finiteCount x N z) :
    ∃ y, Graph g.M.operator z y ∧ finiteCount x N y := by
  obtain ⟨μ, _, h⟩ := g.separated.2
  obtain ⟨y, hy, hWave⟩ := h N z hz
  refine ⟨y, hy, (finiteCount_iff N y).mpr ?_⟩
  intro n hn
  have hz₀ := (finiteCount_iff N z).mp hz n hn
  have hTriple := ae_all_iff.mpr fun j => Fields.guardTriples_congr_ae c μ j hz₀
  filter_upwards [hWave n, hTriple] with k hk hTriples
  funext l
  change x.F.wave n y k l = 0
  have hZero (j : ℕ) : Guard.triples c μ j (x.F.wave n z) k l = 0 := by
    rw [congrFun (hTriples j) l]
    simp [Guard.triples, Guard.average]
  have hSum := hk l
  simp only [hZero, mul_zero] at hSum
  exact hSum.unique hasSum_zero

/-- Cutting the input of the bounded reciprocal of the selector gives a
graph lift of the spectral gate on every occupation at most `N`. -/
theorem fieldGuardInverse (g : Guard.Cut x s J) (N : ℕ) :
    ∃ A : Op x.H, ∀ v, x.F.number.P (Iic (N : ℝ)) (A v) = A v ∧
      ∃ y, Graph g.M.operator (A v) y ∧
        ∀ n ≤ N, x.F.wave n y =ᵐ[volume] x.F.wave n (g.M.P (Ici 1) v) := by
  let E := Ici (1 : ℝ)
  have hE : MeasurableSet E := measurableSet_Ici
  let b : ℝ → ℂ := E.indicator (fun e : ℝ => (e : ℂ)⁻¹)
  have hb : IsBoundedBorel b := by
    refine ⟨freqMeas.inv.indicator hE, 1, fun e => ?_⟩
    by_cases he : e ∈ E
    · have he₁ : 1 ≤ e := he
      rw [show b e = (e : ℂ)⁻¹ from indicator_of_mem he _, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans he₁)]
      exact inv_le_one_of_one_le₀ he₁
    · rw [show b e = 0 from indicator_of_notMem he _, norm_zero]
      exact zero_le_one
  have hMul : freq * b = ind E := by
    funext e
    by_cases he : e ∈ E
    · have hne : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((zero_lt_one.trans_le he).ne')
      simp [freq, b, ind, he, hne]
    · simp [b, ind, he]
  let R := g.M.bounded b
  have hRecip (v : x.H.E) : Graph g.M.operator (R v) (g.M.P E v) := by
    change Graph (g.M.mult freq) (g.M.bounded b v) (g.M.P E v)
    apply (graphProduct hb.1 freqMeas (graphBounded g.M hb v)).mpr
    rw [hMul, ← boundedInd g.M hE]
    exact graphBounded g.M (indBB hE) v
  let P := x.F.number.P (Iic (N : ℝ))
  have hP : P * P = P := by
    dsimp only [P]
    rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hFix (z : x.H.E) : finiteCount x N (P z) := DFunLike.congr_fun hP z
  have hSelf : P.adjoint = P := (x.F.number.symm _ measurableSet_Iic).adjoint_eq
  have hSymm : g.M.operator.IsFormalAdjoint g.M.operator := realSymmetric g.M measurable_id
  refine ⟨P * R, fun v => ⟨hFix (R v), ?_⟩⟩
  obtain ⟨y, hy, hyCount⟩ := fieldGuard_graph_finiteCount g (hFix (R v))
  refine ⟨y, hy, ?_⟩
  have hProjected : P y = P (g.M.P E v) := by
    apply ext_inner_right ℂ
    intro z
    obtain ⟨u, hu, huCount⟩ := fieldGuard_graph_finiteCount g (hFix z)
    have hU : P u = u := huCount
    calc
      ⟪P y, z⟫_ℂ = ⟪y, P z⟫_ℂ := by rw [← P.adjoint_inner_left, hSelf]
      _ = ⟪P (R v), u⟫_ℂ := symmetricPair hSymm hy hu
      _ = ⟪R v, u⟫_ℂ := by simpa only [hSelf, hU] using (P.adjoint_inner_left u (R v))
      _ = ⟪g.M.P E v, P z⟫_ℂ := (symmetricPair hSymm (hRecip v) hu).symm
      _ = ⟪P (g.M.P E v), z⟫_ℂ := by rw [← P.adjoint_inner_left, hSelf]
  have hY : y = P (g.M.P E v) := (show P y = y from hyCount).symm.trans hProjected
  intro n hn
  rw [hY]
  have hN : (n : ℝ) ∈ Iic (N : ℝ) := mem_Iic.mpr (Nat.cast_le.mpr hn)
  filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic n (g.M.P E v)] with k hk
  simpa only [ite_eq_left hN] using hk

end QG.Scalar.Scattering
