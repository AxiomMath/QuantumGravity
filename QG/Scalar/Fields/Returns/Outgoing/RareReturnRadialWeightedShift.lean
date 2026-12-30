import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftTranslate
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialAdjustedLocal

/-! Arbitrary-column homogeneous bounds for the installed bounded factors. -/

noncomputable section
open NormedSpace ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Recognition QG.Spectral

open private fockEnergy_nonnegative graph_smul_pair
  from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private rareReturn_graph_tsum from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

variable {c : Constants} {x : Realized c}

private theorem rareReturn_exp_of_graph_bound {H : Hilbert} (G : PartialOp H)
    (hG : G.IsClosed) (A : Op H) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ {u w}, Graph G u w → ∃ z, Graph G (A u) z ∧ ‖z‖ ≤ C * ‖w‖)
    {u w : H.E} (hw : Graph G u w) :
    ∃ z, Graph G (exp A u) z ∧ ‖z‖ ≤ Real.exp C * ‖w‖ := by
  have hpow (n : ℕ) : ∃ z, Graph G ((A^n) u) z ∧ ‖z‖ ≤ C^n * ‖w‖ := by
    induction n with
    | zero => exact ⟨w, by simpa only [pow_zero, one_apply_eq_self] using hw, by simp⟩
    | succ n ih =>
      obtain ⟨v, hv, hn⟩ := ih
      obtain ⟨z, hz, hb⟩ := hA hv
      refine ⟨z, by rwa [pow_succ', mul_apply_eq_comp], hb.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hn hC
  choose z hz hn using hpow
  let k (n : ℕ) := (n.factorial : ℝ)⁻¹
  have hexp : HasSum (fun n : ℕ => k n • (A^n : Op H)) (exp A) := by
    simpa only [expSeries_apply_eq, k] using expSeries_hasSum_exp (𝕂 := ℝ) A
  have hu : HasSum (fun n => k n • (A^n) u) (exp A u) := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℂ H.E u).hasSum hexp
  have hCsum : HasSum (fun n : ℕ => C^n * k n * ‖w‖) (Real.exp C * ‖w‖) := by
    simpa only [k, div_eq_mul_inv, Real.exp_eq_exp_ℝ] using (expSeries_div_hasSum_exp C).mul_right ‖w‖
  have hnorm (n : ℕ) : ‖k n • z n‖ ≤ C^n * k n * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by dsimp only [k]; positivity), mul_comm (C^n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn n) (by dsimp only [k]; positivity)
  have hs := hCsum.summable.of_nonneg_of_le (fun n => norm_nonneg (k n • z n)) hnorm
  refine ⟨∑' n, k n • z n, ?_, ?_⟩
  · rw [← hu.tsum_eq]
    apply rareReturn_graph_tsum hG hu.summable hs.of_norm
    intro n
    exact_mod_cast graph_smul_pair (hz n) (k n : ℂ)
  · exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hnorm hCsum.summable).trans_eq hCsum.tsum_eq)

/-- Both signed hard-shift orbits preserve every positive homogeneous graph
for arbitrary input vectors, with an exponential in the absolute parameter. -/
theorem rareReturn_hardShift_flow_preserves_homogeneous {B q : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass/2) (hq : 0 < q) (t : ℝ) {u w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w) :
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
      ((hardShiftGatedFlow hB hsmall).run t u) z ∧
      ‖z‖ ≤ Real.exp ((2 : ℝ)^q * (|t| * ‖hardShiftGatedSkew (x := x) hB hsmall‖)) * ‖w‖ := by
  let A : Op x.H := t • hardShiftGatedSkew hB hsmall
  have hA {d : ℝ} {v : x.H.E} (hv : boundedEnergy x d v) : boundedEnergy x (2*d) (A v) := by
    obtain ⟨h₁, h₂⟩ := rareReturn_hardShift_gated_boundedEnergy hB hsmall hv
    change x.F.energy.P (Set.Iic (2*d)) _ = _ at h₁ h₂ ⊢
    let R := hardShiftGatedRaising (x := x) hB hsmall
    change x.F.energy.P (Set.Iic (2*d)) (t • (R v - R.adjoint v)) = t • (R v - R.adjoint v)
    rw [map_smul_of_tower, map_sub, h₁, h₂]
  rw [hardShiftGatedFlow_apply]
  have hn : ‖A‖ = |t| * ‖hardShiftGatedSkew (x := x) hB hsmall‖ := by
    rw [show A = t • hardShiftGatedSkew hB hsmall from rfl, norm_smul, Real.norm_eq_abs]
  rw [← hn]
  exact rareReturn_exp_of_graph_bound _ (multClosed _ (radialFockEnergySymbol_measurable 0 q)) A
    (mul_nonneg (by positivity) (norm_nonneg _))
    (rareReturn_homogeneous_of_transfer _ (fockEnergy_nonnegative x.F) A (by norm_num) hq
      (fun _ _ _ hv => hA hv)) hw

/-- The bounded adjusted column preserves the positive homogeneous graph
at the actual energy-transfer ratio of the installed gate. -/
theorem rareReturn_adjusted_preserves_homogeneous {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B q : ℝ} (G : LowerClockGatedOperator p A ϑ d B)
    (hq : 0 < q) {u w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w) :
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (G.op u) z ∧
      ‖z‖ ≤ ((Real.exp 1)^q * ‖G.op‖) * ‖w‖ :=
  rareReturn_homogeneous_of_transfer _ (fockEnergy_nonnegative x.F) G.op (Real.exp_pos _) hq
    (fun _ _ _ hv => rareReturn_adjusted_boundedEnergy_all G hv) hw

end QG.Scalar.Fields
