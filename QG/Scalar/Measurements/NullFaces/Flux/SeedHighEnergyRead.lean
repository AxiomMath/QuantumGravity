import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyMomentum

/-! The literal high read has a closed-radius representative with a uniform derivative bound. -/

noncomputable section

open Filter Matrix Set WithLp QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Block2 ModeIndex angular)
open QG.Canonical.Null (polarB polarM)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private highEnergy_matrix_contDiffAt from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem highEnergy_entry_bound (M : Block2) (i j : Fin 2) : ‖M i j‖ ≤ ‖M‖ :=
  (PiLp.norm_apply_le (toLp 2 (fun l => M i l)) j).trans
    (PiLp.norm_apply_le (toLp 2 (fun k => toLp 2 (fun l => M k l))) i)

private theorem highEnergy_mulVec_bound (M : Block2) (v : Duo) (i : Fin 2) :
    ‖M.mulVec v i‖ ≤ 2*(‖M‖*‖v‖) := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,two_mul]
  exact add_le_add
    (mul_le_mul (highEnergy_entry_bound M i 0) (norm_le_pi_norm v 0) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (highEnergy_entry_bound M i 1) (norm_le_pi_norm v 1) (norm_nonneg _) (norm_nonneg _))

/-- The coefficient of the derivative estimate is independent of the high angular index and the input read. -/
theorem SeedDiamondRawInputs.highEnergy_read (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ModeIndex), 2 ≤ j.degree →
      ∀ (Y : ℝ → Duo) (L : ℝ), 0 ≤ L → Y 0 = 0 →
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Icc 0 D.rim, ‖deriv Y r‖ ≤ L) →
        ∃ F : ℝ → ℝ, F 0 = 0 ∧
          EqOn F (fun r => (Y r - (polarB D (angular j) r).mulVec
            (((polarM D (angular j) r)⁻¹).mulVec (seedPolarMomentum D (angular j) Y r)))
              (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar) (Ioc 0 D.rim) ∧
          ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 F r ∧ ‖deriv F r‖ ≤ C*L := by
  intro D hD
  obtain ⟨A,hA,hAq⟩ := P.highEnergy_momentum hχ hz
  obtain ⟨J,hJ,hJq⟩ := P.highEnergy_correction hχ hz hD
  let σ := ‖(Real.sqrt c.hbar)⁻¹‖
  let C := 1+(1+4*(J*A))*σ
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hC : 1 ≤ C := le_add_of_nonneg_right (by dsimp [σ]; positivity)
  refine ⟨C,hC,?_⟩
  intro j hj Y L hL hY₀ hY hYd
  obtain ⟨G,hG,hEq⟩ := hJq j hj
  obtain ⟨hN₀,hN⟩ := hAq j hj Y L hL hY hYd
  let a := angular j
  let N (r : ℝ) := a⁻¹ • seedPolarMomentum D a Y r
  let i : Fin 2 := if j.type = .polar then 0 else 1
  let F (r : ℝ) := (Y r - (G r).mulVec (N r)) i / Real.sqrt c.hbar
  refine ⟨F, ?_, ?_, ?_⟩
  · dsimp only [F]
    rw [hY₀,show N 0 = 0 from hN₀,Matrix.mulVec_zero,sub_zero]
    exact zero_div _
  · intro r hr
    change F r = (Y r - (polarB D a r).mulVec (((polarM D a r)⁻¹).mulVec
      (seedPolarMomentum D a Y r))) i / Real.sqrt c.hbar
    unfold F
    have hEq' : polarB D a r * (polarM D a r)⁻¹ = a⁻¹ • G r := hEq hr
    rw [Matrix.mulVec_mulVec,hEq',Matrix.smul_mulVec,← Matrix.mulVec_smul]
  · intro r hr
    obtain ⟨hGs,hGn,hGd⟩ := hG r hr
    obtain ⟨hNs,hNn,hNd⟩ := hN r hr
    have hY' := (hY r hr 1).differentiableAt_one.hasDerivAt
    have hG' := hGs.differentiableAt_one.hasDerivAt
    have hN' := hNs.differentiableAt_one.hasDerivAt
    have hRead := (hasDerivAt_pi.mp (hY'.sub (polarHasDerivAt_mulVec hG' hN')) i).div_const (Real.sqrt c.hbar)
    have hGs' := highEnergy_matrix_contDiffAt.mp hGs i
    have hNs' := contDiffAt_pi.mp hNs
    have hCorr : ContDiffAt ℝ 1 (fun s => (G s).mulVec (N s) i) r := by
      change ContDiffAt ℝ 1 (fun s => ∑ k : Fin 2, G s i k * N s k) r
      exact ContDiffAt.sum (fun k _ => (hGs' k).mul (hNs' k))
    refine ⟨(((contDiffAt_pi.mp (hY r hr 1)) i).sub hCorr).div_const _,?_⟩
    have hFormula : deriv F r = (deriv Y r i - ((deriv G r).mulVec (N r) i + (G r).mulVec (deriv N r) i)) /
        Real.sqrt c.hbar := hRead.deriv
    rw [hFormula,div_eq_mul_inv,norm_mul]
    have h1 := mul_le_mul hGd hNn (norm_nonneg _) hJ₀
    have h2 := mul_le_mul hGn hNd (norm_nonneg _) hJ₀
    have hYBound := (norm_le_pi_norm (deriv Y r) i).trans (hYd r hr)
    calc
      _ ≤ (L + (2*(J*(A*L))+2*(J*(A*L))))*σ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine (norm_sub_le _ _).trans (add_le_add hYBound ((norm_add_le _ _).trans ?_))
        exact add_le_add ((highEnergy_mulVec_bound _ _ _).trans
          (mul_le_mul_of_nonneg_left h1 (by norm_num))) ((highEnergy_mulVec_bound _ _ _).trans
          (mul_le_mul_of_nonneg_left h2 (by norm_num)))
      _ ≤ C*L := by
        have h : 0 ≤ L := hL
        dsimp [C]
        nlinarith only [h]

end QG.Scalar.Laboratory
