import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerVacuumThinning
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitZeroBlock

/-! A positive common transmission leaves the undamped eigenmodes of
the coherent vacuum block unchanged. -/

noncomputable section

open Filter Matrix Set WithLp
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private unitary_mulVec_norm diagonal_norm_sq_defect from QG.Scalar.BlackHoles.Microscopic.Partners.VisitZeroBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At positive transmission, an eigenvector which retains its norm
under the thinned return also retains it under the original return,
with the same eigenvalue. -/
theorem partnerReturn_eigenvector_of_nondecay (c : ι → ℝ)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hc : ∀ i, c i ∈ Icc 0 1) {τ : ℝ} (hτ : τ ∈ Ioc 0 1)
    {z : ℂ} {v : ι → ℂ} (hz : 1 ≤ ‖z‖)
    (hv : contactZeroBlock (fun i => partnerResidual (c i) τ) U *ᵥ v = z • v) :
    contactZeroBlock c U *ᵥ v = z • v := by
  let b (i : ι) := partnerResidual (c i) τ
  let y := U *ᵥ v
  let Db := Matrix.diagonal (fun i => (b i : ℂ))
  let Dc := Matrix.diagonal (fun i => (c i : ℂ))
  have hτ' : τ ∈ Icc 0 1 := ⟨hτ.1.le,hτ.2⟩
  have hnorm : ‖toLp 2 (Db *ᵥ y)‖ = ‖z‖ * ‖toLp 2 y‖ := by
    rw [← unitary_mulVec_norm (Matrix.transpose_mem_unitaryGroup_iff.mpr hU),
      show Uᵀ *ᵥ (Db *ᵥ y) = contactZeroBlock b U *ᵥ v from by
        simp only [contactZeroBlock, Db, y, mulVec_mulVec, mul_assoc],
      hv]
    change ‖z • toLp 2 v‖ = ‖z‖ * ‖toLp 2 (U *ᵥ v)‖
    rw [norm_smul, unitary_mulVec_norm hU]
  have hd := diagonal_norm_sq_defect b y
  change ‖toLp 2 y‖ ^ 2 - ‖toLp 2 (Db *ᵥ y)‖ ^ 2 = _ at hd
  have hterm (i : ι) : 0 ≤ (1 - b i ^ 2) * ‖y i‖ ^ 2 := by
    have hcs : 0 ≤ 1 - c i ^ 2 := by
      nlinarith [mul_nonneg (hc i).1 (sub_nonneg.mpr (hc i).2)]
    have hb : 1 - b i ^ 2 = τ * (1 - c i ^ 2) := by
      dsimp [b]
      rw [partnerResidual_sq _ hτ']
      ring
    rw [hb]
    exact mul_nonneg (mul_nonneg hτ.1.le hcs) (sq_nonneg _)
  have hsum : (∑ i, (1 - b i ^ 2) * ‖y i‖ ^ 2) = 0 := by
    have hle : ‖toLp 2 y‖ ≤ ‖toLp 2 (Db *ᵥ y)‖ := by
      rw [hnorm]
      exact le_mul_of_one_le_left (norm_nonneg _) hz
    exact le_antisymm (hd ▸ sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2))
      (Finset.sum_nonneg fun i _ => hterm i)
  have hD : Dc *ᵥ y = Db *ᵥ y := by
    ext i
    simp only [Dc, Db, mulVec_diagonal]
    by_cases hi : c i = 1
    · have hb : b i = 1 := by simp [b, partnerResidual, hi]
      rw [hi, hb]
    · have hstrict : 0 < 1 - b i ^ 2 := by
        have hpos : 0 < 1 - c i ^ 2 := by
          nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne (hc i).2 hi))
            (show 0 < 1 + c i by linarith [(hc i).1])]
        change 0 < 1 - partnerResidual (c i) τ ^ 2
        rw [partnerResidual_sq _ hτ']
        nlinarith [mul_pos hτ.1 hpos]
      have hle := Finset.single_le_sum (f := fun j => (1 - b j ^ 2) * ‖y j‖ ^ 2)
        (fun j _ => hterm j) (Finset.mem_univ i)
      rw [hsum] at hle
      have hy : y i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (le_antisymm hle (hterm i))).resolve_left hstrict.ne'))
      simp [hy]
  rw [show contactZeroBlock c U *ᵥ v = Uᵀ *ᵥ (Dc *ᵥ y) from by
    simp only [contactZeroBlock, Dc, y, mulVec_mulVec, mul_assoc], hD]
  simpa only [contactZeroBlock, Db, y, b, mulVec_mulVec, mul_assoc] using hv

/-- The unthinned vacuum decay suffices for strict spectral decay with
any strictly positive transmission at the same fixed finite level. -/
theorem partnerReturn_power_decay_of_unthinned [Nonempty ι] (c : ι → ℝ)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hc : ∀ i, c i ∈ Icc 0 1) {τ : ℝ} (hτ : τ ∈ Ioc 0 1)
    (hdecay : Tendsto (fun n : ℕ => ‖contactZeroBlock c U ^ n‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖contactZeroBlock (fun i => partnerResidual (c i) τ) U ^ n‖)
      atTop (𝓝 0) := by
  let T := contactZeroBlock (fun i => partnerResidual (c i) τ) U
  have hsp : ∀ z ∈ spectrum ℂ T, ‖z‖ < 1 := by
    intro z hz
    by_contra! hz'
    have hlin : z ∈ spectrum ℂ T.toLin' := by simpa only [Matrix.spectrum_toLin'] using hz
    obtain ⟨v,hv,hv₀⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hlin).exists_hasEigenvector
    have hv' : T *ᵥ v = z • v := Module.End.mem_eigenspace_iff.mp hv
    have hbase := partnerReturn_eigenvector_of_nondecay c U hU hc hτ hz' hv'
    have hpow (n : ℕ) : (contactZeroBlock c U ^ n) *ᵥ v = z ^ n • v := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hbase, smul_smul, pow_succ]
    obtain ⟨n, hn⟩ := (hdecay.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
    have hbound := (contactZeroBlock c U ^ n).l2_opNorm_mulVec (toLp 2 v)
    change ‖toLp 2 ((contactZeroBlock c U ^ n) *ᵥ v)‖ ≤ _ at hbound
    rw [hpow] at hbound
    change ‖z ^ n • toLp 2 v‖ ≤ _ at hbound
    rw [norm_smul, norm_pow] at hbound
    have hp : 0 < ‖toLp 2 v‖ := norm_pos_iff.mpr (fun h => hv₀ (by
      have h' := congrArg WithLp.ofLp h
      exact h'))
    have hn' : ‖contactZeroBlock c U ^ n‖ * ‖toLp 2 v‖ < ‖toLp 2 v‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hn hp
    exact (not_le_of_gt hn')
      ((le_mul_of_one_le_left hp.le (one_le_pow₀ hz')).trans hbound)
  obtain ⟨r, hr, hbound⟩ := visitMatrix_power_decay T hsp
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)

end QG.Scalar.Microscopic
