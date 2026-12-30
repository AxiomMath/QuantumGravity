import QG.Cutoffs.NormLimit

/-! Read the true bottom from the raw resolvent at +i when the finite models have the
first, nonnegative floor of the padding construction. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Spectral

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ}

theorem resolventNorm (A : ScalarModel.Oscillator H hbar g s) (ha : 0 ≤ A.bottom) :
    ‖resolvent A‖ = (Real.sqrt (1+A.bottom^2))⁻¹ := by
  have hs : A.raw.IsFormalAdjoint A.raw := by
    have h := LinearPMap.adjoint_isFormalAdjoint A.selfAdjoint.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp A.selfAdjoint] at h
  have hp : 0 < Real.sqrt (1+A.bottom^2) := by positivity
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    let x := resolvent A y
    let z := y + Complex.I • x
    have hg : Graph A.raw x z := rawInverse A y
    have h₁ := normParameter hs hg
    rw [show z - Complex.I • x = y from add_sub_cancel_right _ _] at h₁
    have h₂ : A.bottom * ‖x‖ ≤ ‖z‖ := by
      rcases eq_or_ne x 0 with hx|hx
      · simp [hx]
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
      rw [mul_assoc,← sq,mul_comm ‖z‖]
      have hl : A.bottom * ‖x‖^2 ≤ (⟪x,z⟫_ℂ).re := by
        obtain ⟨hx',hz⟩ := hg
        rw [← hz]
        exact A.lower ⟨x,hx'⟩
      exact hl.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [inv_mul_eq_div, le_div_iff₀ hp]
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), h₁]
    have h := pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg x)) h₂ 2
    rw [mul_pow] at h
    change ‖x‖ ^ 2 * _ ≤ _
    nlinarith
  · have h := (resolvent A).le_opNorm
      (A.bottom • A.dyn.S.vacuum - Complex.I • A.dyn.S.vacuum)
    rw [(rawGraph A _ _).mp A.attained, vacuumNorm] at h
    have he := normParameter hs A.attained
    rw [norm_smul, Real.norm_of_nonneg ha, vacuumNorm, one_pow, mul_one] at he
    rw [inv_le_iff_one_le_mul₀ hp, ← he, Real.sqrt_sq (norm_nonneg _)]
    exact h

theorem bottomFromNorm {ι : Type*} {l : Filter ι} {A : ι → ScalarModel.Oscillator H hbar g s}
    {B : ScalarModel.Oscillator H hbar g s}
    (h : Tendsto (fun i => resolvent (A i)) l (𝓝 (resolvent B)))
    (ha : ∀ᶠ i in l, 0 ≤ (A i).bottom) (hb : 0 ≤ B.bottom) :
    Tendsto (fun i => (A i).bottom) l (𝓝 B.bottom) := by
  have toBottom (M : ScalarModel.Oscillator H hbar g s) (hm : 0 ≤ M.bottom) :
      Real.sqrt ((‖resolvent M‖⁻¹)^2 - 1) = M.bottom := by
    rw [resolventNorm M hm,inv_inv,Real.sq_sqrt (by positivity),
      add_sub_cancel_left,Real.sqrt_sq hm]
  have hz : ‖resolvent B‖ ≠ 0 := by rw [resolventNorm B hb]; positivity
  have ht := (((h.norm.inv₀ hz).pow 2).sub_const 1).sqrt
  rw [toBottom B hb] at ht
  exact ht.congr' (ha.mono fun i hi => toBottom _ hi)

end QG.Cutoffs
