import QG.Scalar.BlackHoles.Records.Outgoing.HousingHaarPacket
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Four smooth antipodal pairs in the physical hard eight-scalar sector. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped BigOperators Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Scalar.Binding
open QG.Scalar.Binding.BindingInternalRotation (spatial)
open QG.Scalar.Records.HousingHaar (shell)
open private HousingHaar.scalar_rest_fixed from QG.Scalar.BlackHoles.Records.Outgoing.HousingHaarPacket

private def unitBump {E : Type*} [Norm E] (z : E) : ℝ :=
  Real.smoothTransition ((4 / 3) * (1 - ‖z‖ ^ 2))

private theorem unitBump_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (unitBump : E → ℝ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

private theorem unitBump_nonneg {E : Type*} [Norm E] (z : E) : 0 ≤ unitBump z :=
  Real.smoothTransition.nonneg _

private theorem unitBump_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E)
    (hz : 1 ≤ ‖z‖) : unitBump z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (norm_nonneg z)])

private theorem unitBump_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    unitBump (0 : E) = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The radial bump on a single hard leg of the pair. -/
def legBump (c : Constants) (t δ : ℝ) (k : Space3) : ℝ :=
  unitBump ((frequency c k - t / 8) / δ)

/-- The second bump is on the sum of the pair's physical momenta. -/
def pairMomentumBump (c : Constants) (δ : ℝ) (k l : Space3) : ℝ :=
  unitBump ((c.length / δ) • (k + l))

private theorem legBump_support {c : Constants} {t δ : ℝ} (hδ : 0 < δ) {k : Space3}
    (hk : legBump c t δ k ≠ 0) : |frequency c k - t / 8| < δ := by
  by_contra! h
  apply hk
  exact unitBump_zero _ (by rw [Real.norm_eq_abs, abs_div, abs_of_pos hδ]; exact (le_div_iff₀ hδ).mpr (by simp [h]))

private theorem pairMomentumBump_support {c : Constants} {δ : ℝ} (hδ : 0 < δ) {k l : Space3}
    (hk : pairMomentumBump c δ k l ≠ 0) : ‖c.length • (k + l)‖ < δ := by
  by_contra! h
  apply hk
  have hl : 0 ≤ c.length := Real.sqrt_nonneg _
  apply unitBump_zero
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hl hδ.le), div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
  simpa only [norm_smul, Real.norm_of_nonneg hl] using h

private theorem legBump_smooth (c : Constants) {t δ : ℝ} (hδ : 0 < δ) (ht : δ < t / 8) :
    ContDiff ℝ ∞ (legBump c t δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    have hc : Continuous (frequency c) := continuous_const.mul continuous_norm
    have hnear : ∀ᶠ z in 𝓝 (0 : Space3), frequency c z < t / 8 - δ :=
      hc.continuousAt (isOpen_Iio.mem_nhds (by simpa [frequency] using sub_pos.mpr ht))
    apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℝ)))
    filter_upwards [hnear] with z hz
    by_contra hne
    have hbound := (abs_lt.mp (legBump_support hδ hne)).1
    linarith
  · have hf : ContDiffAt ℝ ∞ (frequency c) k :=
      contDiffAt_const.mul (contDiffAt_norm ℝ hk)
    exact unitBump_smooth.contDiffAt.comp k ((hf.sub contDiffAt_const).div_const δ)

private def orderedProfile (c : Constants) (t δ : ℝ) (k : Shell 8) : ℝ :=
  ∏ a : Fin 4, let left := k (Fin.castAdd 4 a)
                let right := k (Fin.natAdd 4 a)
                legBump c t δ left * legBump c t δ right * pairMomentumBump c δ left right

/-- Bosonic symmetrization of the product of the four smooth pair bumps. -/
def profile (c : Constants) (t δ : ℝ) (k : Shell 8) : ℝ :=
  ∑ π : Equiv.Perm (Fin 8), orderedProfile c t δ (k ∘ π)

theorem profile_smooth (c : Constants) {t δ : ℝ} (hδ : 0 < δ) (ht : δ < t / 8) :
    ContDiff ℝ ∞ (profile c t δ) := by
  have hord : ContDiff ℝ ∞ (orderedProfile c t δ) := by
    apply contDiff_prod
    intro a _
    have hl := contDiff_apply ℝ Space3 (n := ∞) (Fin.castAdd 4 a : Fin 8)
    have hr := contDiff_apply ℝ Space3 (n := ∞) (Fin.natAdd 4 a : Fin 8)
    exact (((legBump_smooth c hδ ht).comp hl).mul ((legBump_smooth c hδ ht).comp hr)).mul
      (unitBump_smooth.comp ((hl.add hr).const_smul (c.length / δ)))
  apply ContDiff.sum
  intro π _
  exact hord.comp (contDiff_pi.mpr fun a => contDiff_apply ℝ Space3 (π a))

private theorem orderedProfile_nonneg (c : Constants) (t δ : ℝ) (k : Shell 8) :
    0 ≤ orderedProfile c t δ k :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (unitBump_nonneg _) (unitBump_nonneg _)) (unitBump_nonneg _)

theorem profile_perm (c : Constants) (t δ : ℝ) (π : Equiv.Perm (Fin 8)) (k : Shell 8) :
    profile c t δ (k ∘ π) = profile c t δ k := by
  unfold profile
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun ρ : Equiv.Perm (Fin 8) => orderedProfile c t δ (k ∘ ρ))

theorem profile_rotate (c : Constants) (t δ : ℝ) (A : VacancySO3) (k : Shell 8) :
    profile c t δ (shell A k) = profile c t δ k := by
  unfold profile
  refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun a _ => ?_
  have hp : ‖(c.length / δ) •
      (shell A k (π (Fin.castAdd 4 a)) + shell A k (π (Fin.natAdd 4 a)))‖ =
      ‖(c.length / δ) • (k (π (Fin.castAdd 4 a)) + k (π (Fin.natAdd 4 a)))‖ := by
    change ‖(c.length / δ) •
      (spatial A (k (π (Fin.castAdd 4 a))) + spatial A (k (π (Fin.natAdd 4 a))))‖ = _
    rw [← map_add, ← map_smul, LinearIsometryEquiv.norm_map]
  simp only [Function.comp_apply, legBump, HousingHaar.frequency_shell, pairMomentumBump, unitBump, hp]

private theorem orderedProfile_support {c : Constants} {t δ : ℝ} (hδ : 0 < δ)
    {k : Shell 8} (hk : orderedProfile c t δ k ≠ 0) (a : Fin 4) :
    |frequency c (k (Fin.castAdd 4 a)) - t / 8| < δ ∧
      |frequency c (k (Fin.natAdd 4 a)) - t / 8| < δ ∧
      ‖c.length • (k (Fin.castAdd 4 a) + k (Fin.natAdd 4 a))‖ < δ := by
  let f (j : Fin 4) := legBump c t δ (k (Fin.castAdd 4 j)) *
    legBump c t δ (k (Fin.natAdd 4 j)) *
    pairMomentumBump c δ (k (Fin.castAdd 4 j)) (k (Fin.natAdd 4 j))
  have hprod : (∏ j, f j) ≠ 0 := hk
  have ha : f a ≠ 0 := Finset.prod_ne_zero_iff.mp hprod a (Finset.mem_univ a)
  have hp : legBump c t δ (k (Fin.castAdd 4 a)) *
      legBump c t δ (k (Fin.natAdd 4 a)) ≠ 0 := left_ne_zero_of_mul ha
  exact ⟨legBump_support hδ (left_ne_zero_of_mul hp),
    legBump_support hδ (right_ne_zero_of_mul hp),
    pairMomentumBump_support hδ (right_ne_zero_of_mul ha)⟩

private theorem profile_nonzero_term {c : Constants} {t δ : ℝ} {k : Shell 8}
    (hk : profile c t δ k ≠ 0) :
    ∃ π : Equiv.Perm (Fin 8), orderedProfile c t δ (k ∘ π) ≠ 0 := by
  unfold profile at hk
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact ⟨π, hπ⟩

/-- A nonzero symmetrized coefficient has a pairing with momentum
error less than one width in each pair and radial error less than one
width on each leg. -/
theorem profile_support {c : Constants} {t δ : ℝ} (hδ : 0 < δ) {k : Shell 8}
    (hk : profile c t δ k ≠ 0) :
    (∀ j, |frequency c (k j) - t / 8| < δ) ∧
    ∃ π : Equiv.Perm (Fin 8), ∀ a : Fin 4,
      ‖c.length • (k (π (Fin.castAdd 4 a)) + k (π (Fin.natAdd 4 a)))‖ < δ := by
  obtain ⟨π, hp⟩ := profile_nonzero_term hk
  have hs := orderedProfile_support hδ hp
  constructor
  · have hj : ∀ j : Fin (4 + 4), |frequency c ((k ∘ π) j) - t / 8| < δ := by
      intro j
      -- The index belongs to the first or second leg of a pair.
      refine Fin.addCases (m := 4) (n := 4) (motive := fun i => |frequency c ((k ∘ π) i) - t / 8| < δ)
        (fun a => (hs a).1) (fun a => (hs a).2.1) j
    intro j
    have he := hj (π.symm j)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at he
  · exact ⟨π, fun a => (hs a).2.2⟩

private theorem profile_compact (c : Constants) {t δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (profile c t δ) := by
  let radius := (t / 8 + δ) / c.length
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Shell 8) radius) fun k hk => ?_
  by_contra hne
  apply hk
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
  intro j
  exact (le_div_iff₀ hc).mpr (by linarith only
    [(abs_lt.mp ((profile_support hδ hne).1 j)).2, show frequency c (k j) = ‖k j‖ * c.length from mul_comm _ _])

private theorem profile_nonzero (c : Constants) {t δ : ℝ} (hδ : 0 < δ) (ht : δ < t / 8) :
    ¬ (fun k => (profile c t δ k : ℂ)) =ᵐ[volume] 0 := by
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let e : Space3 := EuclideanSpace.single (0 : Fin 3) (t / 8 / c.length)
  have he : frequency c e = t / 8 := by
    rw [frequency, show ‖e‖ = ‖t / 8 / c.length‖ from PiLp.norm_single 2 (fun _ => ℝ) _ _,
      Real.norm_of_nonneg (div_nonneg (by linarith) hc.le)]
    field_simp
  let k : Shell 8 := fun j => Fin.addCases (motive := fun _ => Space3)
    (fun _ : Fin 4 => e) (fun _ : Fin 4 => -e) j
  have hk : orderedProfile c t δ k = 1 := by
    unfold orderedProfile
    refine Finset.prod_eq_one fun a _ => ?_
    have hn : frequency c (-e) = frequency c e := by simp [frequency]
    simp only [k, Fin.addCases_left, Fin.addCases_right, legBump, pairMomentumBump,
      hn, he, sub_self, zero_div, add_neg_cancel, smul_zero, unitBump_one, mul_one]
  have hpos : 0 < profile c t δ k := by
    apply lt_of_lt_of_le zero_lt_one
    calc
      1 = orderedProfile c t δ k := hk.symm
      _ ≤ profile c t δ k := by
        unfold profile
        let f (π : Equiv.Perm (Fin 8)) := orderedProfile c t δ (k ∘ π)
        change f (Equiv.refl (Fin 8)) ≤ ∑ π, f π
        exact Finset.single_le_sum (f := f)
          (fun π _ => orderedProfile_nonneg c t δ (k ∘ π)) (Finset.mem_univ (Equiv.refl (Fin 8)))
  intro hz
  have heq := Measure.eq_of_ae_eq hz
    (Complex.continuous_ofReal.comp (profile_smooth c hδ ht).continuous) continuous_const
  exact (Complex.ofReal_ne_zero.mpr hpos.ne') (congrFun heq k)

/-- Physical normalization uses the eight-particle Fock measure. This is
the smooth packet before its common dilation and quadratic phase. -/
theorem exists_normalized (x : Realized c) {t δ : ℝ} (hδ : 0 < δ) (ht : δ < t / 8) :
    ∃ (v : x.H.E) (α : ℝ), 0 < α ∧ ‖v‖ = 1 ∧
      (∀ j, j ≠ 8 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave 8 v =ᵐ[volume] vacancyScalarSector (fun k => (α : ℂ) * (profile c t δ k : ℂ)) ∧
      ∀ (A : Lorentz), A.L (1, 0) = (1, 0) → x.F.boost A v = v := by
  let f (k : Shell 8) : ℂ := profile c t δ k
  have hfcont : Continuous f := Complex.continuous_ofReal.comp (profile_smooth c hδ ht).continuous
  have hf : MemLp f 2 volume := hfcont.memLp_of_hasCompactSupport
    ((profile_compact c hδ).comp_left Complex.ofReal_zero)
  obtain ⟨v, hw, hz⟩ := vacancyFock_singleSector x.F
    (vacancyScalarSector_valid hf (fun π k => congrArg Complex.ofReal (profile_perm c t δ π k)))
  have hv : v ≠ 0 := by
    intro hv₀
    have he := (vacancyFock_pairing x.F hw hw hz).trans (vacancyScalarSector_L2 hf hf)
    rw [hv₀, inner_zero_left] at he
    have hzLp : hf.toLp f = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp he.symm
    have hz' := hf.coeFn_toLp
    rw [hzLp] at hz'
    exact profile_nonzero c hδ ht (hz'.symm.trans (Lp.coeFn_zero ℂ 2 volume))
  let α : ℝ := ‖v‖⁻¹
  let z := (α : ℂ) • v
  have hα : 0 < α := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hnorm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let S := RowTableSpectrum.sectors x
  have hother (j : ℕ) (hj : j ≠ 8) : x.F.wave j z =ᵐ[volume] 0 := by
    filter_upwards [S.wave_smul j (α : ℂ) v, hz j hj] with k h₁ h₂
    change x.F.wave j z k = (α : ℂ) • x.F.wave j v k at h₁
    rw [h₁, h₂, Pi.zero_apply, smul_zero]
  have hwave : x.F.wave 8 z =ᵐ[volume] vacancyScalarSector (fun k => (α : ℂ) * f k) := by
    filter_upwards [S.wave_smul 8 (α : ℂ) v, hw] with k h₁ h₂
    change x.F.wave 8 z k = (α : ℂ) • x.F.wave 8 v k at h₁
    rw [h₁, h₂]
    funext σ
    by_cases hσ : σ = vacancyScalarSpin 8 <;> simp [vacancyScalarSector, hσ]
  exact ⟨z, α, hα, hnorm, hother, hwave, HousingHaar.scalar_rest_fixed hwave hother
    (fun A k => congrArg (fun d : ℝ => (α : ℂ) * (d : ℂ)) (profile_rotate c t δ A k))⟩

end QG.Scalar.Records.SmoothOutgoingHard
