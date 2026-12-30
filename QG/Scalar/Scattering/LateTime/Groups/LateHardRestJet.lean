import QG.Scalar.Scattering.Radial.RadialHardChart
import QG.Scalar.Scattering.LateTime.Groups.PairSource

/-! Uniform log-mass jets of smooth external packets on compact hard charts. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private RadialChart radialShell restLegDomain isOpen_restLegDomain
  radialSpinCoefficient contDiffAt_radialShell contDiffOn_radialSpinCoefficient
  restWave_eq_radialSpin_sum from QG.Scalar.Scattering.Radial.RadialHardChart
open private compact_finite_family_bound from QG.Scalar.Scattering.LateTime.Groups.PairSource

/-- The zeroth and first log-mass jets are uniform over the packet family,
every spin, and the prescribed compact chart with nonzero rest legs. -/
theorem late_hard_rest_jet {c : Constants} (ϑ : Cutoff) {n : ℕ} {P : Set (Shell n)}
    {F : Set (Sector n)} (hF : SmoothPackets c F P) {S : Set ((Space3 × Shell n) × ℝ)}
    (hS : IsCompact S) (hlegs : ∀ z ∈ S, ∀ l, z.1.2 l ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ F, ∀ z ∈ S, ∀ i : Spins n,
      ‖restWave ϑ z.1.1 z.1.2 u z.2 i‖ ≤ C ∧
      ‖deriv (fun y => restWave ϑ z.1.1 z.1.2 u y i) z.2‖ ≤ C := by
  let R := radialShell ϑ (n := n)
  let b := radialSpinCoefficient ϑ (n := n)
  let e : RadialChart n := (0, 1)
  have hdom : S ⊆ restLegDomain n := hlegs
  have hopen := isOpen_restLegDomain n
  have hR : ContDiffOn ℝ ∞ R (restLegDomain n) :=
    fun _ hz => (contDiffAt_radialShell ϑ hz).contDiffWithinAt
  have hb (i j : Spins n) : ContDiffOn ℝ ∞ (b i j) (restLegDomain n) :=
    contDiffOn_radialSpinCoefficient ϑ i j
  let coeffJet (ij : Spins n × Spins n) (z : RadialChart n) :=
    (b ij.1 ij.2 z, fderiv ℝ (b ij.1 ij.2) z e)
  have hc (ij : Spins n × Spins n) : ContinuousOn (coeffJet ij) S :=
    ((hb ij.1 ij.2).continuousOn.prodMk
      (((hb ij.1 ij.2).continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply
        continuousOn_const)).mono hdom
  obtain ⟨A, hA, hCoeffJet⟩ := compact_finite_family_bound hS coeffJet hc
  have hB (i j : Spins n) (z : RadialChart n) (hz : z ∈ S) :
      ‖b i j z‖ ≤ A ∧ ‖fderiv ℝ (b i j) z e‖ ≤ A :=
    ⟨(norm_fst_le (coeffJet (i,j) z)).trans (hCoeffJet (i,j) z hz),
      (norm_snd_le (coeffJet (i,j) z)).trans (hCoeffJet (i,j) z hz)⟩
  obtain ⟨D₀, hD₀⟩ := hS.exists_bound_of_continuousOn
    (((hR.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply
      (continuousOn_const (c := e))).mono hdom)
  let D := max 0 D₀
  have hD : 0 ≤ D := le_max_left _ _
  obtain ⟨B₀, h₀⟩ := hF.2 0
  obtain ⟨B₁, h₁⟩ := hF.2 1
  let M₀ := max 0 B₀
  let M₁ := max 0 B₁
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hM₁ : 0 ≤ M₁ := le_max_left _ _
  let T := A * M₀ + A * (M₁ * D)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨Fintype.card (Spins n) * T, mul_nonneg (Nat.cast_nonneg _) hT, ?_⟩
  intro u hu z hz i
  let U (j : Spins n) (p : Shell n) := u p j
  have hU₀ (j : Spins n) : ‖U j (R z)‖ ≤ M₀ := by
    apply le_trans _ (le_max_right 0 B₀)
    simpa only [norm_iteratedFDeriv_zero] using h₀ u hu j (R z)
  have hU₁ (j : Spins n) : ‖fderiv ℝ (U j) (R z)‖ ≤ M₁ := by
    apply le_trans _ (le_max_right 0 B₁)
    simpa only [norm_iteratedFDeriv_one] using h₁ u hu j (R z)
  let g : ℝ → RadialChart n := fun y => (z.1,y)
  have hg : HasDerivAt g e z.2 := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have hdR : HasDerivAt (fun y => R (g y)) (fderiv ℝ R z e) z.2 := by
    have hr : HasFDerivAt R (fderiv ℝ R z) z :=
      ((contDiffAt_radialShell ϑ (hdom hz)).differentiableAt (by simp)).hasFDerivAt
    exact hr.comp_hasDerivAt z.2 hg
  have hdb (j : Spins n) : HasDerivAt (fun y => b i j (g y)) (fderiv ℝ (b i j) z e) z.2 := by
    have hd := ((hb i j z (hdom hz)).contDiffAt (hopen.mem_nhds (hdom hz))).differentiableAt
      (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt z.2 hg
  have hdU (j : Spins n) : HasDerivAt (fun y => U j (R (g y)))
      (fderiv ℝ (U j) (R z) (fderiv ℝ R z e)) z.2 := by
    have hv : HasFDerivAt (U j) (fderiv ℝ (U j) (R z)) (R z) :=
      (((hF.1 u hu).2.2 j 1).differentiable (by norm_num) (R z)).hasFDerivAt
    exact hv.comp_hasDerivAt z.2 hdR
  let J (j : Spins n) :=
    fderiv ℝ (b i j) z e * U j (R z) +
      b i j z * fderiv ℝ (U j) (R z) (fderiv ℝ R z e)
  have hEq (y : ℝ) : restWave ϑ z.1.1 z.1.2 u y i = ∑ j, b i j (g y) * U j (R (g y)) :=
    restWave_eq_radialSpin_sum ϑ u i (g y)
  have hDeriv : HasDerivAt (fun y => restWave ϑ z.1.1 z.1.2 u y i) (∑ j, J j) z.2 := by
    simp_rw [hEq]
    exact HasDerivAt.fun_sum (fun j _ => (hdb j).mul (hdU j))
  constructor
  · rw [restWave_eq_radialSpin_sum ϑ u i z]
    calc
      _ ≤ ∑ j, ‖b i j z * U j (R z)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Spins n, T := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact (mul_le_mul (hB i j z hz).1 (hU₀ j) (norm_nonneg _) hA).trans
          (le_add_of_nonneg_right (mul_nonneg hA (mul_nonneg hM₁ hD)))
      _ = _ := by simp
  · rw [hDeriv.deriv]
    calc
      _ ≤ ∑ j, ‖J j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Spins n, T := by
        apply Finset.sum_le_sum
        intro j _
        have hDir : ‖fderiv ℝ R z e‖ ≤ D := (hD₀ z hz).trans (le_max_right _ _)
        have hJet : ‖fderiv ℝ (U j) (R z) (fderiv ℝ R z e)‖ ≤ M₁ * D :=
          ((fderiv ℝ (U j) (R z)).le_opNorm _).trans
            (mul_le_mul (hU₁ j) hDir (norm_nonneg _) hM₁)
        apply (norm_add_le _ _).trans
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul (hB i j z hz).2 (hU₀ j) (norm_nonneg _) hA)
          (mul_le_mul (hB i j z hz).1 hJet (norm_nonneg _) hA)
      _ = _ := by simp

end QG.Scalar.Scattering
