import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.Radial.RadialSpectator

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private SpectatorRest restBaseVolume spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator

private theorem measurable_lateSpinCoeff (ϑ : Cutoff) (m n : ℕ) (k i : Spins (2+m)) :
    Measurable (fun z : SpectatorRest m n =>
      fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i) := by
  unfold fixedTotalSpinCoeff
  apply Finset.measurable_prod
  intro l _
  rcases hk : k l with ⟨a,b⟩ | u <;> rcases hi : i l with ⟨d,e⟩ | v <;>
    simp only [componentTransport, measurable_const]
  unfold screenTransport boostTo nullVec invariantMass minkowski momentumAt massAt
  fun_prop

private theorem ae_lateSpinPull_massShell (m n : ℕ) :
    ∀ᵐ z ∂spectatorRestVolume m n, massShell z.1.2.2 := by
  let base := (volume : Measure (Shell n)).prod (restBaseVolume m)
  have hbase : ∀ᵐ z ∂restBaseVolume m, massShell z.2 :=
    (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure Space3)) (ν := occupationRestMeasure m)).ae
      (ae_occupationRestMeasure_massShell m)
  have hspect : ∀ᵐ z ∂base, massShell z.2.2 :=
    (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure (Shell n))) (ν := restBaseVolume m)).ae hbase
  exact (Measure.quasiMeasurePreserving_fst (μ := base) (ν := (volume : Measure ℝ))).ae hspect

private theorem memLp_lateSpinPull (ϑ : Cutoff) (m n : ℕ) (k i : Spins (2+m))
    (b : Lp ℂ 2 (spectatorRestVolume m n)) :
    MemLp (fun z => star (fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i) * b z)
      2 (spectatorRestVolume m n) := by
  let coefficient (z : SpectatorRest m n) :=
    fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i
  let f (z : SpectatorRest m n) := conj (coefficient z) * b z
  have hm : Measurable (fun z => conj (coefficient z)) :=
    Complex.continuous_conj.measurable.comp (measurable_lateSpinCoeff ϑ m n k i)
  have hMeas : AEStronglyMeasurable f (spectatorRestVolume m n) :=
    hm.aestronglyMeasurable.mul (Lp.memLp b).aestronglyMeasurable
  have hBound : ∀ᵐ z ∂spectatorRestVolume m n, ‖f z‖ ≤ 1 * ‖b z‖ := by
    filter_upwards [ae_lateSpinPull_massShell m n] with z hz
    have hc : ‖coefficient z‖ ≤ 1 :=
      norm_fixedTotalSpinCoeff_le_one (P := momentumAt ϑ z.1.2.1 z.2) (p := z.1.2.2)
        (momentumAt_future ϑ z.1.2.1 z.2) hz.1 k i
    simp only [f, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  change MemLp f 2 (spectatorRestVolume m n)
  exact (Lp.memLp b).of_le_mul (c := 1) hMeas hBound

def lateSpinPull (ϑ : Cutoff) (m n : ℕ) (k i : Spins (2+m))
    (b : Lp ℂ 2 (spectatorRestVolume m n)) : Lp ℂ 2 (spectatorRestVolume m n) :=
  (memLp_lateSpinPull ϑ m n k i b).toLp
    (fun z => star (fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i) * b z)

theorem lateSpinPull_ae (ϑ : Cutoff) (m n : ℕ) (k i : Spins (2+m))
    (b : Lp ℂ 2 (spectatorRestVolume m n)) :
    ∀ᵐ z ∂spectatorRestVolume m n,
      lateSpinPull ϑ m n k i b z =
        star (fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i) * b z :=
  (memLp_lateSpinPull ϑ m n k i b).coeFn_toLp

theorem lateSpinPull_inner (ϑ : Cutoff) (m n : ℕ) (i : Spins (2+m))
    (y : Spins (2+m) → Lp ℂ 2 (spectatorRestVolume m n))
    (a b : Lp ℂ 2 (spectatorRestVolume m n))
    (ha : ∀ᵐ z ∂spectatorRestVolume m n,
      a z = ∑ k, fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 k i * y k z) :
    ⟪a,b⟫_ℂ = ∑ k, ⟪y k,lateSpinPull ϑ m n k i b⟫_ℂ := by
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun k _ => L2.integrable_inner (𝕜 := ℂ)
    (y k) (lateSpinPull ϑ m n k i b))]
  apply integral_congr_ae
  filter_upwards [ha, ae_all_iff.mpr fun k => lateSpinPull_ae ϑ m n k i b] with z hz hpull
  rw [hz]
  simp only [RCLike.inner_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpull k, map_mul]
  ac_rfl

end QG.Scalar.Scattering
