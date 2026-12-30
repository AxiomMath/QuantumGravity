import QG.Scalar.Scattering.Clustering.FieldSplit
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The split-output coefficients in the canonical log-mass rest wave. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass
open private ae_occupationLogMassShell_cartesian from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private measurable_sector_representative measurable_invariant_component
  from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-- Each spin of the rest wave is square-integrable for componentwise Cartesian
L² data. The scalar half-density formula applies before the bounded spin sum. -/
private theorem memLp_splitRestWave (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {g : Sector (2+n)} (hg : ∀ j, MemLp (fun k => g k j) 2 volume) (i : Spins (2+n)) :
    MemLp (fun z : OccupationLogMassSpace n =>
      restWave ϑ z.1.1 z.1.2 (invariant c g) z.2 i) 2 (occupationLogMassProduct n) := by
  obtain ⟨f, hf, hgf⟩ := measurable_sector_representative hg
  have he : (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2 (invariant c g) z.2 i)
      =ᵐ[occupationLogMassProduct n] fun z => restWave ϑ z.1.1 z.1.2 (invariant c f) z.2 i := by
    filter_upwards [ae_occupationLogMassShell_cartesian c ϑ n hgf] with z hz
    unfold occupationLogMassShell at hz
    simp only [restWave, transport, invariant, hz]
  refine MemLp.ae_eq he.symm ?_
  let momentum (z : OccupationLogMassSpace n) := momentumAt ϑ z.1.1 z.2
  let shell := occupationLogMassShell ϑ (n := n)
  let density (z : OccupationLogMassSpace n) : ℂ :=
    halfDensity (2+n) (massAt ϑ z.2) (momentum z).1
  let component (j : Spins (2+n)) (z : OccupationLogMassSpace n) : ℂ :=
    density z * invariant c f (shell z) j
  have hd : Measurable density := by
    unfold density halfDensity momentum momentumAt massAt
    fun_prop
  have hInv (j : Spins (2+n)) : Measurable (fun k => invariant c f k j) :=
    measurable_invariant_component c (hf j)
  have hcomponent (j : Spins (2+n)) :
      MemLp (component j) 2 (occupationLogMassProduct n) := by
    have hm : Measurable (component j) :=
      hd.mul ((hInv j).comp (measurable_occupationLogMassShell ϑ n))
    rw [memLp_two_iff_ofReal_sq hm]
    let F (k : Shell (2+n)) := ENNReal.ofReal (‖invariant c f k j‖ ^ 2)
    let G (k : Shell (2+n)) := ENNReal.ofReal (‖f k j‖ ^ 2)
    have hF : Measurable F := ((hInv j).norm.pow_const 2).ennreal_ofReal
    have hG : Measurable G := ((hf j).norm.pow_const 2).ennreal_ofReal
    calc
      _ = ∫⁻ z, occupationLogMassWeight ϑ z * F (shell z) ∂occupationLogMassProduct n := by
        refine lintegral_congr fun z => ?_
        simp only [component, density, occupationLogMassWeight, momentum, F, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ∫⁻ k, F k ∂occupationPacketMeasure n :=
        lintegral_occupationLogMassProduct_shell ϑ n hF
      _ = ∫⁻ k, ENNReal.ofReal (jac c k ^ 2) * G (c.hbar⁻¹ • k) ∂occupationPacketMeasure n := by
        refine lintegral_congr fun k => ?_
        simp only [F, G, invariant, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ∫⁻ k, G k := lintegral_occupationPacketMeasure_cartesian c n hG
      _ < ⊤ := (memLp_two_iff_ofReal_sq (hf j)).mp
        (MemLp.ae_eq (hgf.mono fun _ hk => congrFun hk j) (hg j))
  have hsum : MemLp (fun z => ∑ j, ‖component j z‖) 2 (occupationLogMassProduct n) :=
    memLp_finsetSum Finset.univ fun j _ => (hcomponent j).norm
  refine hsum.of_le_mul (c := 1) (measurable_occupationRestWave ϑ hInv i).aestronglyMeasurable ?_
  have hnz : ∀ᵐ k ∂occupationPacketMeasure n, ∀ j, k j ≠ 0 :=
    (ae_shell_leg_ne_zero (2+n)).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
        (fun k => ENNReal.ofReal (onShell k))).ae_le
  filter_upwards [(quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hnz] with z hz
  let R := momentum z
  let spin (j : Spins (2+n)) := fixedTotalSpinCoeff (R.1, -R.2) (shell z) j i
  have hR : ((R.1, -R.2) : Four) ∈ futureCone := by
    change ‖-R.2‖ < R.1
    rw [norm_neg]
    exact momentumAt_future ϑ z.1.1 z.2
  have hspin (j : Spins (2+n)) : ‖spin j‖ ≤ 1 :=
    norm_fixedTotalSpinCoeff_le_one hR hz j i
  have hwave : restWave ϑ z.1.1 z.1.2 (invariant c f) z.2 i =
      ∑ j, spin j * component j z := by
    change density z * (∑ j, spin j * invariant c f (shell z) j) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [hwave, one_mul]
  calc
    _ ≤ ∑ j, ‖spin j * component j z‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖component j z‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hspin j)
    _ ≤ ‖∑ j, ‖component j z‖‖ := Real.le_norm_self _

/-- The common reconstructed momenta carry the split phases into every rest spin
with time-independent L² coefficients. -/
theorem SplitOutput.rest {c : Constants} {x : Realized c} {u : ℝ → x.H.E}
    (hu : SplitOutput x u) (ϑ : Cutoff) (n : ℕ) (i : Spins (2+n)) :
    ∃ f : SignedPhasePartition (2+n) → Lp ℂ 2 (occupationLogMassProduct n),
      (∀ p, ¬ IsSplitPartition p → f p = 0) ∧
        ∀ t, ∀ᵐ z ∂occupationLogMassProduct n,
          occupationFockRestLp c ϑ x.F n i (u t) z =
            ∑ p, cis (t * splitGap c p (c.hbar⁻¹ • occupationLogMassShell ϑ z)) * f p z := by
  obtain ⟨_, _, h⟩ := hu
  obtain ⟨g, hg, hWave⟩ := h (2+n)
  let coeff (p : SignedPhasePartition (2+n)) (z : OccupationLogMassSpace n) :=
    restWave ϑ z.1.1 z.1.2 (invariant c (g p)) z.2 i
  have hLp (p : SignedPhasePartition (2+n)) :
      MemLp (coeff p) 2 (occupationLogMassProduct n) :=
    memLp_splitRestWave c ϑ n (hg.finite p) i
  let f (p : SignedPhasePartition (2+n)) := (hLp p).toLp (coeff p)
  have hf (p : SignedPhasePartition (2+n)) :
      f p =ᵐ[occupationLogMassProduct n] coeff p := (hLp p).coeFn_toLp
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    apply Lp.ext
    filter_upwards [hf p, Lp.coeFn_zero ℂ 2 (occupationLogMassProduct n)] with z hz hzero
    rw [hz, hzero]
    simp only [coeff, hg.split p hp, restWave, transport, invariant, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  · intro t
    filter_upwards [occupationFockRestLp_ae c ϑ x.F n i (u t),
      ae_occupationLogMassShell_cartesian c ϑ n (hWave t), ae_all_iff.mpr hf] with z hrest hw hcoeff
    rw [hrest]
    simp only [hcoeff]
    let R := momentumAt ϑ z.1.1 z.2
    let k := occupationLogMassShell ϑ z
    let d : ℂ := halfDensity (2+n) (massAt ϑ z.2) R.1
    let spin (j : Spins (2+n)) := fixedTotalSpinCoeff (R.1, -R.2) k j i
    let phase (p : SignedPhasePartition (2+n)) := cis (t * splitGap c p (c.hbar⁻¹ • k))
    change d * (∑ j, spin j * ((jac c k : ℂ) * x.F.wave (2+n) (u t) (c.hbar⁻¹ • k) j)) =
      ∑ p, phase p * (d * ∑ j, spin j * ((jac c k : ℂ) * g p (c.hbar⁻¹ • k) j))
    rw [hw]
    change d * (∑ j, spin j * ((jac c k : ℂ) * ∑ p, phase p * g p (c.hbar⁻¹ • k) j)) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring

end QG.Scalar.Scattering
