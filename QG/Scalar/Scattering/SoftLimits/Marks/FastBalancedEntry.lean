import QG.Canonical.RadialForms
import QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedSchur
import QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryContraction
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! The balanced conserving-entry estimate on arbitrary Cartesian L² columns. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem emptySpectator_snd {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] :
    MeasurePreserving (Prod.snd : Shell 0 × Y → Y) ((volume : Measure (Shell 0)).prod μ) μ := by
  rw [Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0)]
  exact measurePreserving_snd

private theorem emptySpectator_mk {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] :
    MeasurePreserving (Prod.mk (Fin.elim0 : Shell 0) : Y → Shell 0 × Y) μ
      ((volume : Measure (Shell 0)).prod μ) := by
  refine ⟨measurable_const.prodMk measurable_id, ?_⟩
  rw [Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0), Measure.dirac_prod]

private theorem emptySpectator_integral {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] (f : Y → ℝ) :
    (∫ z : Shell 0 × Y, f z.2 ∂(volume : Measure (Shell 0)).prod μ) = ∫ y, f y ∂μ :=
  ((emptySpectator_mk μ).integral_comp (measurableEmbedding_prodMk_left (Fin.elim0 : Shell 0))
    (fun z => f z.2)).symm

private theorem spinIntegral_le_sector {n : ℕ} {f : Sector n}
    (hf : ∀ i, MemLp (fun k => f k i) 2 volume) (i : Spins n) :
    (∫ k, ‖f k i‖^2) ≤ (sectorInner f f).re := by
  rw [sectorInner_diag_re, integral_finsetSum _ (fun j _ => (hf j).integrable_norm_pow (by decide))]
  exact Finset.single_le_sum (f := fun j : Spins n => ∫ k, ‖f k j‖^2)
    (fun j _ => integral_nonneg fun k => sq_nonneg ‖f k j‖) (Finset.mem_univ i)

/-- A pointwise mass-balanced price on conserving momenta controls the
original conserving integral. The constant is uniform over kernels and
columns for the fixed arities. Column norms use Cartesian volume and the
finite spin sum. -/
theorem exists_balanced_entry_price {c : Constants} {x : Realized c} (p : Packets x)
    (a b : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : KernelRS (2+a) (2+b)) (B : ℝ), 0 ≤ B →
      (∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => K z.1 z.2 i j)) →
      (∀ u v, total u = total v → ∀ i j, ‖K u v i j‖ * invariantMass (total u)^(a+b) ≤ B) →
      ∀ (u : Sector (2+a)) (v : Sector (2+b)),
        (∀ i, MemLp (fun k => cartesian c u k i) 2 volume) →
        (∀ j, MemLp (fun k => cartesian c v k j) 2 volume) →
        RadialForms.readable p K u v ∧
          ‖RadialForms.entry p K u v‖ ≤ C * B * normSector (cartesian c u) * normSector (cartesian c v) := by
  let W := Real.sqrt ((occupationRestMeasure b univ).toReal) *
    Real.sqrt ((occupationRestMeasure a univ).toReal)
  let C := (Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b)) * W
  refine ⟨C, by unfold C W; positivity, ?_⟩
  intro K B hB hK hPoint u v hu hv
  let μ := p.measure (2+a) (2+b)
  let : SigmaFinite μ := conservation_sigmaFinite (p.coarea (2+a) (2+b) (by omega) (by omega))
  let L := ENNReal.ofReal B * occupationRestMeasure b univ
  let R := ENNReal.ofReal B * occupationRestMeasure a univ
  have hL : L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  let F (i : Spins (2+a)) (j : Spins (2+b)) (z : Shell (2+a) × Shell (2+b)) :=
    conj (v z.2 j) * K z.1 z.2 i j * u z.1 i
  have hPair (i : Spins (2+a)) (j : Spins (2+b)) :
      Integrable (F i j) μ ∧ (∫ z, ‖F i j z‖ ∂μ) ≤
        W * B * normSector (cartesian c u) * normSector (cartesian c v) := by
    have h := lowerClock_compensatedActiveEntry (n := 0) p (by omega) (by omega) K i j
      (hK i j) (ordinaryMassBalance a b) (measurable_ordinaryMassBalance a b)
      (positive_ordinaryMassBalance a b) hL hR
      (activeWeightedMarginals_of_balanced_pointwise p a b K i j (hK i j) hB
        (fun k l hkl => hPoint k l hkl i j))
      (fun _ => u) (fun _ => v)
      ((hu i).comp_measurePreserving (emptySpectator_snd volume))
      ((hv j).comp_measurePreserving (emptySpectator_snd volume))
    refine ⟨(emptySpectator_mk μ).integrable_comp_of_integrable h.1, ?_⟩
    have hInt := h.2
    change (∫ z : Shell 0 × (Shell (2+a) × Shell (2+b)), ‖F i j z.2‖
        ∂(volume : Measure (Shell 0)).prod μ) ≤
      Real.sqrt (L.toReal * ∫ z : Shell 0 × Shell (2+a), ‖cartesian c u z.2 i‖^2
        ∂(volume : Measure (Shell 0)).prod volume) *
      Real.sqrt (R.toReal * ∫ z : Shell 0 × Shell (2+b), ‖cartesian c v z.2 j‖^2
        ∂(volume : Measure (Shell 0)).prod volume) at hInt
    rw [emptySpectator_integral μ (fun z => ‖F i j z‖),
      emptySpectator_integral volume (fun k => ‖cartesian c u k i‖^2),
      emptySpectator_integral volume (fun k => ‖cartesian c v k j‖^2)] at hInt
    refine hInt.trans ?_
    calc
      _ ≤ Real.sqrt (L.toReal * (sectorInner (cartesian c u) (cartesian c u)).re) *
          Real.sqrt (R.toReal * (sectorInner (cartesian c v) (cartesian c v)).re) :=
        mul_le_mul
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (spinIntegral_le_sector hu i) ENNReal.toReal_nonneg))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (spinIntegral_le_sector hv j) ENNReal.toReal_nonneg))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt B)^2 * (W * normSector (cartesian c u) * normSector (cartesian c v)) := by
        simp only [L, R, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
          Real.sqrt_mul (mul_nonneg hB ENNReal.toReal_nonneg), Real.sqrt_mul hB, W, normSector]
        ring
      _ = _ := by rw [Real.sq_sqrt hB]; ring
  have hI (i : Spins (2+a)) : Integrable (fun z => ∑ j, F i j z) μ :=
    integrable_finsetSum _ fun j _ => (hPair i j).1
  refine ⟨integrable_finsetSum _ (fun i _ => hI i), ?_⟩
  change ‖∫ z, ∑ i, ∑ j, F i j z ∂μ‖ ≤ _
  rw [integral_finsetSum _ (fun i _ => hI i)]
  have hSum (i : Spins (2+a)) : (∫ z, ∑ j, F i j z ∂μ) = ∑ j, ∫ z, F i j z ∂μ :=
    integral_finsetSum _ (fun j _ => (hPair i j).1)
  simp_rw [hSum]
  calc
    _ ≤ ∑ i, ∑ j, ‖∫ z, F i j z ∂μ‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Spins (2+a), ∑ _j : Spins (2+b),
        W * B * normSector (cartesian c u) * normSector (cartesian c v) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (norm_integral_le_integral_norm _).trans (hPair i j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring

end QG.Scalar.Scattering
