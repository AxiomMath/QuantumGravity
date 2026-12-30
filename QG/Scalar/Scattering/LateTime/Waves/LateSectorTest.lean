import QG.Scalar.Scattering.LateTime.Waves.FieldKernelSector

/-! The finite-date sector test from scalar Cartesian tests on each spin. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private kernel_conj_memLp kernel_pair_memLp
  from QG.Scalar.Scattering.LateTime.Waves.FieldKernelDecay
open private fibrePhase_measurable fibrePhase_norm
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion
open private fieldKernel_sector_phase fieldKernel_config_sq
  from QG.Scalar.Scattering.LateTime.Waves.FieldKernelSector

local notation "vol3" => (volume : Measure Space3)
local notation "volPair" => (Measure.prod vol3 vol3)

/-- Componentwise Cartesian kernel bounds give the product-configuration
test at the same date, paying the finite number of spin components. -/
theorem late_sector_test (c : Constants) (t : ℝ) {f : Sector 2}
    (hf : ∀ i, MemLp (fun k => f k i) 2 volume) {ε : ℝ}
    (h : ∀ (i : Spins 2) (u v : Space3 → ℂ),
      MemLp u 2 volume → MemLp v 2 volume →
      (∫ x, ‖u x‖^2) ≤ 1 → (∫ y, ‖v y‖^2) ≤ 1 →
      ‖∫ p : Space3 × Space3,
        cis (-(t * ‖p.1 + p.2‖)) * f ![p.1,p.2] i * (u p.1 * v p.2) ∂volPair‖ ≤ ε) :
    ∀ u v : realFrameSpace, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖sectorInner (addSlot (oneBody (configuration u)) (oneBody (configuration v)))
        (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ • f k)‖ ≤
      (Fintype.card (Spins 2) : ℝ) * ε := by
  classical
  let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e.symm volPair volume := (volume_preserving_finTwoArrow Space3).symm e
  let F (i : Spins 2) (p : Space3 × Space3) := f ![p.1,p.2] i
  have hF (i : Spins 2) : MemLp (F i) 2 volPair := (hf i).comp_measurePreserving he
  intro u v hu hv
  let U (i : Spins 2) (x : Space3) := conj (configuration u x (i 0))
  let V (i : Spins 2) (x : Space3) := conj (configuration v x (i 1))
  have hU (i : Spins 2) : MemLp (U i) 2 vol3 := kernel_conj_memLp ((config_valid u).1 _)
  have hV (i : Spins 2) : MemLp (V i) 2 vol3 := kernel_conj_memLp ((config_valid v).1 _)
  let G (i : Spins 2) (p : Space3 × Space3) := cis (-(t * ‖p.1+p.2‖)) * F i p
  have hG (i : Spins 2) : MemLp (G i) 2 volPair := by
    refine (hF i).congr_norm ((fibrePhase_measurable
      ((measurable_fst.add measurable_snd).norm.const_mul t).neg).aestronglyMeasurable.mul
      (hF i).aestronglyMeasurable) (.of_forall fun p => ?_)
    dsimp only [G]
    rw [norm_mul, fibrePhase_norm, one_mul]
  let I (i : Spins 2) (p : Space3 × Space3) := G i p * (U i p.1 * V i p.2)
  have hI (i : Spins 2) : Integrable (I i) volPair :=
    (hG i).integrable_mul (kernel_pair_memLp (hU i) (hV i))
  have hPair : sectorInner (addSlot (oneBody (configuration u)) (oneBody (configuration v)))
      (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ • f k) =
      ∑ i, ∫ p, I i p ∂volPair := by
    unfold sectorInner
    rw [← he.integral_comp' (fun k : Shell 2 =>
      ∑ i, conj (addSlot (oneBody (configuration u)) (oneBody (configuration v)) k i) *
        (forward c.hbar t ‖(freeTotal c.hbar k).2‖ • f k) i),
      ← integral_finsetSum _ (fun i _ => hI i)]
    apply integral_congr_ae
    exact .of_forall fun p => Finset.sum_congr rfl fun i _ => by
      change conj (configuration u p.1 (i 0) * configuration v p.2 (i 1)) *
        (forward c.hbar t ‖(freeTotal c.hbar ![p.1,p.2]).2‖ * f ![p.1,p.2] i) = I i p
      rw [map_mul, fieldKernel_sector_phase]
      exact mul_comm _ _
  rw [hPair]
  calc
    _ ≤ ∑ i, ‖∫ p, I i p ∂volPair‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Spins 2, ε := Finset.sum_le_sum fun i _ =>
      h i (U i) (V i) (hU i) (hV i) (fieldKernel_config_sq u hu _) (fieldKernel_config_sq v hv _)
    _ = (Fintype.card (Spins 2) : ℝ) * ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Scattering
