import QG.Scalar.Scattering.LateTime.Waves.FieldKernelDecay
import QG.Boson.PlaneSquare
import QG.Boson.White
import QG.ScalarModel.Packets

/-! Uniform decay of the two-particle sector against product configurations. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private kernel_conj_memLp kernel_pair_memLp
  from QG.Scalar.Scattering.LateTime.Waves.FieldKernelDecay
open private fibrePhase_measurable fibrePhase_norm
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

local notation "vol3" => (volume : Measure Space3)
local notation "volPair" => (Measure.prod vol3 vol3)

private theorem fieldKernel_sector_phase (c : Constants) (t : ℝ) (p : Space3 × Space3) :
    forward c.hbar t ‖(freeTotal c.hbar ![p.1,p.2]).2‖ =
      cis (-(t * ‖p.1+p.2‖)) := by
  rw [Boson.freeTotal_space, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← smul_add, norm_smul, Real.norm_of_nonneg c.quantum.le]
  unfold forward cis
  congr 1
  push_cast
  field_simp [c.quantum.ne']

private theorem fieldKernel_config_sq (u : realFrameSpace) (hu : ‖u‖ ≤ 1) (i : Component) :
    (∫ k, ‖conj (configuration u k i)‖^2) ≤ 1 := by
  have hnorm : normAmp (configuration u) = ‖u‖ := by
    rw [normAmp, config_pair, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  simp only [Complex.norm_conj]
  exact (component_sq_le i (config_valid u)).trans (by
    rw [hnorm]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hu 2)

/-- The dated two-particle wave pairs to zero uniformly with all ordered
products of two configuration labels of norm at most one. -/
theorem fieldKernel_sector (c : Constants) (out : Bool) {f : Sector 2}
    (hf : ∀ i, MemLp (fun k => f k i) 2 volume) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in times out, ∀ u v : realFrameSpace, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖sectorInner (addSlot (oneBody (configuration u)) (oneBody (configuration v)))
        (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ • f k)‖ ≤ ε := by
  classical
  let N := (Fintype.card (Spins 2) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e.symm volPair volume := (volume_preserving_finTwoArrow Space3).symm e
  let F (i : Spins 2) (p : Space3 × Space3) := f ![p.1,p.2] i
  have hF (i : Spins 2) : MemLp (F i) 2 volPair := (hf i).comp_measurePreserving he
  filter_upwards [eventually_all.mpr fun i : Spins 2 =>
    fieldKernel_decay (hF i) out (ε/N) (div_pos hε hN)] with t ht u v hu hv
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
    _ ≤ ∑ _i : Spins 2, ε/N := Finset.sum_le_sum fun i _ =>
      ht i (U i) (V i) (hU i) (hV i) (fieldKernel_config_sq u hu _) (fieldKernel_config_sq v hv _)
    _ = ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← show N = _ from rfl,
      mul_div_cancel₀ _ hN.ne']

end QG.Scalar.Scattering
