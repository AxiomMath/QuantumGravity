import QG.Scalar.Laboratory.Communication.Probes.ProbePlane
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral
open private realPlane_memLp from QG.Boson.Removal.Pair.Plane
open private plane_integrable from QG.Scalar.Laboratory.Communication.Probes.ProbePlane

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def partialPlane (K : MomentumPair → ℂ) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  ∫ l, realPlane K (l,k) * f l

private theorem realPlane_swap_mem {K : MomentumPair → ℂ} (hK : MemLp K 2 volume) :
    MemLp (fun p : MomentumPair => realPlane K p.swap) 2
      ((volume : Measure Space3).prod volume) := by
  have h : MemLp (realPlane K) 2 ((volume : Measure Space3).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact realPlane_memLp hK
  exact h.comp_measurePreserving Measure.measurePreserving_swap

private theorem realPlane_rows {K : MomentumPair → ℂ} (hK : MemLp K 2 volume) :
    ∀ᵐ k ∂volume, MemLp (fun l => realPlane K (l,k)) 2 volume := by
  have h := realPlane_swap_mem hK
  filter_upwards [h.aestronglyMeasurable.prodMk_left,
    (h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with k hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

theorem partialPlane_mem {K : MomentumPair → ℂ} (hK : MemLp K 2 volume)
    {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (partialPlane K f) 2 volume := by
  let C := Real.sqrt (∫ l, ‖f l‖ ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hRow : ∀ᵐ k ∂(volume : Measure Space3), MemLp (fun l => f l) 2 volume ∧
      (∫ l, ‖f l‖ ^ 2) ≤ C ^ 2 :=
    ae_of_all _ fun _ => ⟨hf, (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).ge⟩
  have hMeas : AEStronglyMeasurable (fun p : MomentumPair => f p.2)
      ((volume : Measure Space3).prod volume) :=
    hf.aestronglyMeasurable.comp_snd
  refine ((regularPairFibre_contract hMeas (realPlane_swap_mem hK) hC hRow).1).ae_eq
    (Eventually.of_forall fun k => ?_)
  change (∫ l, f l * realPlane K (l,k)) = ∫ l, realPlane K (l,k) * f l
  exact integral_congr_ae (Eventually.of_forall fun l => mul_comm _ _)

theorem partialPlane_pair {K : MomentumPair → ℂ} (hK : MemLp K 2 volume)
    {f g : Space3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ k, partialPlane K f k * g k) = ∫ p, realPlane K p * f p.1 * g p.2 := by
  have hInt : Integrable (fun p : MomentumPair => realPlane K p * f p.1 * g p.2)
      ((volume : Measure Space3).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact plane_integrable hK hf hg
  rw [Measure.volume_eq_prod, integral_prod_symm _ hInt]
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    change (∫ l, realPlane K (l,k) * f l) * g k = ∫ l, realPlane K (l,k) * f l * g k
    rw [integral_mul_const]

theorem partialPlane_real (K : MomentumPair → ℂ) (u : realFrameSpace) (a : Component)
    (k : Space3) :
    conj (partialPlane K (fun l => frameRep u l a) (-k)) =
      partialPlane K (fun l => frameRep u l a) k := by
  unfold partialPlane
  rw [← integral_conj]
  let H (l : Space3) := conj (realPlane K (l,-k) * frameRep u l a)
  change (∫ l, H l) = _
  rw [← (Measure.measurePreserving_neg (volume : Measure Space3)).integral_comp
    (MeasurableEquiv.neg Space3).measurableEmbedding H]
  apply integral_congr_ae
  filter_upwards [(frameRep_real u).2] with l hl
  have hK : conj (realPlane K (-l,-k)) = realPlane K (l,k) := by
    simp [realPlane, reflectLeg, add_comm, map_ofNat]
  have hf : conj (frameRep u (-l) a) = frameRep u l a := congrFun hl a
  change H (-l) = _
  simp only [H, map_mul, hK, hf]

theorem partialPlane_add_smul {K : MomentumPair → ℂ} (hK : MemLp K 2 volume)
    {f g : Space3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (z : ℂ) :
    partialPlane K (f + z • g) =ᵐ[volume] partialPlane K f + z • partialPlane K g := by
  filter_upwards [realPlane_rows hK] with k hk
  have hF : Integrable (fun l => realPlane K (l,k) * f l) volume := hk.integrable_mul hf
  have hG : Integrable (fun l => realPlane K (l,k) * g l) volume := hk.integrable_mul hg
  have hEq :
      (fun l => realPlane K (l,k) * (f + z • g) l) =
        fun l => realPlane K (l,k) * f l + z * (realPlane K (l,k) * g l) := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (∫ l, realPlane K (l,k) * (f + z • g) l) =
    partialPlane K f k + z * partialPlane K g k
  rw [hEq, integral_add hF (hG.const_mul z), integral_const_mul]
  rfl

end QG.Scalar.Measurements.Laboratory.ProbeTerm
