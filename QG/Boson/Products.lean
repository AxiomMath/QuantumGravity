import QG.Boson.Sectors
import QG.Boson.Vacuum

/-! The transverse amplitude subspace, its sesquilinear pairing and
factorization of Lebesgue sector integrals. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate
namespace QG.Boson
open ScalarModel

variable {f g u : Amp} {n : ℕ}

theorem amplitude_add (hf : Amplitude f) (hg : Amplitude g) : Amplitude (f + g) := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), ?_⟩
  filter_upwards [hf.2, hg.2] with k hfk hgk using screen_add hfk hgk

theorem amplitude_smul (z : ℂ) (hf : Amplitude f) : Amplitude (z • f) := by
  refine ⟨fun i => (hf.1 i).const_smul z, ?_⟩
  filter_upwards [hf.2] with k hfk using screen_smul z hfk

theorem amplitude_neg (hf : Amplitude f) : Amplitude (-f) := by
  simpa using amplitude_smul (-1) hf

theorem amplitude_integrable (hf : Amplitude f) (hg : Amplitude g) :
    Integrable (fun k => ∑ i, conj (f k i) * g k i) volume :=
  integrable_finsetSum _ fun i _ => (hf.1 i).star.integrable_mul (hg.1 i)

theorem pair_add_left (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) :
    pairAmp (f + g) u = pairAmp f u + pairAmp g u := by
  simp only [pairAmp, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  exact integral_add (amplitude_integrable hf hu) (amplitude_integrable hg hu)

theorem pair_add_right (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) :
    pairAmp u (f + g) = pairAmp u f + pairAmp u g := by
  simp only [pairAmp, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact integral_add (amplitude_integrable hu hf) (amplitude_integrable hu hg)

theorem pair_smul_left (z : ℂ) (f g : Amp) : pairAmp (z • f) g = conj z * pairAmp f g := by
  simp only [pairAmp, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul]

theorem pair_smul_right (z : ℂ) (f g : Amp) : pairAmp f (z • g) = z * pairAmp f g := by
  simp only [pairAmp, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    integral_const_mul]

theorem pair_conj (f g : Amp) : conj (pairAmp f g) = pairAmp g f := by
  rw [pairAmp, ← integral_conj]
  simp only [map_sum, map_mul, starRingEnd_self_apply, pairAmp, mul_comm]

theorem sector_integrable {v w : Sector n} (hv : ∀ i, MemLp (fun k => v k i) 2 volume)
    (hw : ∀ i, MemLp (fun k => w k i) 2 volume) :
    Integrable (fun k => ∑ i, conj (v k i) * w k i) volume :=
  integrable_finsetSum _ fun i _ => (hv i).star.integrable_mul (hw i)

theorem product_mem {f : Fin n → Amp} (hf : ∀ j, Amplitude (f j)) (i : Spins n) :
    MemLp (fun k => productSector f k i) 2 volume := by
  have hm : AEStronglyMeasurable (fun k => productSector f k i) volume := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun j _ => ?_
    exact ((hf j).1 (i j)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [productSector, norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure Space3))
    (f := fun j k => ‖f j k (i j)‖ ^ 2) fun j => ((hf j).1 (i j)).integrable_norm_pow (by decide)

theorem product_inner (f g : Fin n → Amp) :
    sectorInner (productSector f) (productSector g) = ∏ j, pairAmp (f j) (g j) := by
  unfold sectorInner pairAmp
  rw [← integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => Space3)
    (fun j k => ∑ a, conj (f j k a) * g j k a)]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [productSector, map_prod, ← Finset.prod_mul_distrib]
  simpa using Finset.sum_prod_piFinset (Finset.univ : Finset Component)
    (fun j a => conj (f j (k j) a) * g j (k j) a)

end QG.Boson
