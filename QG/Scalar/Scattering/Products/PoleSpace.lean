import QG.Scalar.Scattering.Products.SingleRange
import QG.Scalar.Scattering.PhaseSpace.Timelike
import QG.Scalar.Scattering.Products.WaveSymmetry

/-! The nonzero null spectral projection on a realization. The one-particle
identification fixes its entire range once it agrees on single amplitudes. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}

private theorem ae_free_null_iff (c : Constants) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume,
      (0 < (freeTotal c.hbar k).1 ∧ (freeTotal c.hbar k).1 = ‖(freeTotal c.hbar k).2‖) ↔ n = 1 := by
  rcases n with _ | _ | n
  · simp [freeTotal]
  · have hnonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    have hEval : MeasurePreserving (fun p : Shell 1 => p 0) volume volume :=
      volume_preserving_funUnique (Fin 1) Space3
    filter_upwards [hEval.quasiMeasurePreserving.ae hnonzero] with k hk
    have hpos : 0 < ‖k 0‖ := norm_pos_iff.mpr hk
    simpa [freeTotal, norm_smul, Real.norm_of_nonneg c.quantum.le] using mul_pos c.quantum hpos
  · filter_upwards [ae_timelike_freeTotal c (show 2 ≤ n+2 by omega)] with k hk
    exact iff_of_false (fun h => hk.ne' h.2) (by omega)

theorem free_pole_eq_count (x : Realized c) :
    x.F.charge.P {q | 0 < q.1 ∧ q.1 = ‖q.2‖} = x.F.number.P {1} := by
  have hmeas : MeasurableSet {q : Four | 0 < q.1 ∧ q.1 = ‖q.2‖} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_eq_fun measurable_fst measurable_snd.norm)
  ext v
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles _ hmeas n v, x.F.count _ (measurableSet_singleton 1) n v,
    ae_free_null_iff c n] with k hp hq he
  simp only [Set.mem_singleton_iff, Nat.cast_eq_one, he] at hp hq
  exact hp.trans hq.symm

theorem pole_energyMap (x : Realized c) (v : x.H.E) :
    x.energyMap (pole x v) = x.F.number.P {1} (x.energyMap v) := by
  rw [← free_pole_eq_count x]
  exact x.Q.charges _ ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_eq_fun measurable_fst measurable_snd.norm)) v

theorem pole_range (p : Packets x) (v : x.H.E) :
    pole x v = v ↔ ∃ g, Amplitude g ∧ x.energyMap v = p.single g := by
  rw [← x.energyMap.injective.eq_iff, pole_energyMap, single_range p]

theorem pole_particle (p : Packets x) (f : Factors x)
    (h : ∀ g, Amplitude g → x.energyMap (f.particle (p.single g)) = p.single g) (v : x.H.E) :
    pole x v = v ↔ ∃ g, Amplitude g ∧ v = f.particle (p.single g) := by
  rw [pole_range p]
  exact exists_congr fun g => and_congr_right fun hg => by
    calc
      _ ↔ x.energyMap v = x.energyMap (f.particle (p.single g)) := by rw [h g hg]
      _ ↔ _ := x.energyMap.injective.eq_iff

theorem completeWaves_of_residues {w : Field x} (z : Residues p f w)
    {A : CollisionData} {full : Bool} (g : GeneratorLaw p A full)
    (hlimits : ∀ out v, Tendsto (fun t => x.wait (-t) (x.F.free t v))
      (times out) (𝓝 (waveMap x out v)))
    (hboost : ∀ L : Lorentz, ∀ v w, Graph x.K.operator v w →
      Graph x.K.operator (x.F.boost L v) (x.F.boost L w)) :
    CompleteWaves p f :=
  completeWaves_of_limits g f hlimits (fun out _ hg => waveMap_single z g out hg)
    (collision_boost_of_graph hboost _)

end QG.Scalar.Scattering
