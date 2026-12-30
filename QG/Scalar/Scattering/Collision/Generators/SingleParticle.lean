import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Scattering.Collision.Generators.CollisionUnitary

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

/-- The one-body Cartesian label recovers the original amplitude
almost everywhere under the one-slot Lebesgue law. -/
theorem oneBody_cartesian_ae (c : Constants) (g : Amp) :
    cartesian c (invariant c (oneBody g)) =ᵐ[volume] oneBody g := by
  have hEval : MeasurePreserving (fun p : Shell 1 => p 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have hnonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hEval.quasiMeasurePreserving.ae hnonzero] with p hp
  have hJ : 0 < jac c (c.hbar • p) := by
    unfold jac
    refine Finset.prod_pos fun a _ => Real.sqrt_pos.mpr ?_
    have hpa : p a ≠ 0 := by
      rw [Subsingleton.elim a 0]
      exact hp
    have hleg : 0 < ‖(c.hbar • p) a‖ :=
      norm_pos_iff.mpr (smul_ne_zero c.quantum.ne' hpa)
    exact div_pos (mul_pos (by positivity) hleg) (pow_pos c.quantum _)
  funext i
  simp only [cartesian, invariant, inv_smul_smul₀ c.quantum.ne']
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hJ.ne')

theorem ordered_oneBody_cartesian (c : Constants) {g : Amp} (hg : Amplitude g) :
    Ordered (cartesian c (invariant c (oneBody g))) := by
  have hEval : MeasurePreserving (fun p : Shell 1 => p 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have heq := oneBody_cartesian_ae c g
  refine ⟨fun i => ?_, ?_⟩
  · exact (memLp_congr_ae (heq.mono fun _ h => congrFun h i)).mpr
      ((hg.1 (i 0)).comp_measurePreserving hEval)
  · filter_upwards [heq, hEval.quasiMeasurePreserving.ae hg.2] with p hp hs i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa only [hp, oneBody, Function.update_self] using hs

/-- The injected single label lies below the one-particle count cutoff. -/
theorem single_count {c : Constants} {x : Realized c} (p : Packets x)
    {g : Amp} (hg : Amplitude g) :
    finiteCount x 1 (p.single g) :=
  inject_finiteCount p (ordered_oneBody_cartesian c hg)

/-- Both wave maps agree with the supplied particle identification
on each one-body amplitude. -/
theorem waveMap_single {c : Constants} {x : Realized c} {p : Packets x}
    {f : Factors x} {w : Field x} (z : Residues p f w) {A : CollisionData} {full : Bool}
    (h : GeneratorLaw p A full) (out : Bool) {g : Amp} (hg : Amplitude g) :
    waveMap x out (p.single g) = f.particle (p.single g) := by
  rw [waveMap, collision_low h _ (single_count p hg)]
  exact (congrArg x.energyMap.symm (z.spectral g hg)).symm.trans
    (x.energyMap.symm_apply_apply _)

end QG.Scalar.Scattering
