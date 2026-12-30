import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable

/-! Borel representatives of both prescriptions and the logarithmic family. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

variable {r s : ℕ}

theorem measurable_ordinaryWindow (A : CollisionData) (c : Constants) (r s : ℕ) :
    Measurable (fun z : Shell r × Shell s => ordinaryWindow A c z.1 z.2) := by
  let m (z : Shell r × Shell s) := invariantMass (total z.1)
  have hm : Measurable m := by
    unfold m invariantMass total nullVec minkowski
    fun_prop
  have hk : Continuous (fun z : Shell r × Shell s => signedLegs z.1 z.2) := by
    apply continuous_pi
    rintro (i | j) <;>
      simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec] <;>
      fun_prop
  have hχ := (A.smooth 0).continuous.measurable
  have hz : Measurable (fun z => c.vertex * m z) := measurable_const.mul hm
  unfold ordinaryWindow
  apply Measurable.mul
  · exact measurable_const.sub (hχ.comp (measurable_const.mul (hz.div_const _)))
  refine Finset.measurable_fun_prod _ fun B _ => ?_
  have hB := ((smooth_squareMass B).continuous.comp hk).measurable
  exact hχ.comp (((measurable_const.add
    (Real.measurable_log.comp (measurable_const.div hz))).mul hB.abs).div (hm.pow_const 2))

theorem measurable_ordinaryBlock (A : CollisionData) (c : Constants)
    (i : Spins r) (j : Spins s) :
    Measurable (fun z : Shell r × Shell s => ordinaryBlock A c z.1 z.2 i j) :=
  ((Complex.continuous_ofReal.measurable.comp (measurable_ordinaryWindow A c r s)).mul
    (measurable_treeEntry c i j)).div_const _

theorem measurable_ordinaryScale (c : Constants) (A : CollisionData) (d : ℕ)
    (i : Spins r) (j : Spins s) :
    Measurable (fun z : ℝ × Shell r × Shell s =>
      ordinaryScale c A d z.1 r s z.2.1 z.2.2 i j) := by
  by_cases h : r + s = d
  · simp only [ordinaryScale, h, ite_true]
    have hf : Continuous (fun z : ℝ × Shell r × Shell s =>
        (Real.exp z.1 • z.2.1, Real.exp z.1 • z.2.2)) := by fun_prop
    apply Measurable.mul _ ((measurable_ordinaryBlock A c i j).comp hf.measurable)
    fun_prop
  simp only [ordinaryScale, h, ite_false]
  exact measurable_const

theorem measurable_prescribedBlock (A : CollisionData) (c : Constants) (full : Bool)
    (i : Spins r) (j : Spins s) :
    Measurable (fun z : Shell r × Shell s => prescribedBlock A c full r s z.1 z.2 i j) := by
  have ho {a b : ℕ} (i : Spins a) (j : Spins b) :
      Measurable (fun z : Shell a × Shell b =>
        (if full then ordinaryBlock A c else (0 : KernelRS a b)) z.1 z.2 i j) := by
    cases full
    · exact measurable_const
    · exact measurable_ordinaryBlock A c i j
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals first | exact ho i j | exact measurable_pairKernel A c full i j | skip
  · exact (measurable_marked A c full i j).add (ho i j)
  · have hc := Complex.continuous_conj.measurable.comp
      ((measurable_marked A c full j i).comp measurable_swap)
    cases full
    · simpa [prescribedBlock, Function.comp_def] using hc
    · exact hc.add (measurable_ordinaryBlock A c i j)

end QG.Scalar.Scattering
