import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTravel
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Witness.Dilation

/-! Lift the travelling screen through the residual split on joint Fourier coefficients. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped Classical Topology

namespace QG.Scalar.Binding.OccupiedScreen

variable {c : Constants} (x : Realized c) (S : Split x.H x.H x.H) (a : Cell)

private def fibre (e : JointIndex) : Op x.H :=
  S.right.pull (OccupiedTravel.cut x a e.2.1 e.2.2.2)

private theorem fibre_apply_norm_le (e : JointIndex) (v : x.H.E) :
    ‖fibre x S a e v‖ ≤ ‖v‖ := by
  have h : ‖fibre x S a e‖ ≤ 1 :=
    (QG.Witness.pullNorm S.right.toOperation _).trans
      ((OccupiedTravel.project x a e.2.1 e.2.2.2).norm_le _)
  simpa only [one_mul] using (fibre x S a e).le_of_opNorm_le h v

private theorem fibre_idempotent (e : JointIndex) (v : x.H.E) :
    fibre x S a e (fibre x S a e v) = fibre x S a e v := by
  let P := OccupiedTravel.cut x a e.2.1 e.2.2.2
  have h : S.right.pull P * S.right.pull P = S.right.pull P := by
    apply onTotal (QG.Witness.pairTotal S)
    rintro ⟨u, w⟩
    have hw : P (P w) = P w :=
      DFunLike.congr_fun (OccupiedTravel.project x a e.2.1 e.2.2.2).isIdempotentElem.eq w
    simp only [mul_apply_eq_comp, S.second, hw]
  exact DFunLike.congr_fun h v

private theorem fibre_stronglyMeasurable (v : x.H.E) :
    StronglyMeasurable (fun e => fibre x S a e v) := by
  let M : Submodule ℂ x.H.E :=
    { carrier := {v | StronglyMeasurable (fun e => fibre x S a e v)}
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, stronglyMeasurable_const]
      add_mem' := by
        intro u w hu hw
        change StronglyMeasurable (fun e => fibre x S a e (u + w))
        simp only [map_add]
        exact (show StronglyMeasurable (fun e => fibre x S a e u) from hu).add hw
      smul_mem' := by
        intro z u hu
        change StronglyMeasurable (fun e => fibre x S a e (z • u))
        simp only [map_smul]
        exact (show StronglyMeasurable (fun e => fibre x S a e u) from hu).const_smul z }
  have hspan : Submodule.span ℂ {v | ∃ u w, v = S.pair u w} ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, w, rfl⟩
    change StronglyMeasurable (fun e => fibre x S a e (S.pair u w))
    have hcoords : Measurable (fun e : JointIndex => (e.2.1, e.2.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hw := (OccupiedTravel.stronglyMeasurable x a w).comp_measurable hcoords
    let pairRight := QG.Witness.pairWith (QG.Scalar.Records.swapLegs S) u
    simp only [fibre, S.second]
    exact pairRight.continuous.comp_stronglyMeasurable hw
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (S.full v)
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n e => fibre x S a e (s n)) (fun n => hspan (hs n)) ?_
  refine tendsto_pi_nhds.mpr fun e => ?_
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim ε hε] with n hn
  rw [dist_eq_norm, ← map_sub]
  exact (fibre_apply_norm_le x S a e _).trans_lt (by simpa only [dist_eq_norm] using hn)

private theorem apply_stronglyMeasurable {u : JointIndex → x.H.E} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun e => fibre x S a e (u e)) := by
  classical
  refine StronglyMeasurable.induction'
    (P := fun v _ => StronglyMeasurable (fun e => fibre x S a e (v e))) ?_ ?_ ?_ u hu
  · exact fibre_stronglyMeasurable x S a
  · intro v w E _ _ hE hv hw
    have heq : (fun e => fibre x S a e (E.piecewise v w e)) =
        E.piecewise (fun e => fibre x S a e (v e)) (fun e => fibre x S a e (w e)) := by
      funext e
      by_cases he : e ∈ E <;> simp [he]
    rw [heq]
    exact hv.piecewise hE hw
  · intro v w _ _ hv hlim
    exact stronglyMeasurable_of_tendsto atTop hv
      (tendsto_pi_nhds.mpr fun e => ((fibre x S a e).continuous.tendsto _).comp (hlim e))

variable (μ : Measure Front.Fine)

private abbrev jointMeasure : Measure JointIndex :=
  μ.prod (volume : Measure (ℝ × ℝ × Space3))

abbrev Carrier := Lp x.H.E 2 (jointMeasure μ)

private theorem output_memLp (u : Carrier x μ) :
    MemLp (fun e => fibre x S a e (u e)) 2 (jointMeasure μ) :=
  (Lp.memLp u).of_le ((apply_stronglyMeasurable x S a (Lp.stronglyMeasurable u)).aestronglyMeasurable)
    (.of_forall fun e => fibre_apply_norm_le x S a e (u e))

private def output (u : Carrier x μ) : Carrier x μ :=
  (output_memLp x S a μ u).toLp _

private theorem output_ae (u : Carrier x μ) :
    output x S a μ u =ᵐ[jointMeasure μ] fun e => fibre x S a e (u e) :=
  (output_memLp x S a μ u).coeFn_toLp

private theorem output_norm_le (u : Carrier x μ) : ‖output x S a μ u‖ ≤ ‖u‖ := by
  rw [output, Lp.norm_toLp, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
  exact eLpNorm_mono (output_memLp x S a μ u).aestronglyMeasurable
    (fun e => fibre_apply_norm_le x S a e (u e))

/-- Apply the travelling screen to the right leg at each joint Fourier coordinate. -/
def screen : Carrier x μ →L[ℂ] Carrier x μ :=
  let L : Carrier x μ →ₗ[ℂ] Carrier x μ :=
    { toFun := output x S a μ
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [output_ae x S a μ (u + v), output_ae x S a μ u, output_ae x S a μ v,
          Lp.coeFn_add u v, Lp.coeFn_add (output x S a μ u) (output x S a μ v)]
          with e huv hu hv hIn hOut
        rw [huv, hOut, Pi.add_apply, hu, hv, hIn, Pi.add_apply, map_add]
      map_smul' := by
        intro z u
        apply Lp.ext
        filter_upwards [output_ae x S a μ (z • u), output_ae x S a μ u,
          Lp.coeFn_smul z u, Lp.coeFn_smul z (output x S a μ u)] with e hzu hu hIn hOut
        rw [RingHom.id_apply, hzu, hOut, Pi.smul_apply, hu, hIn, Pi.smul_apply, map_smul] }
  L.mkContinuous 1 fun u => by
    rw [one_mul]
    exact output_norm_le x S a μ u

theorem screen_ae (u : Carrier x μ) :
    screen x S a μ u =ᵐ[μ.prod (volume : Measure (ℝ × ℝ × Space3))]
      fun e : JointIndex => S.right.pull (OccupiedTravel.cut x a e.2.1 e.2.2.2) (u e) :=
  output_ae x S a μ u

theorem screen_norm_le : ‖screen x S a μ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact output_norm_le x S a μ u

theorem screen_idempotent (u : Carrier x μ) :
    screen x S a μ (screen x S a μ u) = screen x S a μ u := by
  apply Lp.ext
  filter_upwards [output_ae x S a μ (screen x S a μ u), output_ae x S a μ u] with e h₁ h₂
  change output x S a μ (screen x S a μ u) e = output x S a μ u e
  change screen x S a μ u e = fibre x S a e (u e) at h₂
  rw [h₁, h₂, fibre_idempotent]
  exact h₂.symm

end QG.Scalar.Binding.OccupiedScreen
