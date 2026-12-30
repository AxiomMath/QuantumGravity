import QG.Scalar.Scattering.Transport.FieldPacketAdjoint
import QG.Scalar.Scattering.Transport.FieldPackets
import QG.Scalar.Scattering.Delay.FieldRestDual
import QG.Scalar.Scattering.Delay.FieldRestForward
import QG.Scalar.Scattering.Delay.FieldRestInput

/-! Physical field families obtained from the raw and principal-value column adjoints. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_screenedColumns from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restInputCLM lowerClock_restFullMomentum_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_cartesianRow lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_screenedConjugate from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate

variable {c : Constants}

private theorem fieldColumnDual_restPacket (x : Realized c) (ϑ : Cutoff) {m n : ℕ}
    (a : Spins n) (j : Spins (2+m)) {π : SignedPhasePartition (2+m+n)}
    (hp : FieldMany π) (u : Lp ℂ 2 (spectatorRestVolume m n)) :
    (fun t => (fieldRestCoord x ϑ m n a j).adjoint (fieldRestPhase c ϑ π t u)) ∈
      fieldFamilies x :=
  fieldPacketAdjoint x (lowerClock_restFullMomentum_quasi c ϑ m n).measurable
    (fieldRestCoord x ϑ m n a j) (fun hm he t v => fieldRestInput_phase x ϑ m n a hm he t v j)
    hp u

/-- A screened column operator whose scalar adjoint has a radial phase limit
returns the finite Cartesian field packets to the asymptotic physical families. -/
theorem fieldColumnDual (x : Realized c) (ϑ : Cutoff) {m n : ℕ}
    (a : Spins n) (i : Spins (2+m)) (out : Bool)
    (D : lowerClock_screenedColumns m n →L[ℂ] lowerClock_screenedColumns m n)
    (T : Lp ℂ 2 (spectatorRestVolume m n) →L[ℂ] Lp ℂ 2 (spectatorRestVolume m n))
    (hD : ∀ v j, (D v).val j = T (v.val j))
    (hT : ∀ π : SignedPhasePartition (2+m+n), FieldMany π →
      ∀ u, ∃ v, Tendsto (fun t =>
        T.adjoint (fieldRestPhase c ϑ π t u) - fieldRestPhase c ϑ π t v) (times out) (𝓝 0)) :
    FieldAction out (fieldPackets c m n) (fieldFamilies x)
      ((lowerClock_cartesianRow c ϑ m n i).comp
        (D.comp (lowerClock_restInputCLM (x := x) ϑ m n a))).adjoint := by
  apply FieldAction.packets
  intro π hp u
  obtain ⟨b, hb⟩ := fieldRestDual x ϑ a i π D T hD u
  choose v hv using fun j => hT π hp (b j)
  let A (j : Spins (2+m)) := (fieldRestCoord x ϑ m n a j).adjoint
  let f : ℝ → x.H.E := ∑ j, fun t => A j (fieldRestPhase c ϑ π t (v j))
  have hf : f ∈ fieldFamilies x :=
    (fieldFamilies x).sum_mem fun j _ => fieldColumnDual_restPacket x ϑ a j hp (v j)
  apply fieldClose_of_sub (fieldClose_base out hf)
  have hlim : Tendsto (fun t => ∑ j, A j
      (T.adjoint (fieldRestPhase c ϑ π t (b j)) - fieldRestPhase c ϑ π t (v j)))
      (times out) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (s := Finset.univ) fun j _ =>
        (by simpa only [Function.comp_def, map_zero] using ((A j).continuous.tendsto 0).comp (hv j) :
          Tendsto (fun t => A j (T.adjoint (fieldRestPhase c ϑ π t (b j)) -
            fieldRestPhase c ϑ π t (v j))) (times out) (𝓝 0)))
  refine hlim.congr fun t => ?_
  rw [hb t, show f t = ∑ j, A j (fieldRestPhase c ϑ π t (v j)) from Finset.sum_apply _ _ _,
    ← Finset.sum_sub_distrib]
  simp only [map_sub, A]

theorem fieldRawDual (x : Realized c) (ϑ : Cutoff) {m n : ℕ}
    (a : Spins n) (i : Spins (2+m)) (out : Bool) :
    FieldAction out (fieldPackets c m n) (fieldFamilies x)
      (lowerClock_rawColumn ϑ m n a i).adjoint := by
  let S := lowerClock_screenedColumns m n
  let E := Lp ℂ 2 (spectatorRestVolume m n)
  refine fieldColumnDual x ϑ a i out (.id ℂ S) (.id ℂ E) (fun _ _ => rfl) ?_
  intro π _ u
  refine ⟨u, ?_⟩
  simp only [E, adjoint_id, id_apply, sub_self]
  exact tendsto_const_nhds

theorem fieldPVDual (x : Realized c) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {m n : ℕ} (a : Spins n) (i : Spins (2+m)) (out : Bool) :
    FieldAction out (fieldPackets c m n) (fieldFamilies x)
      (lowerClock_conjugateColumn ϑ w m n a i 0).adjoint := by
  refine fieldColumnDual x ϑ a i out (lowerClock_screenedConjugate c ϑ w m n 0)
    (fieldRestWidth ϑ (some w) m n) (fieldRestConjugate_zero c ϑ w m n) ?_
  intro π _ u
  obtain ⟨v, hv⟩ := fieldRestPhase_width c ϑ hw π out u
  have hn := hv.neg
  rw [neg_zero] at hn
  refine ⟨-v, hn.congr fun t => ?_⟩
  rw [fieldRestWidth_adjoint, neg_apply, map_neg]
  abel

end QG.Scalar.Scattering
