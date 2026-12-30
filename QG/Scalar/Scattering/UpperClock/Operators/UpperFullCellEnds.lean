import QG.Scalar.Scattering.UpperClock.Operators.UpperFullCellCoreLimit
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionIdentification
import QG.Scalar.Scattering.UpperClock.Operators.EnergyProjectionPhase
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

/-! Both free ends of the upper insertion for the full signed prescription. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay RadialGroup QG.Spectral QG.Scalar.Scattering

open private lowerClock_groups_tendsto lowerClock_freeUnitary lowerClock_freeUnitary_symm
  from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}
variable {p : Packets x} {A : CollisionData} {full : Bool}

/-- The full canonical upper flow has the signed half-phase on each physical
energy cell. Strong resolvent convergence uses the core derivative, including
the full output column across all occupations. -/
theorem Data.insert_cell_free_tendsto_of_liftBound (g : GeneratorLaw p A full)
    (hb : CollisionLiftCountBound p (prescribedBlock A c full)) (R : Data d V)
    (j : ℕ) (out : Bool) (s : ℝ) (v : x.H.E) :
    let q : ℝ := if out then -1/2 else 1/2
    Tendsto (fun t => freeTranslate x (R.insert.run s) t (cellProjection x M j v))
      (times out) (𝓝 (collision x (q*s) (cellProjection x M j v))) := by
  let P := cellProjection x M j
  let q : ℝ := if out then -1/2 else 1/2
  have hq : q ≠ 0 := by cases out <;> norm_num [q]
  have hp (v : x.H.E) : P (P v) = P v :=
    DFunLike.congr_fun (cellProjection_idempotent x M j) v
  let L (a : ℝ) := projectedUnitary P (cellProjection_idempotent x M j)
    (cellProjection_selfAdjoint x M j).adjoint_eq (R.insert.run a)
    (R.insert_commutes_cell_all g j a)
  have hL (a : ℝ) (u : x.H.E) : L a u = u - P u + R.insert.run a (P u) := rfl
  let U (t a : ℝ) := Recognition.conjugate (lowerClock_freeUnitary x t).symm (L a)
  have hU (t a : ℝ) (u : x.H.E) :
      U t a u = u - P u + x.F.free (-t) (R.insert.run a (x.F.free t (P u))) := by
    change (lowerClock_freeUnitary x t).symm (L a (x.F.free t u)) = _
    rw [lowerClock_freeUnitary_symm, hL]
    have hP (v : x.H.E) : P (x.F.free t v) = x.F.free t (P v) :=
      delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) t v
    have hcancel (v : x.H.E) : x.F.free (-t) (x.F.free t v) = v := by
      simpa only [neg_neg] using delay_free_cancel x (-t) v
    rw [map_add, map_sub, hP, hcancel, hcancel]
  have hLp (a : ℝ) (v : x.H.E) : P (L a v) = R.insert.run a (P v) := by
    rw [hL, map_add, map_sub, hp, sub_self, zero_add, R.insert_commutes_cell_all g, hp]
  have hLa (a b : ℝ) (v : x.H.E) : L a (L b v) = L (a+b) v := by
    rw [hL a, hLp, hL b, add_sub_cancel_right, ← R.insert.group, hL]
  have hUa (t a b : ℝ) (v : x.H.E) : U t a (U t b v) = U t (a+b) v := by
    change (lowerClock_freeUnitary x t).symm
      (L a ((lowerClock_freeUnitary x t) ((lowerClock_freeUnitary x t).symm
        (L b ((lowerClock_freeUnitary x t) v))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, hLa]
    rfl
  have hUc (t : ℝ) (v : x.H.E) : Continuous fun a => U t a v := by
    simp only [hU]
    exact continuous_const.add ((x.F.free (-t)).continuous.comp (R.insert.continuous _))
  choose S hS using fun t => Boson.stone_exists (U t) (hUa t) (hUc t)
  let E := cellEvent c M j
  have hE : MeasurableSet E := cellEvent_measurable c M j
  have hqa (a b : ℝ) : q*a + q*b = q*(a+b) := by ring
  obtain ⟨K, hK⟩ := Boson.stone_exists (fun a => energyProjectionPhase g E hE (q*a))
    (fun a b u => by simp only [energyProjectionPhase_apply, energyProjectionPhaseOp_group g E hE, hqa])
    (fun u => (energyProjectionPhase_continuous g E hE u).comp (continuous_const.mul continuous_id))
  have hlim := lowerClock_groups_tendsto U _ S K hS hK (energyProjectionPhase_graphCore g E hE q hq hK)
      (l := times out) (by
    intro u hu y hy
    obtain ⟨z, hz, rfl⟩ := (energyProjectionPhase_graph g E hE q hq hK).mp hy
    obtain ⟨n, _, _, hn⟩ := hu
    let w : collisionCoreSubmodule x := ⟨P u, n, c.mass * M.edge (j+1),
      cellProjection_boundedEnergy x M j u, cellProjection_count x M j n hn⟩
    let a (t : ℝ) := x.F.free (-t)
      (upperCellAction g R.frame (compressionCount_of_data R) R.total j (lowerClock_freeCore t w))
    have ha := upperCellAction_free_tendsto_of_liftBound g hb R j out w (hp u) z hz
    have hphase : (if out then -Complex.I/2 else Complex.I/2) • z = Complex.I • (q • z) := by
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      cases out <;> norm_num [q, div_eq_mul_inv, mul_comm]
    rw [hphase] at ha
    refine ⟨fun t => -Complex.I • a t, ?_, ?_⟩
    · intro t
      let w' := lowerClock_freeCore t w
      obtain ⟨b, hb⟩ := R.insert.core w' w'.property
      have hpw : P w' = w' := by
        change P (x.F.free t (P u)) = x.F.free t (P u)
        exact (delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) t
          (P u)).trans (congrArg (x.F.free t) (hp u))
      have he := upperDerivative_on_cell g R j w' hpw hb
      have hd := ((x.F.free (-t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
      rw [he] at hd
      have hd' := (hasDerivAt_const 0 (u - P u)).add hd
      rw [show (fun s => U t s u) =
          (fun s => u - P u + x.F.free (-t) (R.insert.run s (x.F.free t (P u)))) from
        funext fun s => hU t s u, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      change HasDerivAt (fun s => u - P u + x.F.free (-t) (R.insert.run s w')) (a t) 0
      simpa only [Function.comp_def, Pi.add_def, ContinuousLinearMap.coe_restrictScalars', zero_add, a, w'] using hd'
    · simpa only [a, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
        using ha.const_smul (-Complex.I)) s (P v)
  have hproj : x.F.energy.P E (P v) = P v := hp v
  simpa only [hU, energyProjectionPhase_apply, energyProjectionPhaseOp_apply, hp, hproj,
    sub_self, zero_add, collisionUnitary_apply, freeTranslate_apply] using hlim

/-- Both signed free limits in every positive homogeneous energy graph for
the prescribed canonical upper insertion, for either collision law. -/
theorem Data.insert_translates_of_liftBound (g : GeneratorLaw p A full)
    (hb : CollisionLiftCountBound p (prescribedBlock A c full)) (R : Data d V) (out : Bool) :
    let q : ℝ := if out then -1/2 else 1/2
    translates x (R.insert.run 1) out
      (RadialProduct.collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)) := by
  apply R.insert_translates_of_cell_limits g out
  intro j v
  simpa only [mul_one] using R.insert_cell_free_tendsto_of_liftBound g hb j out 1 v

/-- The full signed kernel bounds supply the canonical upper insertion's
physical free limits, including the ordinary blocks at all degrees. -/
theorem Data.insert_translates_fullPrescribed (g : GeneratorLaw p A true) (R : Data d V)
    (h : FullCollisionCoreBounds p A) (out : Bool) :
    let q : ℝ := if out then -1/2 else 1/2
    translates x (R.insert.run 1) out
      (RadialProduct.collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)) :=
  R.insert_translates_of_liftBound g
    (prescribedBlock_true_count_bound p A h.ratio_eq h.mark_radius h.integrable_ordinary h.ordinary_bound) out

end QG.Canonical.UpperClock
