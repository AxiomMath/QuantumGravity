import QG.Scalar.Scattering.Shifts.HardShiftGatedFlow

/-! The registered lower flow is uniquely identified by its hard-shift
data and its finite-count entries on the original collision core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology
namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical RadialGroup StrongVolterra

open private skewExponential_deriv_zero closure_core_graph_bounded
  from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow

variable {c : Constants} {x : Realized c} {B : ℝ}

/-- The canonical lower shift data identify the exact registered group
on the whole Fock space. -/
theorem rareReturn_hardShift_flow_eq_of_entries (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (F : Flow x) (hF : F.entries (LowerClock.shiftEntry (hardShiftData c hB hsmall))) :
    F.run = (hardShiftGatedFlow hB hsmall).run := by
  let J := hardShiftGatedSkew (x := x) hB hsmall
  let V := hardShiftGatedFlow (x := x) hB hsmall
  have hCore {u y : x.H.E} (hu : u ∈ collisionCore x)
      (hy : HasDerivAt (fun t => F.run t u) y 0) : y = J u := by
    apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
    intro v
    obtain ⟨m, E, huE, huN⟩ := hu
    obtain ⟨n, D, hvE, hvN⟩ := v.property
    have hL := hF (max m n) (max E D) u v y
      (boundedEnergy_mono (le_max_left _ _) huE) (boundedEnergy_mono (le_max_right _ _) hvE)
      (finiteCount_mono (le_max_left _ _) huN) (finiteCount_mono (le_max_right _ _) hvN) hy
    have hR := hardShiftGatedSkew_entry hB hsmall u v
      (finiteCount_mono (le_max_left m n) huN) (finiteCount_mono (le_max_right m n) hvN)
    exact hL.2.trans hR.2.symm
  have h₀ (u : x.H.E) : HasDerivAt (fun t => F.run t u) (J u) 0 := by
    apply (F.closed u (J u)).mpr
    have hset : {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧
        HasDerivAt (fun t => F.run t z.1) z.2 0} =
        {z | z.1 ∈ collisionCore x ∧ z.2 = J z.1} := by
      ext ⟨v,w⟩
      constructor
      · exact fun h => ⟨h.1,hCore h.1 h.2⟩
      · rintro ⟨hv,hw⟩
        obtain ⟨y,hy⟩ := F.core v hv
        exact ⟨hv, (hCore hv hy).trans hw.symm ▸ hy⟩
    rw [hset, closure_core_graph_bounded J]
    exact rfl
  have hV (u : x.H.E) : HasDerivAt (fun t => V.run t u) (J u) 0 := by
    simp only [V, hardShiftGatedFlow_apply]
    exact skewExponential_deriv_zero J u
  have hAt (G : Flow x) (hG : ∀ u, HasDerivAt (fun t => G.run t u) (J u) 0)
      (u : x.H.E) (t : ℝ) : HasDerivAt (fun r => G.run r u) (J (G.run t u)) t := by
    have hd := HasDerivAt.scomp_of_eq t (hG (G.run t u))
      ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def, id_eq, one_smul, ← G.group, sub_add_cancel] using hd
  let K : Coefficient x.H := ⟨fun _ => J, ‖J‖₊, fun _ => le_rfl, fun _ => continuous_const⟩
  funext t
  apply DFunLike.ext
  intro u
  have he := K.solution_unique (t₀ := 0) (hAt F h₀ u) (hAt V hV u) (by rw [F.zero,V.zero])
  exact congrFun he t

theorem rareReturn_hardShift_flow_eq_of_data {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {bands : ActiveBands.Data} (R : LowerClock.Data p A ϑ bands B)
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hR : R.shifts = hardShiftData c hB hsmall) :
    R.shift.run = (hardShiftGatedFlow hB hsmall).run := by
  apply rareReturn_hardShift_flow_eq_of_entries hB hsmall R.shift
  rw [← hR]
  exact R.displaced

end QG.Scalar.Fields
