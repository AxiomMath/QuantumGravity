import QG.Scalar.Scattering.Radial.RadialMotionSpectator
import QG.Scalar.Scattering.Radial.RadialMotionEntry
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostPrescribed

/-! Equivariance of the actual closed collision generator for every radial motion. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Recognition Canonical.RadialForms
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

variable {c : Constants} {x : Realized c}

private theorem ordered_screen_physical {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) : ∀ᵐ q ∂volume, SpinScreened q (u q) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')).ae hu.2, ae_shell_leg_ne_zero n] with q hq hlegs
  have hj : (jac c q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hlegs).ne'
  have he : (fun i => (jac c q : ℂ) * cartesian c u (c.hbar⁻¹ • q) i) = u q := by
    funext i
    simp only [cartesian, smul_inv_smul₀ c.quantum.ne', mul_div_cancel₀ _ hj]
  rw [← he]
  exact spinScreened_const_mul _ ((spinScreened_smul_momenta_iff
    (inv_ne_zero c.quantum.ne')).mp (fun l i => hq i l))

private theorem prescribed_pairInvariant (S : RadialMotion) (p : Packets x)
    (A : CollisionData) (full : Bool) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    S.PairInvariant c (entry p (prescribedBlock A c full r s))
      (readable p (prescribedBlock A c full r s)) := by
  have h : S.EntryInvariant p (prescribedBlock A c full r s) :=
    S.entry_sum p hr hs _ (prescribedBlock_reflections A c full r s)
      (fun L _ k l hk hl hc ho => prescribedBlock_boost A c full L k l hr hs hk hl hc ho)
      (activeBands_offPairPoles p r s hr hs)
  intro ι _ _ W hW u u' v v' hu hv _ _ hok hok' hU hV
  exact h W hW u u' v v' (fun i => ordered_screen_physical (hu i))
    (fun i => ordered_screen_physical (hv i)) hok hok' hU hV

private theorem lifted_prescribed_motion (S : RadialMotion) (p : Packets x)
    (A : CollisionData) (full : Bool) (hI : CollisionLiftIntegrable p (prescribedBlock A c full))
    (r s n : ℕ) (u v : collisionCoreSubmodule x) :
    ScalarModel.lifted p (prescribedBlock A c full) r s n (S.act x u) (S.act x v) =
      S.scalar (ScalarModel.lifted p (prescribedBlock A c full) r s n u v) := by
  by_cases h : 2 ≤ r ∧ 2 ≤ s
  · have hc (w : collisionCoreSubmodule x) : S.act x w ∈ collisionCoreSubmodule x := by
      obtain ⟨N,D,he,hn⟩ := w.property
      exact ⟨N,D,S.energy he,S.count hn⟩
    let u' : collisionCoreSubmodule x := ⟨S.act x u,hc u⟩
    let v' : collisionCoreSubmodule x := ⟨S.act x v,hc v⟩
    simpa only [ScalarModel.lifted, h.1, h.2, true_and, ite_true,
      Canonical.RadialForms.lifted, Canonical.RadialForms.coefficient, entry] using
      S.lifted_motion (prescribed_pairInvariant S p A full h.1 h.2)
        (hI r s n h.1 h.2 u v) (hI r s n h.1 h.2 u' v')
  · simp only [ScalarModel.lifted, ite_eq_right h, map_zero]

/-- Every radial motion preserves the closed graph for either prescription.
The finite-core matrix elements are tested on the original conserving measures. -/
theorem generator_motion (S : RadialMotion) {p : Packets x} {A : CollisionData} {full : Bool}
    (g : GeneratorLaw p A full) (hI : CollisionLiftIntegrable p (prescribedBlock A c full)) :
    ∀ u y, Graph x.K.operator u y → Graph x.K.operator (S.act x u) (S.act x y) := by
  have hcore (u : x.H.E) (hu : u ∈ collisionCore x) : ∃ y, Graph x.K.operator u y := by
    have hd : u ∈ x.K.operator.domain := g.1 hu
    exact ⟨x.K.operator ⟨u, hd⟩, hd, rfl⟩
  refine S.graph_map (Graph x.K.operator) hcore g.2.2.1 ?_
  intro N D u v y z hu hv hn hm hy hz
  rw [g.2.1 N D u v y hu hv hn hm hy,
    g.2.1 N D _ _ z (S.energy hu) (S.energy hv) (S.count hn) (S.count hm) hz]
  simp only [liftElement, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => ?_
  exact lifted_prescribed_motion S p A full hI (a-n) (b-n) n
    ⟨u,N,D,hu,hn⟩ ⟨v,N,D,hv,hm⟩

end QG.Scalar.Scattering.RadialMotion
