import QG.Scalar.Scattering.Shifts.HardShiftSpectatorDomain
import QG.Scalar.Scattering.Shifts.HardShiftJoint

/-! A single measurable representative of the invariant active
two-body wave over all Cartesian spectators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private measurableSet_spinScreened from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private hardShift_ae_invariant_cartesian_volume from QG.Scalar.Scattering.Shifts.HardShiftDomain

theorem exists_hardShiftSpectator_representative {c : Constants} {x : Realized c}
    (n : ℕ) (v : x.H.E) (a : Spins n) :
    ∃ U : Shell n → Sector 2,
      (∀ i, Measurable (fun z : Shell n × Shell 2 => U z.1 z.2 i)) ∧
      (∀ k p, SpinScreened p (U k p)) ∧
      (∀ᵐ k : Shell n ∂volume, spectator (r := 2) x v k a =ᵐ[volume] U k) := by
  obtain ⟨f, hf, _, he⟩ := exists_measurable_symmetric_representative (x.F.valid (2+n) v)
  let G (z : Shell n × Shell 2) := Fin.append z.2 z.1
  have hG : Measurable G := (append_swap_volume_preserving 2 n).measurable
  let F (k : Shell n) : Sector 2 :=
    invariant c fun p i => f (Fin.append p k) (Fin.append i a)
  have hJ : Measurable (fun z : Shell n × Shell 2 => (jac c z.2 : ℂ)) := by
    unfold jac
    fun_prop
  have hM : Measurable (fun z : Shell n × Shell 2 => (z.1,c.hbar⁻¹ • z.2)) := by
    fun_prop
  have hF (i : Spins 2) : Measurable (fun z : Shell n × Shell 2 => F z.1 z.2 i) :=
    hJ.mul ((hf (Fin.append i a)).comp (hG.comp hM))
  let E : Set (Shell n × Shell 2) := {z | SpinScreened z.2 (F z.1 z.2)}
  let U : Shell n → Sector 2 := fun k p => E.indicator (fun z => F z.1 z.2) (k,p)
  have hE : MeasurableSet E := measurableSet_spinScreened measurable_snd hF
  refine ⟨U, fun i => ?_, fun k p => ?_, ?_⟩
  · have h (z : Shell n × Shell 2) : U z.1 z.2 i = E.indicator (fun y => F y.1 y.2 i) z := by
      by_cases hz : z ∈ E <;> simp [U, hz]
    simp_rw [h]
    exact (hF i).indicator hE
  · change SpinScreened p (E.indicator (fun z => F z.1 z.2) (k,p))
    by_cases hz : (k,p) ∈ E
    · rw [indicator_of_mem hz]
      exact hz
    · rw [indicator_of_notMem hz]
      exact fun l _ => Boson.screen_zero (p l)
  · have he' := Measure.ae_ae_of_ae_prod
      ((append_swap_volume_preserving 2 n).quasiMeasurePreserving.ae he)
    have hr (k : Shell n) (hk : SymmetricSector (cartesian c (spectator (r := 2) x v k a))) :
        ∀ᵐ p : Shell 2 ∂volume, SpinScreened p (spectator (r := 2) x v k a p) := by
      let S : Sector 2 := spectator x v k a
      have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
        (inv_ne_zero c.quantum.ne')).ae hk.2.2
      have hh : S =ᵐ[volume] invariant c (cartesian c S) :=
        (hardShift_ae_invariant_cartesian_volume c S).symm
      filter_upwards [hs, hh] with p h hEq
      change SpinScreened p (S p)
      rw [hEq]
      exact spinScreened_const_mul _
        ((spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp (fun l i => h i l))
    filter_upwards [he', spectator_cartesian_symmetric 2 n v a] with k hk hsym
    have hV := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
      (inv_ne_zero c.quantum.ne')).ae hk
    filter_upwards [hV, hr k hsym] with p hp hs
    have hEq : spectator (r := 2) x v k a p = F k p := by
      funext i
      change (jac c p : ℂ) * x.F.wave (2+n) v (Fin.append (c.hbar⁻¹ • p) k) (Fin.append i a) = _
      rw [show x.F.wave (2+n) v (Fin.append (c.hbar⁻¹ • p) k) =
        f (Fin.append (c.hbar⁻¹ • p) k) from hp]
      rfl
    have hmem : (k,p) ∈ E := by
      change SpinScreened p (F k p)
      rw [← hEq]
      exact hs
    change spectator (r := 2) x v k a p = E.indicator (fun z => F z.1 z.2) (k,p)
    rw [indicator_of_mem hmem]
    exact hEq

end QG.Scalar.Scattering
