import QG.Scalar.Scattering.Shifts.HardShiftDomain
import QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

/-! Measurable screened representatives of ordered packets, and the
null-set transfer of the literal rescaled hard shift. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_sector_representative measurable_invariant_component
  from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private measurableSet_spinScreened from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private hardShift_ae_invariant_cartesian_volume hardShift_invariant_congr
  hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private softDilation map_softDilation_symm from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

/-- Choose a measurable representative on the ordered shell which is screened
at every point. The screen condition is enforced outside a null set in
Cartesian coordinates before applying the invariant normalization. -/
theorem softShift_representative (c : Constants) {u : Sector 2}
    (h : Ordered (cartesian c u)) :
    ∃ v : Sector 2, u =ᵐ[volume] v ∧
      (∀ i, Measurable (fun p => v p i)) ∧ (∀ p, SpinScreened p (v p)) ∧
      Ordered (cartesian c v) := by
  obtain ⟨g, hg, hfg⟩ := measurable_sector_representative h.1
  let E : Set (Shell 2) := {p | SpinScreened p (g p)}
  let g' : Sector 2 := E.indicator g
  have hE : MeasurableSet E := measurableSet_spinScreened measurable_id hg
  have hg' (i : Spins 2) : Measurable (fun p => g' p i) := by
    have heq : (fun p => g' p i) = E.indicator (fun p => g p i) := by
      funext p
      by_cases hp : p ∈ E <;> simp [g', hp]
    rw [heq]
    exact (hg i).indicator hE
  have hScreen (p : Shell 2) : SpinScreened p (g' p) := by
    change SpinScreened p (E.indicator g p)
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp]
      exact hp
    · rw [indicator_of_notMem hp]
      exact fun l _ => Boson.screen_zero (p l)
  have hfg' : cartesian c u =ᵐ[volume] g' := by
    filter_upwards [hfg, h.2] with p hp hs
    have hmem : p ∈ E := fun l i => hp ▸ hs i l
    change cartesian c u p = E.indicator g p
    rwa [indicator_of_mem hmem]
  let v := invariant c g'
  have huv : u =ᵐ[volume] v :=
    (hardShift_ae_invariant_cartesian_volume c u).symm.trans
      (hardShift_invariant_congr c hfg')
  have hv (i : Spins 2) : Measurable (fun p => v p i) :=
    measurable_invariant_component c (hg' i)
  have hsc (p : Shell 2) : SpinScreened p (v p) :=
    spinScreened_const_mul _ ((spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp
      (hScreen (c.hbar⁻¹ • p)))
  have hCart := hardShift_cartesian_congr c huv
  refine ⟨v, huv, hv, hsc, fun i => MemLp.ae_eq (hCart.mono fun _ hp => congrFun hp i) (h.1 i), ?_⟩
  filter_upwards [hCart, h.2] with p hp hs i l
  rw [← hp]
  exact hs i l

/-- The rescaled marked free section is well defined on volume-a.e.
equivalence classes for every signed time and output energy ceiling. -/
theorem softShift_ae (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (D t : ℝ) {u v : Sector 2} (h : u =ᵐ[volume] v) :
    (fun k j => (a : ℂ) ^ 7 *
      hardShiftFreeMarked c B D t (rescalePacket a u) (softDilation ha k) j) =ᵐ[volume]
    (fun k j => (a : ℂ) ^ 7 *
      hardShiftFreeMarked c B D t (rescalePacket a v) (softDilation ha k) j) := by
  have hScale : rescalePacket a u =ᵐ[volume] rescalePacket a v := by
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero ha.ne')
    filter_upwards [hq.ae h] with p hp
    funext j
    simp only [rescalePacket, hp]
  have hPhys : rescalePacket a u =ᵐ[sectorMeasure 2] rescalePacket a v :=
    (withDensity_absolutelyContinuous (volume : Measure (Shell 2))
      (fun p => ENNReal.ofReal (onShell p))).ae_le hScale
  have hMarked : hardShiftFreeMarked c B D t (rescalePacket a u) =ᵐ[volume]
      hardShiftFreeMarked c B D t (rescalePacket a v) := by
    filter_upwards [hardShift_sample_ae_congr c (hardShiftData c hB hsmall) hPhys] with k hk
    funext j
    by_cases hguard : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D
    · simp only [hardShiftFreeMarked, ite_eq_left hguard]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply integral_congr_ae
      filter_upwards [hk hguard.1 hguard.2.1 i (fun l => j l.castSucc)] with z hz
      rw [hz]
    · simp only [hardShiftFreeMarked, ite_eq_right hguard]
  let E := softDilation ha
  have hAc : (volume : Measure (Shell 3)) ≪ (volume : Measure (Shell 3)).map E.symm := by
    rw [show (volume : Measure (Shell 3)).map E.symm = _ from map_softDilation_symm ha]
    exact Measure.AbsolutelyContinuous.rfl.smul_right
      (ENNReal.ofReal_pos.mpr (pow_pos ha 24)).ne'
  have hPull := hAc.ae_le ((E.symm.quasiMeasurePreserving_symm volume).ae hMarked)
  filter_upwards [hPull] with k hk
  funext j
  change hardShiftFreeMarked c B D t (rescalePacket a u) (E k) =
    hardShiftFreeMarked c B D t (rescalePacket a v) (E k) at hk
  change (a : ℂ)^7 * hardShiftFreeMarked c B D t (rescalePacket a u) (E k) j =
    (a : ℂ)^7 * hardShiftFreeMarked c B D t (rescalePacket a v) (E k) j
  rw [hk]

end QG.Scalar.Scattering
