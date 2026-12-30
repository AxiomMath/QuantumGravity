import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkRaised
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRaisingEntry
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave

/-! Reassembly of the dated active raising sections as a Cartesian column. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private fieldJoinAppend from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private hardShiftFreeMultiply_congr from QG.Scalar.Scattering.Shifts.HardShiftPairLimits
open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators
open private softRaising_inject_invariant from QG.Scalar.Scattering.SoftLimits.Packets.SoftRaisingEntry

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem softMarkColumn_cartesian_congr (hB : 0 < B) (hb : B ≤ c.mass/2) (t : ℝ)
    {u v : Sector 2} (h : u =ᵐ[volume] v) :
    cartesian c (hardShiftFreeMarked c B c.mass t u) =ᵐ[volume]
      cartesian c (hardShiftFreeMarked c B c.mass t v) := by
  apply hardShift_cartesian_congr
  have hm := marked_congr (hardShiftData c hB hb) (hardShiftFreeMultiply_congr (c := c) h t)
  simp only [hardShiftFreeMarked_eq_conjugate c hB hb]
  filter_upwards [hm] with p hp
  exact congrArg (fun f : Spins 3 → ℂ => fun i => forward c.hbar (-t) (total p).1 * f i) hp

set_option maxHeartbeats 700000 in
/-- The dated raised wave has square-integrable Cartesian components and
the marked operator on every almost-everywhere representative of its active section. -/
theorem softMark_column (hB : 0 < B) (hb : B ≤ c.mass/2) (t : ℝ) (n : ℕ) (u : x.H.E) :
    ∃ Y : Sector (3+n), FastTreeL2 Y ∧
      (∀ v, softMarkRaised x B t n u v = (Canonical.RadialForms.coefficient 2 3 n : ℂ) *
        ((Real.sqrt 3 : ℂ) * sectorInner (x.F.wave (3+n) v) Y)) ∧
      ∀ (l : Spins n) (S : Shell n → Sector 2),
        (∀ᵐ k : Shell n ∂volume, spectator x u k l =ᵐ[volume] S k) →
        ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell 3 ∂volume, ∀ i,
          Y (Fin.append p k) (Fin.append i l) =
            cartesian c (hardShiftFreeMarked c B c.mass t (S k)) p i := by
  choose S hS hScreen hEq using fun l : Spins n => exists_hardShiftSpectator_representative n u l
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
  let e : (Shell n × Shell 3) ≃ᵐ Shell (3+n) :=
    MeasurableEquiv.prodComm.trans (fieldJoinAppend 3 n)
  have hE (k : Shell n) (p : Shell 3) : e (k,p) = Fin.append p k := rfl
  have he : MeasurePreserving e μ volume := append_swap_volume_preserving 3 n
  let b : (Spins 3 × Spins n) ≃ Spins (3+n) := Fin.appendEquiv 3 n
  let G (l : Spins n) (i : Spins 3) (z : Shell n × Shell 3) :=
    cartesian c (hardShiftFreeMarked c B c.mass t (S l z.1)) z.2 i
  let Y (z : Shell (3+n)) (j : Spins (3+n)) : ℂ :=
    G (b.symm j).2 (b.symm j).1 (e.symm z)
  have hYAppend (k : Shell n) (p : Shell 3) (i : Spins 3) (l : Spins n) :
      Y (Fin.append p k) (Fin.append i l) = G l i (k,p) := by
    change G (b.symm (b (i,l))).2 (b.symm (b (i,l))).1 (e.symm (e (k,p))) = _
    rw [MeasurableEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hY : FastTreeL2 Y := by
    intro j
    have hG := (hardShiftFreeMarked_spectator_sq_le hB hb (planck_pos c) le_rfl
      n u (b.symm j).2 (S (b.symm j).2) (hS (b.symm j).2) (hScreen (b.symm j).2)
      (hEq (b.symm j).2) (b.symm j).1 t).1
    exact hG.comp_measurePreserving (he.symm e)
  have hSection (l : Spins n) (U : Shell n → Sector 2)
      (hU : ∀ᵐ k : Shell n ∂volume, spectator x u k l =ᵐ[volume] U k) :
      ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell 3 ∂volume, ∀ i,
        Y (Fin.append p k) (Fin.append i l) =
          cartesian c (hardShiftFreeMarked c B c.mass t (U k)) p i := by
    filter_upwards [hEq l, hU] with k hs hu
    filter_upwards [softMarkColumn_cartesian_congr hB hb t (hs.symm.trans hu)] with p hp i
    exact (hYAppend k p i l).trans (congrFun hp i)
  refine ⟨Y, hY, ?_, hSection⟩
  intro v
  let W := x.F.wave (3+n) v
  let J (l : Spins n) (z : Shell n × Shell 3) :=
    ∑ i : Spins 3, conj (W (e z) (Fin.append i l)) * Y (e z) (Fin.append i l)
  have hJ (l : Spins n) : Integrable (J l) μ := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact (((x.F.valid (3+n) v).1 (Fin.append i l)).comp_measurePreserving he).star.integrable_mul
      ((hY (Fin.append i l)).comp_measurePreserving he)
  have hSlice (l : Spins n) : ∀ᵐ k : Shell n ∂volume,
      sectorInner (cartesian c (spectator x v k l))
        (cartesian c (hardShiftFreeMarked c B c.mass t (spectator x u k l))) = ∫ p, J l (k,p) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (cartesian_spectator_eq (r := 3) v l),
      hSection l (fun k => spectator x u k l) (.of_forall fun _ => EventuallyEq.rfl)]
      with k hV hU
    unfold sectorInner
    apply integral_congr_ae
    filter_upwards [hV, hU] with p hv hu
    simp only [hv, J, hE, W, hu]
  have hInner : (∑ l : Spins n, ∫ z, J l z ∂μ) = sectorInner W Y := by
    rw [← integral_finsetSum _ (fun l _ => hJ l)]
    unfold sectorInner
    rw [← he.integral_comp' (fun z => ∑ i, conj (W z i) * Y z i)]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    let f (j : Spins (3+n)) := conj (W (e z) j) * Y (e z) j
    change (∑ l : Spins n, ∑ i : Spins 3, f (b (i,l))) = ∑ j, f j
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun z : Spins 3 × Spins n => f (b z))).symm.trans (b.sum_comp f)
  unfold softMarkRaised
  congr 1
  calc
    _ = ∑ l : Spins n, (Real.sqrt 3 : ℂ) * ∫ z, J l z ∂μ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [integral_const_mul, integral_congr_ae (hSlice l), ← integral_prod _ (hJ l)]
    _ = _ := by rw [← Finset.mul_sum, hInner]

/-- At zero spectator count the raised column is the marked Cartesian
wave of the symmetrized source packet. -/
theorem softMark_column_pair (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2) (t : ℝ)
    {u : Sector 2} (hu : Ordered (cartesian c u)) :
    let Y := cartesian c (hardShiftFreeMarked c B c.mass t (symmetrize u))
    FastTreeL2 Y ∧ ∀ v, softMarkRaised x B t 0 (p.inject 2 u) v =
      (Canonical.RadialForms.coefficient 2 3 0 : ℂ) *
        ((Real.sqrt 3 : ℂ) * sectorInner (x.F.wave 3 v) Y) := by
  intro Y
  obtain ⟨Z, hZ, hp, hs⟩ := softMark_column hB hb t 0 (p.inject 2 u)
  let k₀ : Shell 0 := Fin.elim0
  let l₀ : Spins 0 := Fin.elim0
  have hRep : ∀ᵐ k : Shell 0 ∂volume,
      spectator x (p.inject 2 u) k l₀ =ᵐ[volume] (fun _ : Shell 0 => symmetrize u) k := by
    rw [Measure.volume_pi_eq_dirac k₀, ae_dirac_eq, Filter.eventually_pure]
    simpa only [spectator, append_empty] using softRaising_inject_invariant p hu
  have hz := hs l₀ (fun _ => symmetrize u) hRep
  rw [Measure.volume_pi_eq_dirac k₀, ae_dirac_eq, Filter.eventually_pure] at hz
  have hZY : Z =ᵐ[volume] Y := hz.mono fun q h => funext fun i => by
    simpa only [append_empty] using h i
  refine ⟨fun i => (hZ i).ae_eq (hZY.mono fun q h => congrFun h i), fun v => ?_⟩
  rw [hp v, Boson.sectorInner_congr EventuallyEq.rfl hZY]

end QG.Scalar.Scattering
