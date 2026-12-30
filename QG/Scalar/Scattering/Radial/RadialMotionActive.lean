import QG.Scalar.Scattering.Radial.RadialMotionScreened
import QG.Scalar.Scattering.Radial.RadialTransformMotion
import QG.Scalar.Scattering.Radial.RadialShiftMotionSum
import QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

/-! Covariance of the conserving entry and the active radial anticommutator. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel hiding transform
open Canonical.LogMass Canonical.RadialForms
open private invariant_congr cartesian_congr invariant_cartesian
  from QG.Scalar.Scattering.Radial.RadialTransformMotion
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private lowerClock_ordered_add lowerClock_ordered_smul
  from QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity
open private cartesian_add_sector cartesian_smul_sector
  from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private onSector_weightedSum from QG.Scalar.Scattering.Radial.RadialShiftMotionSum

variable {S : RadialMotion} {c : Constants} {x : Realized c} {r s : ℕ}
  {p : Packets x} {K : KernelRS r s}

private theorem physical_screen {n : ℕ} {u : Sector n}
    (h : ∀ᵐ k ∂volume, SpinScreened k (cartesian c u k)) :
    ∀ᵐ k ∂volume, SpinScreened k (u k) := by
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')
  filter_upwards [hscale.ae h, invariant_cartesian c u] with k hk he
  rw [← he]
  exact spinScreened_const_mul _
    ((spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp hk)

private theorem ordered_screen {n : ℕ} {u : Sector n} (h : Ordered (cartesian c u)) :
    ∀ᵐ k ∂volume, SpinScreened k (u k) :=
  physical_screen (h.2.mono fun _ hk j i => hk i j)

theorem entry_invariant (h : S.EntryInvariant p K) :
    S.PairInvariant c (entry p K) (readable p K) := by
  intro ι _ _ W hW u u' v v' hu hv _ _ hok hok' heu hev
  exact h W hW u u' v v' (fun i => ordered_screen (hu i)) (fun i => ordered_screen (hv i))
    hok hok' heu hev

private theorem physical_eq_of_cartesian_eq {n : ℕ} {u v : Sector n}
    (he : cartesian c u =ᵐ[volume] cartesian c v) : u =ᵐ[volume] v :=
  (invariant_cartesian c u).symm.trans ((invariant_congr c he).trans (invariant_cartesian c v))

private theorem cartesian_zero (c : Constants) (n : ℕ) :
    cartesian c (0 : Sector n) = 0 := by
  funext k i
  simp [cartesian]

private theorem ordered_cartesian_zero (c : Constants) (n : ℕ) :
    Ordered (cartesian c (0 : Sector n)) := by
  rw [cartesian_zero]
  exact ⟨fun _ => MemLp.zero, Eventually.of_forall fun k _ j => Boson.screen_zero (k j)⟩

private theorem transform_sum {ι : Type*} {n : ℕ}
    (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (u : ι → Sector (2+n)) (hu : ∀ i, Ordered (cartesian c (u i)))
    (d : ι → ℂ) (t : Finset ι) :
    Ordered (cartesian c (∑ i ∈ t, d i • u i)) ∧
    transform ϑ w (∑ i ∈ t, d i • u i) =ᵐ[volume] ∑ i ∈ t, d i • transform ϑ w (u i) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨ordered_cartesian_zero c _, physical_eq_of_cartesian_eq (c := c) ?_⟩
    have he := occupationRadialTransform_smul c ϑ hw (0 : ℂ) (ordered_cartesian_zero c (2+n))
    simpa only [zero_smul, cartesian_zero] using he
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hsa : Ordered (cartesian c (d a • u a)) := by
      rw [cartesian_smul_sector]
      exact lowerClock_ordered_smul _ (hu a)
    refine ⟨?_, ?_⟩
    · rw [cartesian_add_sector]
      exact lowerClock_ordered_add hsa ih.1
    · have hadd := occupationRadialTransform_add c ϑ hw hsa ih.1
      rw [← cartesian_add_sector] at hadd
      have hsmul := occupationRadialTransform_smul c ϑ hw (d a) (hu a)
      rw [← cartesian_smul_sector] at hsmul
      exact (physical_eq_of_cartesian_eq hadd).trans
        ((physical_eq_of_cartesian_eq hsmul).add ih.2)

private theorem transform_row {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (u : ι → Sector n) {v : Sector n}
    (hu : ∀ i, Ordered (cartesian c (u i))) (hv : Ordered (cartesian c v))
    (d : ι → ℂ) (he : v =ᵐ[volume] ∑ i, d i • S.onSector c (u i)) :
    transform ϑ w v =ᵐ[volume] ∑ i, d i • S.onSector c (transform ϑ w (u i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n-2, by omega⟩
  let U : Sector (2+m) := ∑ i, S.scalar (d i) • u i
  have hV : v =ᵐ[volume] S.onSector c U :=
    he.trans (EventuallyEq.of_eq (onSector_weightedSum S c d u).symm)
  have hSo := ordered_of_ae_eq hv (cartesian_congr c hV)
  have hm := hV.filter_mono (withDensity_absolutelyContinuous
    (volume : Measure (Shell (2+m))) (fun q => ENNReal.ofReal (onShell q))).ae_le
  obtain ⟨hU, hsum⟩ := transform_sum ϑ hw u hu (fun i => S.scalar (d i)) Finset.univ
  exact (physical_eq_of_cartesian_eq (occupationRadialTransform_congr c ϑ hw hv hSo hm)).trans
    ((transform_commute S c ϑ hw hU).trans
      ((onSector_congr S c hsum).trans
        (EventuallyEq.of_eq (onSector_weightedSum S c d (fun i => transform ϑ w (u i))))))

private theorem transform_screen {n : ℕ} (hn : 2 ≤ n) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {u : Sector n} (hu : Ordered (cartesian c u)) :
    ∀ᵐ k ∂volume, SpinScreened k (transform ϑ w u k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n-2, by omega⟩
  exact physical_screen (occupationRadialTransform_screen c ϑ hw hu)

theorem active_invariant (h : S.EntryInvariant p K) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w) :
    S.PairInvariant c (active p ϑ w K) (activeDomain p ϑ w K) := by
  intro ι _ _ W hW u u' v v' hu hv hu' hv' hok hok' heu hev
  have hR := h W hW u u' (fun i => transform ϑ w (v i)) (fun i => transform ϑ w (v' i))
    (fun i => ordered_screen (hu i)) (fun i => transform_screen hs ϑ hw (hv i))
    (fun i => (hok i).2.2.2.2.1) (fun i => (hok' i).2.2.2.2.1) heu
    (fun a => transform_row hs ϑ hw v hv (hv' a) (W a) (hev a))
  have hL := h W hW (fun i => transform ϑ w (u i)) (fun i => transform ϑ w (u' i)) v v'
    (fun i => transform_screen hr ϑ hw (hu i)) (fun i => ordered_screen (hv i))
    (fun i => (hok i).2.2.2.2.2) (fun i => (hok' i).2.2.2.2.2)
    (fun a => transform_row hr ϑ hw u hu (hu' a) (W a) (heu a)) hev
  simp only [active, ← Finset.sum_div, Finset.sum_sub_distrib, hR, hL, map_div₀, map_sub, map_ofNat]

end QG.Scalar.Scattering.RadialMotion
