import QG.Scalar.Integration.LocalTests.RegisteredVisibleCount
import Mathlib.Data.Finset.NatAntidiagonal

/-! Exact active and spectator counts in the registered regional Fock product. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Canonical.BH.Driven
open QG.Scalar.Microscopic.BandFockProduct
open RegisteredSplitting.ColourSeries (inRegion_project)
open Scattering.RadialRegistration (base)
open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private number number_singleton_wave split_eq occupationTerm
  from QG.Scalar.Integration.LocalTests.RegisteredVisibleCount

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem tensorWave_number_slices (c : Constants) (v w : (base c).H.E)
    (a b m : ℕ) :
    tensorWave (x := base c) (number.P {(a : ℝ)} v) (number.P {(b : ℝ)} w) m
      =ᵐ[volume] fun p σ => ∑ l : Fin (m+1),
        if l.val = a ∧ m-l.val = b then occupationTerm c v w p σ l else 0 := by
  let v₀ : (base c).H.E := number.P {(a : ℝ)} v
  let w₀ : (base c).H.E := number.P {(b : ℝ)} w
  have hLeft (l : Fin (m+1)) (π : Equiv.Perm (Fin m)) : ∀ᵐ p : Shell m ∂volume,
      (base c).F.wave l.val v₀ (shellParts (split_eq l) π p).1 =
        if l.val = a then (base c).F.wave l.val v (shellParts (split_eq l) π p).1 else 0 := by
    exact (shellParts_preserving (split_eq l) π).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (number_singleton_wave v l.val a))
  have hRight (l : Fin (m+1)) (π : Equiv.Perm (Fin m)) : ∀ᵐ p : Shell m ∂volume,
      (base c).F.wave (m-l.val) w₀ (shellParts (split_eq l) π p).2 =
        if m-l.val = b then (base c).F.wave (m-l.val) w
          (shellParts (split_eq l) π p).2 else 0 := by
    exact (shellParts_preserving (split_eq l) π).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (number_singleton_wave w (m-l.val) b))
  filter_upwards [ae_all_iff.mpr fun l => ae_all_iff.mpr (hLeft l),
    ae_all_iff.mpr fun l => ae_all_iff.mpr (hRight l)] with p hpLeft hpRight
  funext σ
  change (∑ l, occupationTerm c v₀ w₀ p σ l) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [occupationTerm, hpLeft l, hpRight l]
  by_cases h : l.val = a ∧ m-l.val = b
  · rw [ite_eq_left h]
    simp only [ite_eq_left h.1, ite_eq_left h.2]
  · rw [ite_eq_right h]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun π _ => ?_
    by_cases ha : l.val = a
    · have hb : ¬m-l.val = b := fun hb => h ⟨ha, hb⟩
      simp only [ite_eq_right hb, Pi.zero_apply, mul_zero]
    · simp only [ite_eq_right ha, Pi.zero_apply, zero_mul]

private theorem sum_number_masks (n m : ℕ) (T : Fin (m+1) → ℂ) :
    (∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l : Fin (m+1),
      if l.val = z.2 ∧ m-l.val = z.1 then T l else 0) =
      if m = n then ∑ l, T l else 0 := by
  rw [Finset.sum_comm]
  by_cases hm : m = n
  · subst n
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun l _ => ?_
    let z₀ : ℕ × ℕ := (m-l.val, l.val)
    have hz₀ : z₀ ∈ Finset.HasAntidiagonal.antidiagonal m :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.sub_add_cancel (Nat.le_of_lt_succ l.isLt))
    rw [Finset.sum_eq_single z₀]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · intro z _ hz
      exact ite_eq_right fun h => hz (Prod.ext h.2.symm h.1.symm)
    · exact fun hz => (hz hz₀).elim
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun z hz => ite_eq_right ?_
    intro h
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    have hl := Nat.le_of_lt_succ l.isLt
    omega

/-- Exact total count in the regional Fock product, with the active count first. -/
theorem join_number {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {v w : (base c).H.E} (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    (n : ℕ) :
    (base c).F.number.P {(n : ℝ)} (join hV hv hw) =
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, join hV
        (inRegion_project hv ShellObservable.number (measurableSet_singleton (z.2 : ℝ)))
        (inRegion_project hw ShellObservable.number (measurableSet_singleton (z.1 : ℝ))) := by
  let u (z : ℕ × ℕ) : completedHilbert.E := join hV
    (inRegion_project hv ShellObservable.number (measurableSet_singleton (z.2 : ℝ)))
    (inRegion_project hw ShellObservable.number (measurableSet_singleton (z.1 : ℝ)))
  let t : completedHilbert.E := join hV hv hw
  change number.P {(n : ℝ)} t = ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, u z
  apply completedSectors.ext
  intro m
  have hJoin : completedSectors.wave m t =ᵐ[volume] tensorWave (x := base c) v w m :=
    join_wave hV hv hw m
  have hPieces (z : ℕ × ℕ) : completedSectors.wave m (u z) =ᵐ[volume] fun p σ =>
      ∑ l : Fin (m+1), if l.val = z.2 ∧ m-l.val = z.1 then occupationTerm c v w p σ l else 0 :=
    (join_wave hV (inRegion_project hv ShellObservable.number (measurableSet_singleton (z.2 : ℝ)))
      (inRegion_project hw ShellObservable.number (measurableSet_singleton (z.1 : ℝ))) m).trans
        (tensorWave_number_slices c v w z.2 z.1 m)
  filter_upwards [number_singleton_wave t m n, hJoin,
    Fields.wave_sum completedSectors (Finset.HasAntidiagonal.antidiagonal n) u m,
    ae_all_iff.mpr hPieces] with p hp hJoin hSum hPieces
  funext σ
  rw [hp, hSum]
  simp only [Finset.sum_apply, hPieces, ite_apply, hJoin, Pi.zero_apply]
  exact (sum_number_masks n m (occupationTerm c v w p σ)).symm

end QG.Scalar.Integration.RegisteredNearby
