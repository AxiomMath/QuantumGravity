import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Transport.FieldPackets
import QG.Scalar.Scattering.Delay.FieldRestInput
import QG.Scalar.Scattering.Delay.FieldRestForward

/-! Forward field action of the physical lower-clock columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private SpectatorRest spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_screenedColumns from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restInputCLM lowerClock_restFullMomentum lowerClock_restFullMomentum_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_cartesianRow lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_screenedConjugate from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate
open private fieldRestPhase_ae from QG.Scalar.Scattering.Delay.FieldRestReturn

private def fieldManyPartitions (k : ℕ) : Finset (SignedPhasePartition k) := by
  classical
  exact Finset.univ.filter FieldMany

private theorem mem_fieldManyPartitions {k : ℕ} {π : SignedPhasePartition k} :
    π ∈ fieldManyPartitions k ↔ FieldMany π := by
  classical
  simp [fieldManyPartitions]

private theorem fieldRestInput_cells {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {m n : ℕ} (a : Spins n) (e : FieldEnergy c (2+m+n)) (v : x.H.E) :
    ∃ V : SignedPhasePartition (2+m+n) → lowerClock_screenedColumns m n,
      ∀ t : ℝ, lowerClock_restInputCLM ϑ m n a (e.family x v t) =
        ∑ π ∈ fieldManyPartitions (2+m+n), fieldRestModulate c ϑ π t (V π) := by
  classical
  obtain ⟨B, hB, hphase, hpartition⟩ := fieldSectorPhase_cells c e.measurable e.select
  let q := lowerClock_restFullMomentum c ϑ m n
  let D (π : SignedPhasePartition (2+m+n)) := q ⁻¹' (B π)
  have hD (π : SignedPhasePartition (2+m+n)) : MeasurableSet (D π) :=
    (hB π).preimage (lowerClock_restFullMomentum_quasi c ϑ m n).measurable
  let u := lowerClock_restInputCLM ϑ m n a v
  let V (π : SignedPhasePartition (2+m+n)) := fieldRestCut (hD π) u
  refine ⟨V, fun t => ?_⟩
  apply Subtype.ext
  funext i
  let s := fieldManyPartitions (2+m+n)
  let W (π : SignedPhasePartition (2+m+n)) := fieldRestModulate c ϑ π t (V π)
  have hsum : (∑ π ∈ s, W π).val i = ∑ π ∈ s, (W π).val i :=
    map_sum ((LinearMap.proj i).comp (lowerClock_screenedColumns m n).subtype) W s
  change (lowerClock_restInputCLM ϑ m n a (e.family x v t)).val i = (∑ π ∈ s, W π).val i
  rw [hsum]
  apply Lp.ext
  refine (fieldRestInput_phase x ϑ m n a e.measurable e.symm t v i).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum s (fun π => (W π).val i)).symm
  have hW : ∀ᵐ z ∂spectatorRestVolume m n, ∀ π : SignedPhasePartition (2+m+n),
      (W π).val i z = signedPhaseFactor c π t (q z) * (D π).indicator (u.val i) z := by
    apply ae_all_iff.mpr
    intro π
    filter_upwards [fieldRestPhase_ae c ϑ π t ((V π).val i), fieldRestCut_ae (hD π) u i]
      with z hz hcut
    exact hz.trans (congrArg (_ * ·) hcut)
  filter_upwards [hW] with z hz
  obtain ⟨π, hπ, huniq⟩ := hpartition (q z)
  have hs : π ∈ s := mem_fieldManyPartitions.mpr ⟨e.g, (hphase π _ hπ).1, e.two, e.split⟩
  rw [Finset.sum_eq_single_of_mem π hs]
  · rw [hz, indicator_of_mem (show z ∈ D π from hπ), (hphase π _ hπ).2]
    rfl
  · intro ρ _ hρ
    rw [hz, indicator_of_notMem (show z ∉ D ρ from fun h => hρ (huniq ρ h)), mul_zero]

/-- A screened operator with coordinatewise radial phase limits takes field
families into the eventual norm closure of the Cartesian packet families. -/
theorem fieldColumnForward {c : Constants} (x : Realized c) (ϑ : Cutoff) {m n : ℕ}
    (a : Spins n) (i : Spins (2+m)) (out : Bool)
    (D : lowerClock_screenedColumns m n →L[ℂ] lowerClock_screenedColumns m n)
    (T : Lp ℂ 2 (spectatorRestVolume m n) →L[ℂ] Lp ℂ 2 (spectatorRestVolume m n))
    (hD : ∀ v j, (D v).val j = T (v.val j))
    (hT : ∀ (π : SignedPhasePartition (2+m+n)), FieldMany π → ∀ u, ∃ v,
      Tendsto (fun t => T (fieldRestPhase c ϑ π t u) - fieldRestPhase c ϑ π t v)
        (times out) (𝓝 0)) :
    FieldAction out (fieldFamilies x) (fieldPackets c m n)
      ((lowerClock_cartesianRow c ϑ m n i).comp (D.comp (lowerClock_restInputCLM ϑ m n a))) := by
  apply FieldAction.families
  intro k e v
  let R := lowerClock_cartesianRow c ϑ m n i
  let A := lowerClock_restInputCLM (x := x) ϑ m n a
  by_cases hk : k = 2+m+n
  · subst k
    obtain ⟨V, hV⟩ := fieldRestInput_cells x ϑ a e v
    let s := fieldManyPartitions (2+m+n)
    have hsum (π : SignedPhasePartition (2+m+n)) (hπ : π ∈ s) :
        (fun t => R (D (fieldRestModulate c ϑ π t (V π)))) ∈
          fieldClose out (fieldPackets c m n) := by
      have hp := mem_fieldManyPartitions.mp hπ
      obtain ⟨f, hf⟩ := fieldRestForward c ϑ i π out D T hD (hT π hp) (V π)
      exact fieldClose_of_sub (fieldClose_base out (fieldPackets_mem c hp f)) hf
    have heq : (fun t => R (D (A (e.family x v t)))) =
        ∑ π ∈ s, (fun t => R (D (fieldRestModulate c ϑ π t (V π)))) := by
      funext t
      rw [Finset.sum_apply]
      change R (D (lowerClock_restInputCLM ϑ m n a (e.family x v t))) = _
      rw [hV, map_sum, map_sum]
    change (fun t => R (D (A (e.family x v t)))) ∈ _
    rw [heq]
    exact (fieldClose out (fieldPackets c m n)).sum_mem hsum
  · have hz : (fun t => R (D (A (e.family x v t)))) = 0 := by
      funext t
      change R (D (lowerClock_restInputCLM ϑ m n a (e.family x v t))) = 0
      rw [fieldRestInput_zero x ϑ m n a _ (e.other x v t (Ne.symm hk)), map_zero, map_zero]
    change (fun t => R (D (A (e.family x v t)))) ∈ _
    rw [hz]
    exact (fieldClose out (fieldPackets c m n)).zero_mem

theorem fieldRawForward {c : Constants} (x : Realized c) (ϑ : Cutoff) {m n : ℕ}
    (a : Spins n) (i : Spins (2+m)) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldPackets c m n) (lowerClock_rawColumn ϑ m n a i) := by
  have h := fieldColumnForward x ϑ a i out (ContinuousLinearMap.id ℂ _)
    (ContinuousLinearMap.id ℂ _) (fun _ _ => rfl) (fun π _ u => ⟨u, by
      simpa only [ContinuousLinearMap.id_apply, sub_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : Lp ℂ 2 (spectatorRestVolume m n)))
          (times out) (𝓝 0))⟩)
  simpa only [ContinuousLinearMap.id_comp, lowerClock_rawColumn] using h

theorem fieldPVForward {c : Constants} (x : Realized c) (ϑ : Cutoff) {w : ℝ}
    (hw : WidthValid (some w)) {m n : ℕ} (a : Spins n) (i : Spins (2+m)) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldPackets c m n) (lowerClock_conjugateColumn ϑ w m n a i 0) :=
  fieldColumnForward x ϑ a i out (lowerClock_screenedConjugate c ϑ w m n 0)
    (fieldRestWidth ϑ (some w) m n) (fieldRestConjugate_zero c ϑ w m n)
    (fun π _ u => fieldRestPhase_width c ϑ hw π out u)

end QG.Scalar.Scattering
