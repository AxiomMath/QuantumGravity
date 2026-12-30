import QG.Scalar.Scattering.Reserves.ReserveProjectionDecay
import QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

/-! The full radial profile range is invariant under physical momentum
cuts and consists entirely of positive-occupation vectors. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open CellReserve RadialDelay LogMass
open BindingSourceBundle (InternalFibre MomentumBundle)
open private reserveColumn reserveColumn_profile from QG.Scalar.Scattering.Reserves.ReserveClosed
open private exists_trialPositiveProjectionFibre from QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

private theorem cartesian_reserveProfile_cut {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}
    (p : Profile c M ϑ j) (u : ShapeField (2+n)) (B : Set Space3) (a : ℂ)
    (k : Shell (2+n)) :
    cartesian c (transportedProfile p (fun P q => if P ∈ B then a • u P q else 0)) k =
      if (total (c.hbar • k)).2 ∈ B then a • cartesian c (transportedProfile p u) k else 0 := by
  let cut : ShapeField (2+n) := fun P q => if P ∈ B then a • u P q else 0
  change cartesian c (transportedProfile p cut) k = _
  rw [reserveColumn_profile p cut k, reserveColumn_profile p u k]
  unfold cut
  split_ifs with h
  · rw [map_smul]
  · rw [map_zero]

private theorem reserve_shell_momentum (c : Constants) {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar k).2 = (total (c.hbar • k)).2 := by
  rw [QG.Boson.freeTotal_space]
  simp only [total, Prod.snd_sum, nullVec, Pi.smul_apply]

private theorem reserveRange_preserved_by_momentum {c : Constants} {M : UpperMesh} {ϑ : Cutoff}
    {j n : ℕ} (x : Realized c) (p : Profile c M ϑ j) (B : Set Space3) (hB : MeasurableSet B)
    {v : x.H.E} (hv : tensorRange (n := 2+n) x p (fun _ => univ) v) :
    tensorRange (n := 2+n) x p (fun _ => univ) (x.F.charge.P (Prod.snd ⁻¹' B) v) := by
  obtain ⟨hz, u, _, hw⟩ := hv
  refine ⟨?_, fun P q => if P ∈ B then (1 : ℂ) • u P q else 0, (fun _ _ h => (h (mem_univ _)).elim), ?_⟩
  · intro l hl
    filter_upwards [x.F.particles (Prod.snd ⁻¹' B) (measurable_snd hB) l v, hz l hl] with k h₁ h₂
    rw [h₁, h₂]
    simp only [ite_self, Pi.zero_apply]
  · filter_upwards [x.F.particles (Prod.snd ⁻¹' B) (measurable_snd hB) (2+n) v, hw] with k h₁ h₂
    rw [h₁, h₂, cartesian_reserveProfile_cut]
    change (if (freeTotal c.hbar k).2 ∈ B then _ else _) = _
    rw [reserve_shell_momentum]
    simp only [one_smul]

private theorem reserveRange_kills_vacuum {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}
    (x : Realized c) (p : Profile c M ϑ j) {v : x.H.E}
    (hv : tensorRange (n := 2+n) x p (fun _ => univ) v) : x.F.number.P {(0 : ℝ)} v = 0 := by
  apply wave_extensionality x.F
  intro l
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hZero : x.F.wave l 0 =ᵐ[volume] 0 := Fields.wave_zero S l
  by_cases hl : l = 0
  · subst l
    filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) 0 v,
      hv.1 0 (by omega), hZero] with k h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [Pi.zero_apply, ite_self]
  · have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) l v, hZero] with k h₁ h₂
    rw [h₁, h₂]
    simp only [mem_singleton_iff, hl', ite_false, Pi.zero_apply]

private theorem reserveProjection_commutes {H : Hilbert} {U : Submodule ℂ H.E}
    [U.HasOrthogonalProjection] {E : Op H} (hE : IsSelfAdjoint E)
    (hPreserve : ∀ v ∈ U, E v ∈ U) : Commute U.starProjection E := by
  let P := U.starProjection
  have hFixed : P * (E * P) = E * P := by
    apply ContinuousLinearMap.ext
    intro v
    exact Submodule.starProjection_eq_self_iff.mpr (hPreserve _ (U.starProjection_apply_mem v))
  have hP : IsSelfAdjoint P := isSelfAdjoint_starProjection U
  have hAdj := congrArg star hFixed
  simp only [star_mul, hE.star_eq, hP.star_eq] at hAdj
  change P * E = E * P
  rw [← hAdj, mul_assoc, hFixed]

/-- The full radial reserve projection decays at both time ends. Its
positive Fock compression disintegrates as orthogonal projections in the
physical momentum bundle. -/
theorem exists_fittedFibreEnvelopeProjection [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}
    (x : Realized c) (p : Profile c M ϑ j) :
    ∃ (S : Op x.H) (Y : Space3 → Op internalFibreHilbert)
      (hVac : Commute S (x.F.number.P {(0 : ℝ)})),
      CellFrame.decaysOnFree x S ∧
      (∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x S hVac) w =ᵐ[volume]
        fun P => Y P (w P)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (Y P)) ∧
      (∀ v : x.H.E, tensorRange (n := 2+n) x p (fun _ => univ) v → S v = v) := by
  let U := reserveRange (n := n) x p (fun _ => univ)
  let : CompleteSpace U := (reserveRange_closed (n := n) x p (fun _ => univ)).completeSpace_coe
  let S := U.starProjection
  have hVac : Commute S (x.F.number.P {(0 : ℝ)}) := by
    apply reserveProjection_commutes (x.F.number.symm _ (measurableSet_singleton _))
    intro v hv
    rw [reserveRange_kills_vacuum x p (n := n) (show tensorRange x p _ v from hv)]
    exact U.zero_mem
  have hMom (B : Set Space3) (hB : MeasurableSet B) : Commute S (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    apply reserveProjection_commutes (x.F.charge.symm _ (measurable_snd hB))
    intro v hv
    exact reserveRange_preserved_by_momentum (n := n) x p B hB hv
  obtain ⟨Y, _, hY, hRep⟩ := exists_trialPositiveProjectionFibre x S
    ⟨isSelfAdjoint_starProjection U, (show IsStarProjection U.starProjection from isStarProjection_starProjection).1⟩ hVac hMom
  exact ⟨S, Y, hVac, reserveProjection_decays (n := n) x p (fun _ => univ), hRep, hY,
    fun _ hv => Submodule.starProjection_eq_self_iff.mpr hv⟩

end QG.Scalar.Scattering
