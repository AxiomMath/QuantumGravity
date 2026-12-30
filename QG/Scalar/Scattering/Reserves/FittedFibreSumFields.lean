import QG.Scalar.Scattering.Reserves.FittedFibreSumPointwise
import QG.Scalar.Scattering.Reserves.FourReserveInternalMate

/-! Measurable representatives of the forward and adjoint fibre sums.
Both operators are defined to vanish off a common measurable conull set. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Scalar.Binding
open scoped Classical Topology

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)
open private FibreClass fibreClass from QG.Scalar.Scattering.Reserves.FittedFibreSumPointwise

local notation "K" => internalFibreHilbert

private theorem fibreSum_covariant {ι : Type*} (C : InternalFibre →+ InternalFibre)
    (hC : Continuous C) {f g : ι → InternalFibre} {u v : InternalFibre}
    (hu : HasSum f u) (hv : HasSum g v) (h : ∀ i, g i = C (f i)) : v = C u :=
  hv.unique ((hu.map C hC).congr_fun fun i => h i)

private theorem fibreClassMap_sign (P : Space3) (i : FibreClass) (L : Op K)
    (hr : L * fibreClass P i = L) (hl : fibreClass P i * L = L) (v : InternalFibre) :
    L (internalScalarSign v) = internalScalarSign (L v) := by
  let U := physicalAxialAction P
  let D := fibreClass P i
  change L (U.sign v) = U.sign (L v)
  have hC := U.classProjection_commutes (-i.1) i.2 U.sign.toLinearIsometry.toContinuousLinearMap
    U.sign_rotation (fun _ => rfl) v
  have hD (w : InternalFibre) : U.sign (D w) = AxialAction.paritySign i.2 • D w :=
    (U.classProjection_apply_action (-i.1) i.2 w).2
  have hLim : U.sign (L v) = AxialAction.paritySign i.2 • L v := by
    have h := hD (L v)
    rwa [show D (L v) = L v from DFunLike.congr_fun hl v] at h
  calc
    _ = L (D (U.sign v)) := (DFunLike.congr_fun hr _).symm
    _ = L (U.sign (D v)) := congrArg L hC.symm
    _ = _ := by rw [hD, map_smul, show L (D v) = L v from DFunLike.congr_fun hr v, hLim]

set_option maxHeartbeats 900000 in
/-- Assemble the class operators on the original physical momentum base.
The simultaneous conclusions hold on a common conull set. Covariance is
asserted almost everywhere for each fixed spatial rotation. -/
theorem exists_measurable_physicalFibrePartialSum
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    (X Z : Space3 → Op K) (L : ℤ → Bool → Space3 → Op K)
    (hProj : ∀ᵐ P ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P))
    (hReduce : ∀ᵐ P ∂volume, ∀ s odd,
      Commute (fibreClass P (s, odd)) (X P) ∧ Commute (fibreClass P (s, odd)) (Z P))
    (hMeas : ∀ s odd (w : Space3 → InternalFibre), Measurable w →
      Measurable (fun P => L s odd P (w P)) ∧ Measurable (fun P => (L s odd P).adjoint (w P)))
    (hMate : ∀ s odd (P : Space3), P ≠ 0 → ∀ v : InternalFibre,
      L s odd (-P) (internalFibreMate v) = internalFibreMate (L s odd P v))
    (hRot : ∀ g : VacancySO3, ∀ s odd, ∀ᵐ P ∂volume, ∀ v : InternalFibre,
      L s odd (spatial g P) (representation g v) = representation g (L s odd P v))
    (hL : ∀ᵐ P ∂volume, ∀ s odd,
      let D := fibreClass P (s, odd)
      (L s odd P).adjoint * L s odd P = D * X P ∧
      L s odd P * (L s odd P).adjoint = D * Z P ∧
      L s odd P * D = L s odd P ∧ D * L s odd P = L s odd P) :
    ∃ A : Space3 → Op K,
      (∀ (w : Space3 → InternalFibre), Measurable w →
        Measurable (fun P => A P (w P)) ∧ Measurable (fun P => (A P).adjoint (w P))) ∧
      (∀ P v, ‖A P v‖ ≤ ‖v‖ ∧ ‖(A P).adjoint v‖ ≤ ‖v‖) ∧
      (∀ᵐ P ∂volume,
        (∀ v, HasSum (fun i : ℤ × Bool => L i.1 i.2 P v) (A P v) ∧
          HasSum (fun i : ℤ × Bool => (L i.1 i.2 P).adjoint v) ((A P).adjoint v)) ∧
        (A P).adjoint * A P = X P ∧ A P * (A P).adjoint = Z P ∧
        (∀ s odd, A P * fibreClass P (s, odd) = L s odd P ∧
          fibreClass P (s, odd) * A P = L s odd P)) ∧
      (∀ᵐ P ∂volume, ∀ v, A P (internalScalarSign v) = internalScalarSign (A P v)) ∧
      (∀ᵐ P ∂volume, ∀ v, A (-P) (internalFibreMate v) = internalFibreMate (A P v)) ∧
      (∀ g : VacancySO3, ∀ᵐ P ∂volume, ∀ v,
        A (spatial g P) (representation g v) = representation g (A P v)) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := internalFibreHilbert.separable
  let E : Set Space3 := {P | IsStarProjection (X P) ∧ IsStarProjection (Z P) ∧
    (∀ s odd, Commute (fibreClass P (s, odd)) (X P) ∧ Commute (fibreClass P (s, odd)) (Z P)) ∧
    (∀ s odd, let D := fibreClass P (s, odd)
      (L s odd P).adjoint * L s odd P = D * X P ∧
      L s odd P * (L s odd P).adjoint = D * Z P ∧
      L s odd P * D = L s odd P ∧ D * L s odd P = L s odd P)}
  have hE : ∀ᵐ P ∂volume, P ∈ E := by
    filter_upwards [hProj, hReduce, hL] with P hp hr hl
    exact ⟨hp.1, hp.2, hr, hl⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hE)
  have hGood (P : Space3) (hP : P ∉ N) := by
    have he : P ∈ E := by_contra fun hp => hP (hN hp)
    exact exists_physicalFibrePartialSum P (X P) (Z P) (fun i => L i.1 i.2 P)
      he.1 he.2.1 (fun i => he.2.2.1 i.1 i.2) (fun i => he.2.2.2 i.1 i.2)
  let A (P : Space3) : Op K := if hP : P ∉ N then (hGood P hP).choose else 0
  have hSpec (P : Space3) (hP : P ∉ N) :
      (∀ v, HasSum (fun i : FibreClass => L i.1 i.2 P v) (A P v) ∧
        HasSum (fun i : FibreClass => (L i.1 i.2 P).adjoint v) ((A P).adjoint v)) ∧
      (∀ v, ‖A P v‖ ≤ ‖v‖ ∧ ‖(A P).adjoint v‖ ≤ ‖v‖) ∧
      (A P).adjoint * A P = X P ∧ A P * (A P).adjoint = Z P ∧
      (∀ i : FibreClass, A P * fibreClass P i = L i.1 i.2 P ∧ fibreClass P i * A P = L i.1 i.2 P) := by
    rw [show A P = (hGood P hP).choose from dite_eq_left hP]
    exact (hGood P hP).choose_spec
  have hAE : ∀ᵐ P ∂volume, P ∉ N := by
    apply ae_iff.mpr
    rw [show {P : Space3 | ¬ P ∉ N} = N from Set.ext fun _ => not_not]
    exact hN0
  have hNorm (P : Space3) (v : InternalFibre) : ‖A P v‖ ≤ ‖v‖ ∧ ‖(A P).adjoint v‖ ≤ ‖v‖ := by
    by_cases hP : P ∉ N
    · exact (hSpec P hP).2.1 v
    · simp only [A, dite_eq_right hP, map_zero, zero_apply, norm_zero]
      exact ⟨norm_nonneg _, norm_nonneg _⟩
  have hEval (D : Space3 → Op K) (J : FibreClass → Space3 → Op K)
      (w : Space3 → InternalFibre) (hJ : ∀ i, Measurable (fun P => J i P (w P)))
      (hBad : ∀ P ∈ N, D P (w P) = 0)
      (hGood : ∀ P ∉ N, HasSum (fun i => J i P (w P)) (D P (w P))) :
      Measurable (fun P => D P (w P)) := by
    let f (I : Finset FibreClass) (P : Space3) := Nᶜ.indicator
      (fun P => ∑ i ∈ I, J i P (w P)) P
    have hf (I : Finset FibreClass) : Measurable (f I) :=
      (Finset.measurable_sum I (fun i _ => hJ i)).indicator hNm.compl
    apply measurable_of_tendsto_metrizable' atTop hf
    rw [tendsto_pi_nhds]
    intro P
    by_cases hP : P ∉ N
    · exact (hGood P hP).congr fun I => (indicator_of_mem hP _).symm
    · rw [hBad P (not_not.mp hP)]
      exact tendsto_const_nhds.congr fun I => (indicator_of_notMem hP _).symm
  refine ⟨A, ?_, hNorm, ?_, ?_, ?_, ?_⟩
  · intro w hw
    refine ⟨hEval A (fun i P => L i.1 i.2 P) w (fun i => (hMeas i.1 i.2 w hw).1) ?_ ?_,
      hEval (fun P => (A P).adjoint) (fun i P => (L i.1 i.2 P).adjoint) w
        (fun i => (hMeas i.1 i.2 w hw).2) ?_ ?_⟩
    · intro P hP
      rw [show A P = 0 from dite_eq_right (not_not.mpr hP), zero_apply]
    · exact fun P hP => ((hSpec P hP).1 (w P)).1
    · intro P hP
      rw [show A P = 0 from dite_eq_right (not_not.mpr hP), map_zero, zero_apply]
    · exact fun P hP => ((hSpec P hP).1 (w P)).2
  · exact hAE.mono fun P hP => ⟨(hSpec P hP).1, (hSpec P hP).2.2.1,
      (hSpec P hP).2.2.2.1, fun s odd => (hSpec P hP).2.2.2.2 (s, odd)⟩
  · filter_upwards [hAE, hL] with P hP hLP
    intro v
    exact fibreSum_covariant (ι := FibreClass) internalScalarSign.toLinearIsometry.toLinearMap.toAddMonoidHom
      internalScalarSign.continuous ((hSpec P hP).1 v).1 ((hSpec P hP).1 (internalScalarSign v)).1
      (fun i => fibreClassMap_sign P i (L i.1 i.2 P) (hLP i.1 i.2).2.2.1 (hLP i.1 i.2).2.2.2 v)
  · have hNotZero : ∀ᵐ P : Space3 ∂volume, P ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hAE, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hAE, hNotZero]
      with P hp hn hP
    intro v
    exact fibreSum_covariant (ι := FibreClass) internalFibreMate.toLinearMap.toAddMonoidHom internalFibreMate.continuous
      ((hSpec P hp).1 v).1 ((hSpec (-P) hn).1 (internalFibreMate v)).1
      (fun i => hMate i.1 i.2 P hP v)
  · intro g
    have hR : ∀ᵐ P ∂volume, ∀ i : FibreClass, ∀ v : InternalFibre,
        L i.1 i.2 (spatial g P) (representation g v) = representation g (L i.1 i.2 P v) :=
      ae_all_iff.mpr fun i => hRot g i.1 i.2
    filter_upwards [hAE, (spatial g).measurePreserving.quasiMeasurePreserving.ae hAE, hR] with P hp hgp hrot
    intro v
    exact fibreSum_covariant (ι := FibreClass) (representation g).toLinearIsometry.toLinearMap.toAddMonoidHom
      (representation g).continuous ((hSpec P hp).1 v).1 ((hSpec _ hgp).1 (representation g v)).1
      (fun i => hrot i v)

end QG.Scalar.Scattering
