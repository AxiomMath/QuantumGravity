import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureNaturalConeLog
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeSpectrumIdentity

/-! Relative polar transport on the original commutant and the case of
an unchanged commutant state. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped ClosedSubmodule ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private generated_mem_adjoint from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport

variable {K : Hilbert} {hbar : ℝ}

/-- A polar realization for the replacement state supplies the relative
root of the original closed form, even when the two witnesses were
constructed separately. -/
theorem relativeNaturalConePolar_of_equal_state {M : Algebra K}
    (hM : ∀ T ∈ M, T.adjoint ∈ M) {o v η : K.E}
    (A D : Spectrum K) (hA : A.nonnegative) (hD : D.nonnegative)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (hInv : Function.Involutive J) (hη : J η = η)
    (hEq : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪η,T η⟫_ℂ)
    (hDomA : ∀ x, x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M o v)
    (hNormA : ∀ x a r, (x,a) ∈ relativePairGraph M o v → Graph A.root x r → ‖r‖ ^ 2 = ‖a‖ ^ 2)
    (hGraphD : ∀ x a : K.E, (x,a) ∈ relativePairGraph M o η ↔ Graph D.root x (J.symm a)) :
    RelativeNaturalConePolar M o v A J := by
  have hDomD (x : K.E) : x ∈ D.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M o η := by
    rw [graphExists]
    exact ⟨fun ⟨r,hr⟩ => ⟨J r,(hGraphD x (J r)).mpr (by simpa only [J.symm_apply_apply] using hr)⟩,
      fun ⟨a,ha⟩ => ⟨J.symm a,(hGraphD x a).mp ha⟩⟩
  have hNormD (x a r : K.E) (ha : (x,a) ∈ relativePairGraph M o η)
      (hr : Graph D.root x r) : ‖r‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [graphUnique hr ((hGraphD x a).mp ha), J.symm.norm_map]
  have hEqRoot := (relativeSpectra_graph_eq_of_equal_state hM A D hA hD J hEq
    hDomA hNormA hDomD hNormD).2
  have hSymm (a : K.E) : J.symm a = J a :=
    J.injective ((J.apply_symm_apply a).trans (hInv a).symm)
  refine ⟨η,hη,fun T hT => (hEq T hT).symm,fun T hT => (hEqRoot _ _).mpr ?_⟩
  rw [← hSymm]
  exact (hGraphD _ _).mp (subset_closure ⟨T,hT,rfl⟩)

/-- Applying a unitary from the observation algebra preserves the vacuum
state on its ordinary commutant. -/
theorem unitary_algebra_commutant_state {M : Algebra K} (U : Unitary K K)
    (hU : unitaryOp U ∈ M) (o : K.E) :
    ∀ T ∈ commutant M, ⟪U o,T (U o)⟫_ℂ = ⟪o,T o⟫_ℂ := by
  intro T hT
  have he : T (U o) = U (T o) := DFunLike.congr_fun (hT (unitaryOp U) hU).eq o
  rw [he]
  exact U.inner_map_map _ _

/-- Equality with the vacuum state on the ordinary commutant supplies
the relative polar identity with the original vacuum representative. -/
theorem relativePolarOnEnclosure_of_vacuum_state (F : Fock K hbar)
    (S : ClosedSubmodule ℝ dialScreen) (v : K.E)
    (hEq : ∀ T ∈ commutant (generated (screenWeylGenerators F S.toSubmodule)),
      ⟪v,T v⟫_ℂ = ⟪F.o,T F.o⟫_ℂ) :
    RelativePolarOnEnclosure F S v := by
  intro D A J hD hA _ hGraphD hInv hVac hDomA hNormA
  exact relativeNaturalConePolar_of_equal_state (fun _ hT => generated_mem_adjoint hT)
    A D hA hD J hInv hVac hEq hDomA hNormA hGraphD

/-- If the physical comparison vector has the vacuum commutant state,
the actual vacuum is the relative polar representative and the
integrated bound needs no separate natural-cone hypothesis. -/
theorem physical_enlarged_relative_log_of_vacuum_state {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) (v : x.H.E) (hv : ‖v‖ = 1)
    (hEq :
      let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
      ∀ T ∈ commutant (generated (screenWeylGenerators x.F S.toSubmodule)),
        ⟪v,T v⟫_ℂ = ⟪x.F.o,T x.F.o⟫_ℂ) :
    let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
    let M := generated (screenWeylGenerators x.F S.toSubmodule)
    ∃ (A W : Spectrum x.H) (KR : Spectrum areaEnclosureScreenHilbert),
      A.nonnegative ∧ W.nonnegative ∧
      coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) = W.operator.graph ∧
      (∀ (s : ℝ), 0 < s → ∀ (b : x.H.E) (X : Op x.H), X.adjoint ∈ M →
        areaColumnTrial s b v x.F.o X ≤ ∫ k, k / (s+k) ∂A.law b) ∧
      ∀ b, (∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b) ≤
        2 * ∫⁻ k, ENNReal.ofReal (Real.log (1+k^2)) ∂W.law b := by
  exact physical_enlarged_relative_log_of_naturalCone B t R hR v hv
    (relativePolarOnEnclosure_of_vacuum_state x.F _ v hEq)

end QG.Scalar.Laboratory.Enlargement
