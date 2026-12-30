import QG.Scalar.Laboratory.Dials.LabCircleFourierCompact
import QG.Scalar.Laboratory.Dials.DialOccupationSlice

/-! The zero-clock multiplicity space through the full dated fibre
trajectory and the translated pulse. -/

noncomputable section

open AddCircle Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply Recognition ContinuousLinearMap
open ScalarModel.Lab (Ordinary Means Step)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

local instance labZeroClockPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

/-- Commutation of a bounded operator with the physical drive is
preserved by the same translated trajectory on the closed active span. -/
theorem labCircle_operator_commutes_on_trajectory {C : Circle D S ε y g t}
    (P : Trajectory C) {Q : Op x.H} {θ a : ℝ} (hθ : |θ| ≤ C.Δ)
    (ha : a ∈ Icc (-S) (4*S))
    (hC : ∀ z ∈ Icc (-S) a, Commute Q (C.B (z/S + θ))) (v : x.H.E) :
    Q (P.U θ a v) = P.U θ a (Q v) := by
  let u (z : ℝ) := (P.U θ z).symm (Q (P.U θ z v))
  have hD (z : ℝ) (hz : z ∈ Icc (-S) a) : HasDerivAt u 0 z := by
    have hz' := Icc_subset_Icc le_rfl ha.2 hz
    have hv₀ := P.derivative θ hθ z hz' v
    have hv₁ := P.derivative θ hθ z hz' ((P.U θ z).symm (Q (P.U θ z v)))
    have hh := Fields.inverse_unitary_column_deriv
      (fun b => (P.derivative θ hθ z hz' b).continuousAt)
      hv₁ (Q.restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt z hv₀)
    have hQ (b : x.H.E) : Q (C.B (z/S+θ) b) = C.B (z/S+θ) (Q b) :=
      DFunLike.congr_fun (hC z hz).eq b
    simpa only [u, Function.comp_apply, coe_restrictScalars', map_smul, smul_apply,
      LinearIsometryEquiv.apply_symm_apply, hQ, sub_self, map_zero] using hh
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun _ => (0 : x.H.E)) (fun z hz => (hD z hz).hasDerivWithinAt)
    (fun _ _ => (norm_zero : ‖(0 : x.H.E)‖ = 0).le) a ⟨ha.1, le_rfl⟩
  have he : u a = u (-S) := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
  have hStart (b : x.H.E) : P.U θ (-S) b = b := P.initial θ hθ b
  have hStart' : u (-S) = Q v := by
    apply (P.U θ (-S)).injective
    rw [show P.U θ (-S) (u (-S)) = Q (P.U θ (-S) v) by
          exact (P.U θ (-S)).apply_symm_apply _,
        hStart, hStart]
  rw [hStart'] at he
  simpa only [u, LinearIsometryEquiv.apply_symm_apply] using congrArg (P.U θ a) he

variable {r : ℕ} {T : Columns x.H (Clock r → ℕ)}

private theorem labZeroClock_fixed_iff (v : x.H.E) :
    projector (T.V 0) v = v ↔ v ∈ range (T.V 0) := by
  constructor
  · intro h
    exact ⟨(T.V 0).toContinuousLinearMap.adjoint v, h⟩
  · rintro ⟨u, rfl⟩
    change T.V 0 ((T.V 0).toContinuousLinearMap.adjoint (T.V 0 u)) = T.V 0 u
    rw [adjointIso]

/-- The transported physical profile stays in the ordinary zero-clock
space when its initial offset columns and drive preserve that space.
Outside the actual pulse its column is exactly zero. -/
theorem labCircleProfileMap_mem_zeroClock {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) {v : ℝ → x.H.E} (hv : Continuous v)
    (hV : ∀ θ, |θ| ≤ C.Δ → v θ ∈ range (T.V 0))
    (hC : ∀ z ∈ Icc (-1-C.Δ) (4+C.Δ), Commute (projector (T.V 0)) (C.B z))
    (a : Icc (-S) (4*S)) (b : AddCircle (16 : ℝ)) :
    labCircleProfileMap P hS hv a b ∈ range (T.V 0) := by
  let z := (equivIoc (16 : ℝ) (-8) b : ℝ)
  let θ := z - (a : ℝ)/S
  change C.ψ (-1+θ) • P.U θ a (v θ) ∈ range (T.V 0)
  by_cases hθ : |θ| ≤ C.Δ
  · apply (labZeroClock_fixed_iff (T := T) _).mp
    rw [map_smul, labCircle_operator_commutes_on_trajectory P hθ a.property _ (v θ),
      (labZeroClock_fixed_iff _).mpr (hV θ hθ)]
    intro u hu
    have hLo : -1 ≤ u / S := (le_div_iff₀ hS).mpr (by linarith [hu.1])
    have hHi : u / S ≤ 4 := (div_le_iff₀ hS).mpr (hu.2.trans a.property.2)
    have hΘ := abs_le.mp hθ
    exact hC _ ⟨by linarith [hΘ.1], by linarith [hΘ.2]⟩
  · have hψ : C.ψ (-1+θ) = 0 := by
      by_contra hn
      have h := C.pulse.2.1 (subset_closure hn)
      exact hθ (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
    rw [hψ, zero_smul]
    exact ⟨0, map_zero _⟩

end QG.Scalar.Laboratory
