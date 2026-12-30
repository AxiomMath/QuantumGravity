import QG.Scalar.Scattering.Reserves.ReserveAxialHalfLane
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! Physical scalar reflection of the closed reserve lanes. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open QG.Scalar.Binding.RowSign (weight wave_sign)

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem transport_weight (B : Four → Four) (q : Shell n) (u : Spins n → ℂ) (i : Spins n) :
    weight i * transport B q u i = transport B q (fun r => weight r * u r) i := by
  unfold transport
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : ∀ l : Fin n, r l = sc ↔ i l = sc
  · have hw : weight i = weight r := by
      unfold weight
      exact Finset.prod_congr rfl fun l _ => if_congr (h l).symm rfl rfl
    rw [hw]
    ring
  · have hbad : ∃ l : Fin n, ¬ (r l = sc ↔ i l = sc) := not_forall.mp h
    obtain ⟨l, hl⟩ := hbad
    have hz : componentTransport B (q l) (r l) (i l) = 0 := by
      cases hr : r l with
      | inl a =>
        cases hi : i l with
        | inl b => exact (hl (by simp [sc, hr, hi])).elim
        | inr b => simp [componentTransport]
      | inr a =>
        cases hi : i l with
        | inl b => simp [componentTransport]
        | inr b => exact (hl (by cases a; cases b; simp [sc, hr, hi])).elim
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hz]
    simp

private theorem reserve_sign_wave (p : Profile c M ϑ j) (u : ShapeField n) (k : Shell n) (i : Spins n) :
    weight i * cartesian c (transportedProfile p u) k i =
      cartesian c (transportedProfile p (fun P q r => weight r * u P q r)) k i := by
  unfold cartesian transportedProfile
  by_cases h : massShell (c.hbar • k)
  · simp only [ite_eq_left h, ← transport_weight]
    ring
  · simp [h]

/-- Scalar reflection preserves the exact support condition on rest shapes. -/
theorem reserveTensorRange_sign (x : Realized c) (p : Profile c M ϑ j)
    {U : Space3 → Set (Shell n)} {v : x.H.E} (hv : tensorRange x p U v) :
    tensorRange x p U (x.θ.boundary.symmetry.sign v) := by
  obtain ⟨hzero, u, hu, hw⟩ := hv
  refine ⟨?_, fun P q i => weight i * u P q i, ?_, ?_⟩
  · intro l hl
    filter_upwards [wave_sign x.θ.boundary.symmetry l v, hzero l hl] with k hk hz
    funext i
    simp [hk, hz]
  · intro P q hq
    funext i
    simp [hu P q hq]
  · filter_upwards [wave_sign x.θ.boundary.symmetry n v, hw] with k hk hkw
    funext i
    rw [hk, hkw, reserve_sign_wave]

theorem reserveHalfLane_sign (x : Realized c) (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) {v : x.H.E}
    (hv : v ∈ (reserveHalfLane x C ϑ j m hfloor right).range) :
    x.θ.boundary.symmetry.sign v ∈ (reserveHalfLane x C ϑ j m hfloor right).range :=
  let lane := reserveHalfLane x C ϑ j m hfloor right
  (lane.exactRange _).mpr (reserveTensorRange_sign x _ ((lane.exactRange v).mp hv))

end QG.Scalar.Scattering
