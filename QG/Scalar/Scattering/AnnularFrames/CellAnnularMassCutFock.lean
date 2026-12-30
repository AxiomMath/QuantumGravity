import QG.Scalar.Scattering.AnnularFrames.CellAnnularFockSymmetry
import QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry

/-! The literal positive mass cut in the original Fock space and its occupation charts. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass QG.Scalar.Binding

open private Diagonal sign_diagonal mate_diagonal rotation_diagonal
  freeTotal_neg freeTotal_rotate mass_rotate
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry

variable {c : Constants}

/-- The fixed space of the original free invariant-mass projection. -/
def massCutFock (x : Realized c) (massFloor : ℝ) : Submodule ℂ x.H.E where
  carrier := {v | massCut x massFloor v = v}
  zero_mem' := map_zero _
  add_mem' {v w} hv hw := by
    change massCut x massFloor (v + w) = v + w
    rw [map_add, show massCut x massFloor v = v from hv, show massCut x massFloor w = w from hw]
  smul_mem' a v hv := by
    change massCut x massFloor (a • v) = a • v
    rw [map_smul, show massCut x massFloor v = v from hv]

theorem isClosed_massCutFock (x : Realized c) (massFloor : ℝ) :
    IsClosed (massCutFock x massFloor : Set x.H.E) :=
  isClosed_eq (massCut x massFloor).continuous continuous_id

theorem massCut_idempotent (x : Realized c) (massFloor : ℝ) (v : x.H.E) :
    massCut x massFloor (massCut x massFloor v) = massCut x massFloor v := by
  let B := massEvent (c := c) massFloor
  have hB := massEvent_measurable (c := c) massFloor
  change (x.F.charge.P B * x.F.charge.P B) v = x.F.charge.P B v
  rw [← x.F.charge.inter B B hB hB, Set.inter_self]

private theorem massCut_diagonal (x : Realized c) (massFloor : ℝ) :
    Diagonal x (massCut x massFloor) (fun _ k =>
      if freeTotal c.hbar k ∈ massEvent (c := c) massFloor then 1 else 0) := by
  intro n v
  filter_upwards [x.F.particles (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor) n v] with k hk
  change x.F.wave n (massCut x massFloor v) k = _ at hk
  rw [hk]
  split_ifs <;> simp

theorem massCut_sign (x : Realized c) (massFloor : ℝ) (v : x.H.E) :
    massCut x massFloor (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (massCut x massFloor v) :=
  sign_diagonal x (massCut_diagonal x massFloor) v

theorem massCut_mate (x : Realized c) (massFloor : ℝ) (v : x.H.E) :
    massCut x massFloor (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (massCut x massFloor v) := by
  apply mate_diagonal x (massCut_diagonal x massFloor) _ v
  intro n k
  simp only [freeTotal_neg, massEvent, Set.mem_ofPred_eq]
  have hm : invariantMass ((freeTotal c.hbar k).1, -(freeTotal c.hbar k).2) =
      invariantMass (freeTotal c.hbar k) := by
    simp [invariantMass, minkowski]
  rw [hm]
  by_cases h : massFloor ≤ invariantMass (freeTotal c.hbar k) / c.mass <;> simp [h]

theorem massCut_rotate (x : Realized c) (massFloor : ℝ) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (v : x.H.E) :
    massCut x massFloor (x.F.boost A v) = x.F.boost A (massCut x massFloor v) := by
  apply rotation_diagonal x (massCut_diagonal x massFloor) A hA _ v
  intro n k
  simp only [freeTotal_rotate, massEvent, Set.mem_ofPred_eq, mass_rotate]
  by_cases h : massFloor ≤ invariantMass (freeTotal c.hbar k) / c.mass <;> simp [h]

private theorem invariantMass_freeTotal_low (n : ℕ) (hn : n < 2) (k : Shell n) :
    invariantMass (freeTotal c.hbar k) = 0 := by
  rw [freeTotal_eq_total c]
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · simp [total, invariantMass, minkowski]
  · simp [total, invariantMass, minkowski_null_self]

/-- The original strictly positive mass floor kills the vacuum and the
one-particle sector of the massless Fock realization. -/
theorem massCut_wave_low (x : Realized c) {massFloor : ℝ} (hFloor : 0 < massFloor)
    (n : ℕ) (hn : n < 2) (v : x.H.E) :
    x.F.wave n (massCut x massFloor v) =ᵐ[volume] 0 := by
  filter_upwards [x.F.particles (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor) n v] with k hk
  change x.F.wave n (massCut x massFloor v) k = _ at hk
  rw [hk]
  have hB : freeTotal c.hbar k ∉ massEvent (c := c) massFloor := by
    change ¬ massFloor ≤ invariantMass (freeTotal c.hbar k) / c.mass
    rw [invariantMass_freeTotal_low n hn, zero_div]
    exact hFloor.not_ge
  simp only [ite_eq_right hB, Pi.zero_apply]

/-- In each physical occupation chart the same mass event acts solely in
the log-mass variable, with the original normalization by `c.mass`. -/
theorem fockVelocityRest_massCut (x : Realized c) (ϑ : Cutoff) (massFloor : ℝ)
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      (fockVelocityRest x ϑ n (massCut x massFloor v)).val z =
        if massFloor ≤ massAt ϑ z.1 / c.mass then (fockVelocityRest x ϑ n v).val z else 0 := by
  filter_upwards [fockVelocityRest_charge x ϑ n (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor) v] with z hz
  simp only [massEvent, Set.mem_ofPred_eq, invariantMass_mass_velocity] at hz
  by_cases h : massFloor ≤ massAt ϑ z.1 / c.mass
  · simpa only [massCut, ite_eq_left h] using hz
  · simpa only [massCut, ite_eq_right h] using hz

end QG.Scalar.Scattering.AnnularFrame
