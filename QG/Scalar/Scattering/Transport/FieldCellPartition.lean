import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds

/-! A single finite truncation of the free energy mesh works at every
date of a field family. It suffices to test an operator on each cell. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay UpperClock
open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private upperEnergyEvent upperEnergy_partition from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds

variable {c : Constants} {x : Realized c} {k : ℕ}

theorem FieldEnergy.energy (e : FieldEnergy c k) (x : Realized c) {D : Set ℝ}
    (hD : MeasurableSet D) (v : x.H.E) (t : ℝ) :
    e.family x (x.F.energy.P D v) t = x.F.energy.P D (e.family x v t) := by
  apply wave_extensionality x.F
  intro n
  by_cases hn : n = k
  · subst n
    unfold FieldEnergy.family
    filter_upwards [(fieldSectorPhase_wave x e.measurable e.symm t (x.F.energy.P D v)).1,
      energy_wave x hD k (fieldSectorPhase x e.measurable t v), energy_wave x hD k v,
      (fieldSectorPhase_wave x e.measurable e.symm t v).1] with q h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    split <;> simp
  filter_upwards [e.other x (x.F.energy.P D v) t hn, energy_wave x hD n (e.family x v t),
    e.other x v t hn] with q h₁ h₂ h₃
  simp only [h₁, h₂, h₃, Pi.zero_apply, ite_self]

/-- Cellwise action suffices, since each modulating operator has norm
at most one on the sum of the omitted cells. -/
theorem fieldAction_of_cells (x : Realized c) (M : UpperMesh) (T : Op x.H) (out : Bool)
    (hlow : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (T * x.F.energy.P (Iio (c.mass * M.B))))
    (hcell : ∀ j, FieldAction out (fieldFamilies x) (fieldFamilies x)
      (T * cellProjection x M j)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) T := by
  let P (j : ℕ) := x.F.energy.P (upperEnergyEvent c M j)
  have hm (j : ℕ) : MeasurableSet (upperEnergyEvent c M j) := by
    cases j with
    | zero => exact measurableSet_Iio
    | succ j => exact cellEvent_measurable c M j
  have ha (j : ℕ) : FieldAction out (fieldFamilies x) (fieldFamilies x) (T * P j) := by
    cases j with
    | zero => exact hlow
    | succ j => exact hcell j
  apply FieldAction.families
  intro k e v
  have hu := e.mem x v
  apply fieldClose_approx
  intro ε hε
  have hsum : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, P j v) atTop (𝓝 v) :=
    upperEnergy_partition x M v
  have ht := (tendsto_iff_dist_tendsto_zero.mp hsum).const_mul ‖T‖
  rw [mul_zero] at ht
  obtain ⟨s,hs⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let w := ∑ j ∈ s, P j v
  have hw : (fun t => T (e.family x w t)) ∈ fieldClose out (fieldFamilies x) := by
    have he : (fun t => T (e.family x w t)) = ∑ j ∈ s, fun t => T (P j (e.family x v t)) := by
      funext t
      have hp (j : ℕ) : fieldSectorPhase x e.measurable t (P j v) = P j (e.family x v t) :=
        e.energy x (hm j) v t
      simp only [w, FieldEnergy.family, map_sum, Finset.sum_apply, hp]
    rw [he]
    exact Submodule.sum_mem _ fun j _ => ha j _ hu
  refine ⟨_, hw, Eventually.of_forall fun t => ?_⟩
  have hε' : ‖T‖ * ‖v - w‖ < ε := by rw [← dist_eq_norm, dist_comm]; exact hs
  rw [← map_sub, show e.family x v t - e.family x w t = e.family x (v-w) t from
    (map_sub (fieldSectorPhase x e.measurable t) v w).symm]
  exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (fieldEnergy_family_norm_le x e (v-w) t) (norm_nonneg _)).trans hε'.le)

end QG.Scalar.Scattering
