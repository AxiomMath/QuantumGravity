import QG.Scalar.Scattering.Transport.FieldSpatialEnvelope
import QG.Scalar.Scattering.Collision.Generators.FullDatedEnds
import QG.Scalar.Scattering.Products.PoleSingleTest
import QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

/-! Weak decay for free translates of uniformly bounded reserve outputs. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

open private dated_free_add dated_free_inner from QG.Scalar.Scattering.Collision.Generators.FullDatedEnds
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

/-- The radial output is inverse free flight of a family in a fixed tensor range
with a common finite spatial envelope. -/
def RadialOutput {c : Constants} (x : Realized c) (ϑ : Cutoff) (u : ℝ → x.H.E) : Prop :=
  ∃ (M : UpperMesh) (j n : ℕ) (p : Profile c M ϑ j) (shapes : Space3 → Set (Shell (2+n)))
    (w : ℝ → x.H.E), FieldSpatialEnvelope x w ∧ (∀ t, tensorRange x p shapes (w t)) ∧
      ∀ t, u t = x.F.free (-t) (w t)

theorem field_free_inner {c : Constants} (x : Realized c) (t : ℝ) (u v : x.H.E) :
    ⟪u, x.F.free (-t) v⟫_ℂ = ⟪x.F.free t u, v⟫_ℂ := by
  calc
    _ = ⟪x.F.free t u, x.F.free t (x.F.free (-t) v)⟫_ℂ :=
      (dated_free_inner t (x.F.free (-t) v) u).symm
    _ = _ := by
      rw [dated_free_add, add_neg_cancel]
      simp only [Fock.free, Recognition.forwardWave, neg_zero, zero_div,
        Recognition.waveZero, Recognition.boundedOne]

theorem RadialOutput.weak {c : Constants} {x : Realized c} {ϑ : Cutoff} {u : ℝ → x.H.E}
    (hu : RadialOutput x ϑ u) (out : Bool) (z : x.H.E) :
    Tendsto (fun t => ⟪z, u t⟫_ℂ) (times out) (𝓝 0) := by
  obtain ⟨M, j, n, p, shapes, w, hw, hRange, hWave⟩ := hu
  obtain ⟨B, _, hB⟩ := hw.bounded
  let K := reserveRange x p shapes
  let _ : CompleteSpace K := (reserveRange_closed x p shapes).completeSpace_coe
  have hDecay : Tendsto (fun t => K.starProjection (x.F.free t z)) (times out) (𝓝 0) :=
    reserveProjection_decays x p shapes out z
  have hBound : Tendsto (fun t => ‖K.starProjection (x.F.free t z)‖ * B) (times out) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hDecay.norm.mul tendsto_const_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hBound
  rw [hWave t, field_free_inner x]
  have hOrth := K.starProjection_inner_eq_zero (x.F.free t z) (w t) (hRange t)
  rw [inner_sub_left, sub_eq_zero] at hOrth
  rw [hOrth]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _))

/-- Free evolution and a bounded charge multiplier preserve occupation support,
so distinct occupation counts pair to zero. -/
theorem field_free_other_count {c : Constants} {x : Realized c} {n m : ℕ} (hne : n ≠ m)
    {u v : x.H.E} (hu : ∀ l ≠ n, x.F.wave l u =ᵐ[volume] 0)
    (hv : ∀ l ≠ m, x.F.wave l v =ᵐ[volume] 0)
    {A : Four → ℂ} (hA : IsBoundedBorel A) (t : ℝ) :
    ⟪x.F.free t (x.F.charge.bounded A u), v⟫_ℂ = 0 := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hz : x.F.wave m (x.F.free t (x.F.charge.bounded A u)) =ᵐ[volume] 0 := by
    filter_upwards [fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar t) m
      (x.F.charge.bounded A u), fock_charge_bounded_wave x.F hA u m, hu m hne.symm] with k h₁ h₂ h₃
    change x.F.wave m (x.F.energy.bounded (forward c.hbar t) (x.F.charge.bounded A u)) k = 0
    rw [h₁, h₂, show x.F.wave m u k = 0 from h₃, smul_zero, smul_zero]
  rw [Fields.sector_only_pairing S hv, Boson.sectorInner_congr hz EventuallyEq.rfl]
  simp [sectorInner]

end QG.Scalar.Scattering
