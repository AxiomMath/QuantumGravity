import QG.Scalar.Scattering.Transport.FieldReserve
import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Reserves.ReserveDataDecay

/-! On one modulated shell the completed reserve projection reduces
to a single radial lane, even if the shape multiplicity is infinite. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay
open private reserveDataLane reserveDataProjection reserveData_single
  from QG.Scalar.Scattering.Reserves.ReserveDataDecay

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {k j : ℕ}

private theorem fieldLane (e : FieldEnergy c k) (v : x.H.E)
    {p : Profile c M ϑ j} {shapes : Space3 → Set (Shell k)} (L : Lane x p shapes) :
    letI := L.closed.completeSpace_coe
    Tendsto (fun t => L.range.starProjection (e.family x v t)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (e.two.trans e.split.le)
  let K := reserveRange x p shapes
  have h : ∀ (G : Submodule ℂ x.H.E) (hG : IsClosed (G : Set x.H.E)), G = K →
      letI := hG.completeSpace_coe
      Tendsto (fun t => G.starProjection (e.family x v t)) (cocompact ℝ) (𝓝 0) := by
    rintro _ _ rfl
    exact fieldReserve_decay x p shapes e.measurable e.symm e.select e.two v
  exact h L.range L.closed (Submodule.ext L.exactRange)

theorem fieldReserveData (V : Data x M ϑ) (j : ℕ) (e : FieldEnergy c k) (v : x.H.E) :
    Tendsto (fun t => V.R j (e.family x v t)) (cocompact ℝ) (𝓝 0) := by
  suffices h : Tendsto (fun t => reserveDataProjection V j k (e.family x v t))
      (cocompact ℝ) (𝓝 0) from h.congr fun t => (reserveData_single V j k (v := e.family x v t)
        (fun _ h => e.other x v t h)).symm
  have changeRange (G : Submodule ℂ x.H.E) (hG : IsClosed (G : Set x.H.E))
      (h : G = reserveDataLane V j k) :
      (letI := hG.completeSpace_coe
       Tendsto (fun t => G.starProjection (e.family x v t)) (cocompact ℝ) (𝓝 0)) →
      Tendsto (fun t => reserveDataProjection V j k (e.family x v t)) (cocompact ℝ) (𝓝 0) := by
    subst G
    exact id
  have hbot (h : (⊥ : Submodule ℂ x.H.E) = reserveDataLane V j k) :
      Tendsto (fun t => reserveDataProjection V j k (e.family x v t)) (cocompact ℝ) (𝓝 0) := by
    apply changeRange ⊥ isClosed_singleton h
    rw [Submodule.starProjection_bot]
    exact tendsto_const_nhds
  rcases lt_trichotomy k 4 with hk | rfl | hk
  · exact hbot (by simp [reserveDataLane, hk.ne, not_lt_of_ge hk.le])
  · by_cases hj : V.blocks.active j
    · let L := (V.four j hj).lane
      exact changeRange _ L.closed (by simp [L, reserveDataLane, Data.fourSpace, hj])
        (fieldLane e v L)
    exact hbot (by simp [reserveDataLane, Data.fourSpace, hj])
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk.le
  by_cases hj : V.blocks.active j ∧ (V.blocks.d j)^8 < (m : ℝ)
  · let L := (V.large j m hj.1 hj.2).lane
    exact changeRange _ L.closed (by
      rw [reserveDataLane, ite_eq_right hk.ne', ite_eq_left hk, Nat.add_sub_cancel, Data.largeSpace,
        dite_eq_left hj])
      (fieldLane e v L)
  exact hbot (by simp [reserveDataLane, show m ≠ 0 by omega, hk, Data.largeSpace, hj])

end QG.Scalar.Scattering
