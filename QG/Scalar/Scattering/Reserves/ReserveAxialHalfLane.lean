import QG.Scalar.Scattering.Reserves.ReserveAxialHalves
import QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity

/-! Two closed, orthogonal subranges of the actual radial reserve. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles

open private reserve_open_patch_ample physicalReserveLane
  from QG.Scalar.Scattering.Reserves.ReserveLargeAssembly
open private reserveAxialMeasure_apply reserveAxialMeasure_unit from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

theorem reserveTensorRange_mono (x : Realized c) (p : Profile c M ϑ j)
    {U V : Space3 → Set (Shell n)} (hUV : ∀ P, U P ⊆ V P)
    {v : x.H.E} (hv : tensorRange x p U v) :
    tensorRange x p V v := by
  obtain ⟨hzero,u,hs,hv⟩ := hv
  exact ⟨hzero,u,fun P q hq => hs P q (fun hu => hq (hUV P hu)),hv⟩

theorem reserveTensorRange_orthogonal (x : Realized c) (p : Profile c M ϑ j)
    {U V : Space3 → Set (Shell n)} (hUV : ∀ P, Disjoint (U P) (V P))
    {v w : x.H.E} (hv : tensorRange x p U v) (hw : tensorRange x p V w) :
    ⟪v,w⟫_ℂ = 0 := by
  obtain ⟨_,u,hu,hv⟩ := hv
  obtain ⟨hw₀,t,ht,hw⟩ := hw
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  rw [Fields.sector_only_pairing S hw₀ v, Boson.sectorInner_congr hv hw, sectorInner,
    ← integral_zero (Shell n) ℂ]
  apply integral_congr_ae
  exact ae_of_all _ fun k => Finset.sum_eq_zero fun i _ => by
    let z := c.hbar • k
    let P := (total z).2
    let q := restShape z
    by_cases hz : massShell z
    · by_cases hq : q ∈ U P
      · have hn := ht P q (fun hm => Set.disjoint_left.mp (hUV P) hq hm)
        simp [cartesian, transportedProfile, transport, ← show z = c.hbar • k from rfl, hz, P, q] at hn ⊢
        simp [hn]
      · have hn := hu P q hq
        simp [cartesian, transportedProfile, transport, ← show z = c.hbar • k from rfl, hz, P, q] at hn ⊢
        simp [hn]
    · have hn : ¬massShell (c.hbar • k) := hz
      simp [cartesian, transportedProfile, hn]

private theorem reserveHalfLane_ample (x : Realized c) (C : Blocks M) (ϑ : Cutoff)
    (j m : ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) :
    ∃ v : ℕ → x.H.E, Orthonormal ℂ v ∧
      ∀ k, tensorRange x (largeProfile c M ϑ j m) (reserveHalfShapes (c := c) C ϑ j m right) (v k) := by
  let l := if right then 1 else 0
  let D := reserveAxialInterval l
  let G : Set (Space3 × Shell (m+4)) :=
    {z | z.2 ∈ reserveAxialBand (c := c) C ϑ j m z.1 D}
  have hD : IsOpen D := isOpen_Ioo
  have hG : IsOpen G := isOpen_reserveAxialBand_joint C hD
  have hseed (P : Space3) (hP : eligible c M j P) :
      ∃ q ∈ unitShapes (m+4), (P,q) ∈ G := by
    have hseq := reserveAxialBand_sequence (ϑ := ϑ) (m := m) C hP hfloor
    have hN : (unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P D).Nonempty := by
      have hpos : 0 < reserveAxialMeasure m
          (reserveAxialBand (c := c) C ϑ j m P D) := by
        rw [reserveAxialMeasure_apply (isOpen_reserveAxialBand C P hD).measurableSet]
        exact (hseq.1 l).2
      have he :
          reserveAxialMeasure m (reserveAxialBand (c := c) C ϑ j m P D ∩ unitShapes (m+4)) =
            reserveAxialMeasure m (reserveAxialBand (c := c) C ϑ j m P D) :=
        measure_inter_conull (ae_iff.mp (reserveAxialMeasure_unit m))
      rw [inter_comm]
      by_contra! hn
      rw [hn, measure_empty] at he
      exact hpos.ne' he.symm
    obtain ⟨q,hq⟩ := hN
    exact ⟨q,hq.1,hq.2⟩
  obtain ⟨v,hv,hmem⟩ := reserve_open_patch_ample x (largeProfile c M ϑ j m)
    (by omega) G hG hseed (fun P q σ => reserveAxialBand_perm C P q D σ)
  refine ⟨v,hv,fun k => reserveTensorRange_mono x _ ?_ (hmem k)⟩
  intro P q hq
  have hq' : q ∈ unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P D := hq
  have hP : eligible c M j P := hq'.2.1.1
  apply reserveHalfShapes_contains (ϑ := ϑ) (m := m) C hP hfloor right 0
  simpa [D, l] using hq'

/-- The two closed lanes have the same radial profile, occupation and
returning conjugation as the original large reserve. -/
def reserveHalfLane (x : Realized c) (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) :
    Lane x (largeProfile c M ϑ j m) (reserveHalfShapes (c := c) C ϑ j m right) :=
  physicalReserveLane x (by omega) _ _
    (fun P => largeProfile_radial c M ϑ j m (-P) P (norm_neg P))
    (reserveHalfShapes_mate (c := c) C right) (reserveHalfLane_ample x C ϑ j m hfloor right)

theorem reserveHalfLane_orthogonal (x : Realized c) (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) {v w : x.H.E}
    (hv : v ∈ (reserveHalfLane x C ϑ j m hfloor false).range)
    (hw : w ∈ (reserveHalfLane x C ϑ j m hfloor true).range) :
    ⟪v,w⟫_ℂ = 0 :=
  reserveTensorRange_orthogonal x _
    (fun P => (reserveHalfShapes_partition (c := c) (ϑ := ϑ) (j := j) (m := m) C P).1)
    ((reserveHalfLane x C ϑ j m hfloor false).exactRange v |>.mp hv)
    ((reserveHalfLane x C ϑ j m hfloor true).exactRange w |>.mp hw)

end QG.Scalar.Scattering
