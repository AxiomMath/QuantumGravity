import QG.Scalar.Scattering.Reserves.ReserveSpatialEmbedding

/-! The concrete reserve embedding written as a `CellFrame.Fibre`. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open Canonical.CellFrame (fibrePair fibreInner fibreWave atSpatial)

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n l : ℕ}

/-- The isometric reserve embedding occupies exactly one Cartesian shell. -/
def reserveSpatialFibreColumn (p : Profile c M ϑ j) (u : ShapeField (2+n)) (P : Space3) : Canonical.CellFrame.Fibre :=
  fun l q i => if h : l + 1 = 2 + n then reserveSpatialEmbedding p h u P q (h ▸ i) else 0

theorem reserveSpatialFibreColumn_at (p : Profile c M ϑ j) (u : ShapeField (2+n))
    (P : Space3) (h : l + 1 = 2 + n) (q : Shell l) (i : Spins (2+n)) :
    reserveSpatialFibreColumn p u P l q (h.symm ▸ i) = reserveSpatialEmbedding p h u P q i := by
  simp only [reserveSpatialFibreColumn, dite_eq_left h]
  have hcast {a b : ℕ} (e : a = b) (i : Spins b) : (e ▸ (e.symm ▸ i : Spins a) : Spins b) = i := by
    subst b
    rfl
  rw [hcast h i]

set_option maxHeartbeats 500000 in
private theorem sum_spatialFibreColumn (p : Profile c M ϑ j) (u v : ShapeField (2+n))
    (P : Space3) (h : l + 1 = 2 + n) (q : Shell l) :
    (∑ i, conj (reserveSpatialFibreColumn p u P l q i) * reserveSpatialFibreColumn p v P l q i) =
      ∑ i, conj (reserveSpatialEmbedding p h u P q i) * reserveSpatialEmbedding p h v P q i := by
  let e : Spins (l+1) ≃ Spins (2+n) := Equiv.cast (congrArg Spins h)
  have he (i : Spins (l+1)) : e i = (h ▸ i) := by
    unfold e
    generalize 2 + n = b at h ⊢
    subst b
    rfl
  exact Fintype.sum_equiv e _ _ fun i => by
    rw [he]
    simp only [reserveSpatialFibreColumn, dite_eq_left h]

/-- `CellFrame.fibreInner` uses exactly the physical free-wave-vector integral. -/
theorem reserveSpatialFibreColumn_inner (p : Profile c M ϑ j) (u v : ShapeField (2+n))
    (P : Space3) (h : l + 1 = 2 + n) :
    fibreInner (reserveSpatialFibreColumn p u P) (reserveSpatialFibreColumn p v P) =
      ∫ q, ∑ i, conj (reserveSpatialEmbedding p h u P q i) * reserveSpatialEmbedding p h v P q i := by
  unfold fibreInner
  rw [tsum_eq_single l]
  · exact integral_congr_ae (ae_of_all _ (sum_spatialFibreColumn p u v P h))
  · intro b hb
    have he : b + 1 ≠ 2 + n := fun he => hb (by omega)
    simp [fibrePair, reserveSpatialFibreColumn, he]

/-- On the occupied shell the normalized fibre column is the actual
Cartesian wave of the profile-range vector, times the spatial Jacobian factor. -/
theorem ae_reserveSpatialFibreColumn_wave (x : Realized c) (p : Profile c M ϑ j)
    (u : ShapeField (2+n)) {v : x.H.E}
    (hw : x.F.wave (2+n) v =ᵐ[volume] cartesian c (transportedProfile p u))
    (h : l + 1 = 2 + n) :
    ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell l ∂volume, ∀ i : Spins (l+1),
      reserveSpatialFibreColumn p u P l q i =
        (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) * fibreWave x v P l q i := by
  filter_upwards [ae_spatialShell_of_ae c h hw] with P hP
  filter_upwards [hP] with q hq i
  simp only [reserveSpatialFibreColumn, dite_eq_left h, reserveSpatialEmbedding, ← hq]
  congr 1
  have hcast {a b : ℕ} (e : a = b) (k : Shell a) (s : Spins a) :
      x.F.wave b v (e ▸ k) (e ▸ s) = x.F.wave a v k s := by
    subst b
    rfl
  exact hcast h (atSpatial c P q) i

end QG.Scalar.Scattering
