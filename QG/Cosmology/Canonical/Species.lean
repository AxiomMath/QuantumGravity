import QG.Cosmology.Canonical.Apertures

/-! Volume VI · Species and reference projections use one radial interval. The scalar
component is the right summand of Component. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical
namespace QG.Canonical.DS
open ScalarModel ScalarModel.DS

theorem scalarBand_scalar (I : Set ℝ) (f : Amp) : ScalarOnly (scalarBand I f) :=
  ae_of_all _ fun k i j => by simp [scalarBand, tt, sc]

theorem species_orthogonal {f g : Amp} (hs : ScalarOnly f) (ht : TensorOnly g) :
    pairAmp f g = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hs,ht] with k sf tg
  apply Finset.sum_eq_zero
  rintro (⟨i,j⟩ | ⟨⟩) _
  · change conj (f k (tt i j)) * _ = 0
    rw [sf, map_zero, zero_mul]
  · change _ * g k sc = 0
    rw [tg, mul_zero]

variable {H : Hilbert} {p : Plane} {L : ℝ} {F : Fock H 1}
  (G : Generator F p L)

theorem Generator.oneDeletion (A : FitEdges) (i : Fin (G.e.n+1)) :
    middleBand A G i = Set.Icc (G.e.edge i) (L * A.h i) \ reserve L := by
  rw [middleBand, G.common.2.2, Set.union_self]

theorem Generator.flagScalar (j : ScalarModel.DS.Site) (hj : retained j) :
    ScalarOnly (G.loc.mark j) := by
  have hm := (G.loc.unit j hj).2.2
  filter_upwards [hm, scalarBand_scalar (G.loc.slots.flag j) (G.loc.mark j)] with k eq hs
  rwa [← eq]

/-- Apply both orthogonality tests on the actual flag of this generator.
The transported joint projections commute at every conformal time. -/
theorem Generator.reference (j : ScalarModel.DS.Site) (hj : retained j)
    (i : Fin (G.e.n+1)) (u : ℝ) (z : ScalarModel.DS.Pattern) {g : Amp} (ht : TensorOnly g) :
    G.shell = reserve L ∧ G.loc.slots.flag j ⊆ G.shell ∧
    pairAmp (G.loc.mark j) g = 0 ∧
    Commute ((G.ref 0).proj i) (unitaryOp (F.D (G.loc.mark j))) ∧
    Commute ((G.ref u).proj i) (G.loc.flags.proj z) := by
  have hs := G.flagScalar j hj
  exact ⟨G.common.2.2, by rw [G.common.2.2]; exact (G.loc.slots.pieces j hj).2.1,
    species_orthogonal hs ht, G.TT i _ (G.loc.unit j hj).1 (Or.inl hs), G.joint i u z⟩

end QG.Canonical.DS
