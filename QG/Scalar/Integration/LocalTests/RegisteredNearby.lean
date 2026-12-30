import QG.Scalar.Scattering.Delay.FieldPositionClose

/-! The sixteen-leg position test of `sp:I:qu:outer`. A set of labelled slots is allowed so
the same multiplier can be read on a chosen band while the other legs remain spectators. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay

open private positionCoord from QG.Canonical.RadialDelay
open private fieldPositionMultiplier fieldPositionMultiplier_ae from QG.Scalar.Scattering.Delay.FieldPositionClose

set_option autoImplicit false

variable {n : ℕ}

def nearbyPairs (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (delayClosePairs n).filter fun p => p.1 ∈ A ∧ p.2 ∈ A

def nearbyCluster (c : Constants) (g : Bump) (D : ℝ) (A : Finset (Fin n))
    (z : Position n) : ℝ :=
  ∏ p ∈ nearbyPairs A, delayPairWeight c g D p z

theorem nearbyCluster_bounds (c : Constants) (g : Bump) (D : ℝ) (A : Finset (Fin n))
    (z : Position n) : nearbyCluster c g D A z ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (g.bounds _).1,
    Finset.prod_le_one₀ (fun _ _ => (g.bounds _).1) (fun _ _ => (g.bounds _).2)⟩

theorem nearbyCluster_continuous (c : Constants) (g : Bump) (D : ℝ) (A : Finset (Fin n)) :
    Continuous (nearbyCluster c g D A) :=
  continuous_finsetProd _ fun p _ => continuous_delayPairWeight c g D p

/-- At least one complete sixteen-leg cluster within the selected slots. -/
def nearbyWeight (c : Constants) (g : Bump) (D : ℝ) (S : Finset (Fin n))
    (z : Position n) : ℝ :=
  1 - ∏ A ∈ S.powersetCard 16, (1 - nearbyCluster c g D A z)

theorem nearbyWeight_bounds (c : Constants) (g : Bump) (D : ℝ) (S : Finset (Fin n))
    (z : Position n) : nearbyWeight c g D S z ∈ Icc (0 : ℝ) 1 := by
  have h (A : Finset (Fin n)) := nearbyCluster_bounds c g D A z
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun A _ => sub_nonneg.mpr (h A).2)
    (fun A _ => sub_le_self _ (h A).1)),
    sub_le_self _ (Finset.prod_nonneg fun A _ => sub_nonneg.mpr (h A).2)⟩

theorem nearbyWeight_continuous (c : Constants) (g : Bump) (D : ℝ) (S : Finset (Fin n)) :
    Continuous (nearbyWeight c g D S) :=
  continuous_const.sub (continuous_finsetProd _ fun A _ =>
    continuous_const.sub (nearbyCluster_continuous c g D A))

theorem nearbyWeight_zero (c : Constants) (g : Bump) (D : ℝ) {S : Finset (Fin n)}
    (h : S.card < 16) (z : Position n) : nearbyWeight c g D S z = 0 := by
  have he : S.powersetCard 16 = ∅ := Finset.not_nonempty_iff_eq_empty.mp
    (fun hn => h.not_ge (Finset.powersetCard_nonempty.mp hn))
  simp [nearbyWeight, he]

local notation "H" => Lp ℂ 2 (volume : Measure (Position n))

def nearbyMultiplier (c : Constants) (g : Bump) (D : ℝ) (S : Finset (Fin n)) :
    H →L[ℂ] H :=
  fieldPositionMultiplier (nearbyWeight c g D S) (nearbyWeight_continuous c g D S).measurable
    (nearbyWeight_bounds c g D S)

theorem nearbyMultiplier_ae (c : Constants) (g : Bump) (D : ℝ) (S : Finset (Fin n)) (u : H) :
    ⇑(nearbyMultiplier c g D S u) =ᵐ[volume] fun z => (nearbyWeight c g D S z : ℂ) * u z :=
  fieldPositionMultiplier_ae _ _ u

/-- Compression to the actual transverse and Bose coordinates on one sector. -/
def nearbySector {c : Constants} (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) : Op x.H :=
  ∑ s : Spins n, (positionCoord x s).adjoint.comp
    ((nearbyMultiplier c g D Finset.univ).comp (positionCoord x s))

theorem nearbySector_inner {c : Constants} (x : Realized c) (g : Bump) (n : ℕ)
    (D : ℝ) (u v : x.H.E) :
    ⟪u, nearbySector x g n D v⟫_ℂ =
      ∑ s : Spins n, ⟪positionCoord x s u, nearbyMultiplier c g D Finset.univ
        (positionCoord x s v)⟫_ℂ := by
  simp only [nearbySector, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
    ContinuousLinearMap.adjoint_inner_right]

end QG.Scalar.Integration.RegisteredNearby
