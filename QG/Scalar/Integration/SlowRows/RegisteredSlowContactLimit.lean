import QG.Scalar.Integration.SlowRows.RegisteredSlowContactAdjoint
import QG.Scalar.Scattering.Transport.FieldContactLimit

/-! Two-ended decay of the normalized three-count contact defects. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private fieldContactLimit_localize fieldContactLimit_integral fieldContactLimit_pointwise
  from QG.Scalar.Scattering.Transport.FieldContactLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The unprojected three-count contact with the spatial Fourier normalization. -/
def slowContactForm {H : Hilbert} (S : Sectors H) (ħ : ℝ) (T : Op H)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (u v : H.E) : ℂ :=
  (∑' m, ∫ b, ⟪countOuterRow S (m+3) (C.amplitude a) u b,
    countMiddleTranslate S ħ T b (countOuterRow S m (C.amplitude d) v b)⟫_ℂ) /
    ((2 * Real.pi)^3 : ℝ)

/-- The two normalized unprojected defects decay at both time ends given
the local cubic contact bounds for the same middle operator and its adjoint. -/
theorem slow_contact_tendsto {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0)
    {N : ℕ} (C : WickVertexCubeFamily N) (l : Fin 3 → WickVertexCubeLabel N)
    (a d : WickVertexCubeLabel N) (T : Op H)
    (hT : ∀ n u, orderedCount S n u = u → orderedCount S (n+3) (T u) = T u)
    {r s R : ℕ} (hR : r+s+4 ≤ R)
    (hDefect :
      let A (f : WickVertexCubeLabel N) := fieldRemove S R (C.amplitude f)
      let J := fieldAttach S R
      let D (v : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
        (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) v‖
      let q (z u : H.E) := ⟪A a z, T (A d u)⟫_ℂ
      let qAdj (z u : H.E) := ⟪A d z, T.adjoint (A a u)⟫_ℂ
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u v z : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
        (‖q z (J v u) - q ((J v).adjoint z) u - q ((J u).adjoint z) v‖ ≤
          K * ‖A a z‖ * (‖A d u‖ * D v + ‖A d v‖ * D u)) ∧
        (‖qAdj z (J v u) - qAdj ((J v).adjoint z) u - qAdj ((J u).adjoint z) v‖ ≤
          K * ‖A d z‖ * (‖A a u‖ * D v + ‖A a v‖ * D u)))
    {u v z : ℝ → H.E} (hu : FieldDispersed S ħ r u) (hv : FieldDispersed S ħ s v)
    (hz : ∃ B : ℝ, ∀ t, ‖z t‖ ≤ B) :
    let J := fieldAttach S R
    let q := slowContactForm S ħ T C a d
    let qAdj (w x : H.E) := star (q x w)
    Tendsto (fun t => q (z t) (J (v t) (u t)) -
      q ((J (v t)).adjoint (z t)) (u t) - q ((J (u t)).adjoint (z t)) (v t))
      (cocompact ℝ) (𝓝 0) ∧
    Tendsto (fun t => qAdj (z t) (J (v t) (u t)) -
      qAdj ((J (v t)).adjoint (z t)) (u t) - qAdj ((J (u t)).adjoint (z t)) (v t))
      (cocompact ℝ) (𝓝 0) := by
  intro J q qAdj
  let U := fieldLocalInput S ħ
  let A (f : WickVertexCubeLabel N) := fieldRemove S R (C.amplitude f)
  let E (f g : WickVertexCubeLabel N) (B : Op H) (t : ℝ) (b : Space3) :=
    fieldContactLimit_pointwise S R (A f) (A g) B (U b (z t)) (U b (u t)) (U b (v t))
  have hLoc (f g : WickVertexCubeLabel N) (B : Op H) (p : H.E → H.E → ℂ)
      (hp : ∀ x y : H.E, y ∈ orderedLow S (r+s) →
        p x y = (∫ b, ⟪A f (U b x), B (A g (U b y))⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)) :
      (fun t => p (z t) (J (v t) (u t)) -
        p ((J (v t)).adjoint (z t)) (u t) - p ((J (u t)).adjoint (z t)) (v t)) =
      fun t => (∫ b, E f g B t b) / ((2 * Real.pi)^3 : ℝ) := by
    funext t
    exact fieldContactLimit_localize S C f g hħ (by omega : r+s ≤ R) B p
      (u t) (v t) (z t) (hu.1 t) (hv.1 t) hp
  obtain ⟨K, hK, hBound⟩ := hDefect
  have hPoint (t : ℝ) (b : Space3) := hBound (U b (u t)) (U b (v t)) (U b (z t))
    (fieldLocalInput_low S hħ b (hu.1 t)) (fieldLocalInput_low S hħ b (hv.1 t))
  have hr : r ≤ R := by omega
  have hs : s ≤ R := by omega
  have hcut : r+s+3 ≤ R := by omega
  constructor
  · rw [hLoc a d T q (fun x y hy => by
      dsimp only [q, slowContactForm]
      rw [slow_contact_read S hħ T hT C a d hcut x y (Or.inr hy)])]
    exact fieldContactLimit_integral S C l a d hħ hr hs hu hv hz hK (E a d T)
      (fun t b => (hPoint t b).1)
  · rw [hLoc d a T.adjoint qAdj (fun x y hy => by
      dsimp only [qAdj, q, slowContactForm]
      simp only [map_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, slow_contact_adjoint S hħ T hT C a d hcut x y hy])]
    exact fieldContactLimit_integral S C l d a hħ hr hs hu hv hz hK (E d a T.adjoint)
      (fun t b => (hPoint t b).2)

end QG.Scalar.Integration.RegisteredSplitting
