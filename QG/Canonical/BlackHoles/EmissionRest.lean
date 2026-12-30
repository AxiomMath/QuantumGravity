import QG.Canonical.BlackHoles.BodyPlacement

/-! Theorem 16 emission enclosure. These multipliers constrain the particles remaining
after the carrier is removed. -/

noncomputable section
open scoped Classical

namespace QG.Canonical.EmissionRest
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open BodyPlacement (bandLegs bandMomentum markerBand nearestScale partnerBand)

abbrev Low (c : Constants) (s : ScalarModel.BH.IdleLaw.Setting) {n : ℕ} (k : Shell n) : Prop :=
  BodyPlacement.lowLegs c s k

/-- The four body bands determine the occupied roles. Every remaining
leg is travelling. All tests act on the given momentum tuple. -/
def High (c : Constants) {b : Radius} (p : Body.Calibration b)
    (s : ScalarModel.BH.IdleLaw.Setting) (e m τ C : ℝ) {n : ℕ} (k : Shell n) (σ : Spins n) : Prop :=
  let R := r s.1
  let a := nearestScale m
  let filling := Body.filling a
  let marker := markerBand a
  let hard := Body.hardBand m
  let partner := partnerBand s C
  let bands : Fin 4 → Set ℝ := ![filling, marker, hard, partner]
  let legs := fun j => bandLegs c k (bands j)
  let travel := (legs 0 ∪ legs 1 ∪ legs 2 ∪ legs 3)ᶜ
  Pairwise (fun i j => Disjoint (legs i) (legs j)) ∧
    (∀ j ∈ legs 1 ∪ legs 2 ∪ legs 3, σ j = sc) ∧
    (legs 2).card = 8 ∧
    ((legs 3).card = 6 ∨ (legs 3).card = 7) ∧
    ((legs 1).card = 3 ∨ (legs 1).card = 6) ∧
    ((legs 0 ∪ legs 1).card : ℝ) ≤ C*m^2 ∧
    |Body.bandSum c k hard - m| + ‖bandMomentum c k hard‖ ≤ C*m^(-1+τ) ∧
    |Body.bandSum c k partner - e| + ‖bandMomentum c k partner‖ ≤ C*m^(-1+τ) ∧
    ‖bandMomentum c k marker‖ ≤ C*a^(-1+τ) ∧
    ‖bandMomentum c k filling‖ +
      |Body.bandSum c k filling - (m/Body.kappa p true)^(8/3:ℝ)/a| ≤ C*m^(-1+2*τ) ∧
    (travel.card : ℝ) ≤ R^4 ∧
    (∑ j ∈ travel, frequency c (k j)) ≤ 6*R ∧
    ∀ j ∈ travel, frequency c (k j) ≤ C*R^(-9/10:ℝ)

def Allowed (c : Constants) {b : Radius} (p : Body.Calibration b)
    (s : ScalarModel.BH.IdleLaw.Setting) (initial : ℕ) (e τ C : ℝ)
    {n : ℕ} (k : Shell n) (σ : Spins n) : Prop :=
  Low c s k ∨ ∃ a ≤ initial, threshold s < mass s a ∧ High c p s e (mass s a) τ C k σ

end QG.Canonical.EmissionRest
