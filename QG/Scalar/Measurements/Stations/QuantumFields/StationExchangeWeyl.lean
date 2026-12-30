import QG.Scalar.Measurements.Stations.QuantumFields.StationScreenExchange
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeBound

/-! The characteristic function of the exchanged pair vacuum. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private screenWeyl_commute from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private station_split_left_mul from QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H R : Hilbert} {hbar : ℝ} (F : Fock H hbar) (J : Split H H R)

private def doubledLetter (x y : dialScreen) : Op R :=
  J.left.pull (unitaryOp (screenWeyl F x)) * J.right.pull (unitaryOp (screenWeyl F y))

private theorem doubledLetter_add {x y u v : dialScreen}
    (h : (⟪x,u⟫_ℂ).im = 0) (k : (⟪y,v⟫_ℂ).im = 0) :
    doubledLetter F J (x+u) (y+v) = doubledLetter F J x y * doubledLetter F J u v := by
  simp only [doubledLetter, stationScreenOrthogonal F h, stationScreenOrthogonal F k,
    station_split_left_mul, stationSplitRightMul, mul_assoc]
  rw [← mul_assoc (J.left.pull (unitaryOp (screenWeyl F u))), (split_commute J _ _).eq, mul_assoc]

private theorem doubledLetter_swap {x y : dialScreen} {W : Unitary R R}
    (h : StationExchanges J W (unitaryOp (screenWeyl F x)))
    (k : StationExchanges J W (unitaryOp (screenWeyl F y))) :
    doubledLetter F J x y * unitaryOp W = unitaryOp W * doubledLetter F J y x := by
  unfold doubledLetter
  rw [mul_assoc, ← k.1, ← mul_assoc, ← h.2, mul_assoc, ← (split_commute J _ _).eq]

private theorem doubledLetter_vacuum (x y : dialScreen) :
    ⟪J.pair F.o F.o,doubledLetter F J x y (J.pair F.o F.o)⟫_ℂ =
      (Real.exp (-(‖x‖^2 + ‖y‖^2) / 2) : ℂ) := by
  rw [doubledLetter, mul_apply_eq_comp, J.second, J.first, J.inner]
  change ⟪F.o,screenWeyl F x F.o⟫_ℂ * ⟪F.o,screenWeyl F y F.o⟫_ℂ = _
  rw [stationScreenVacuum, stationScreenVacuum, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- Each transformed coordinate keeps its symplectic complement and
takes the projected part of the other coordinate. The four Weyl
products at the splitting step have zero symplectic phase. -/
theorem stationExchangeCharacteristic (B : Submodule ℝ dialScreen) (W : Unitary R R)
    (hX : ∀ x ∈ B, StationExchanges J W (unitaryOp (screenWeyl F x)))
    (hFix : ∀ T : Op H, (∀ x ∈ B, Commute T (unitaryOp (screenWeyl F x))) →
      StationFixes J W T)
    (p : dialScreen → dialScreen) (hB : ∀ x, p x ∈ B)
    (hp : ∀ x, ∀ y ∈ B, (⟪x - p x,y⟫_ℂ).im = 0) (x y : dialScreen) :
    let v := W (J.pair F.o F.o)
    ⟪v,(J.left.pull (unitaryOp (screenWeyl F x)) *
      J.right.pull (unitaryOp (screenWeyl F y))) v⟫_ℂ =
      (Real.exp (-(‖stationExchangeEntry p x y‖ ^ 2 +
        ‖stationExchangeEntry p y x‖ ^ 2) / 2) : ℂ) := by
  have hOut (z : dialScreen) : StationFixes J W (unitaryOp (screenWeyl F (z - p z))) :=
    hFix _ fun _ h => screenWeyl_commute F (hp z _ h)
  have hC : Commute (unitaryOp W) (doubledLetter F J (x - p x) (y - p y)) :=
    (hOut x).1.mul_right (hOut y).2
  have hIn := doubledLetter_swap F J (hX _ (hB x)) (hX _ (hB y))
  have hProduct : doubledLetter F J x y =
      doubledLetter F J (x - p x) (y - p y) * doubledLetter F J (p x) (p y) := by
    rw [← doubledLetter_add F J (hp x _ (hB x)) (hp y _ (hB y)), sub_add_cancel, sub_add_cancel]
  have hExchange : doubledLetter F J x y * unitaryOp W =
      unitaryOp W * doubledLetter F J (stationExchangeEntry p x y)
        (stationExchangeEntry p y x) := by
    rw [hProduct, mul_assoc, hIn, ← mul_assoc, ← hC.eq, mul_assoc,
      ← doubledLetter_add F J (hp x _ (hB y)) (hp y _ (hB x))]
    rfl
  let o := J.pair F.o F.o
  have he : doubledLetter F J x y (W o) =
      W (doubledLetter F J (stationExchangeEntry p x y) (stationExchangeEntry p y x) o) :=
    DFunLike.congr_fun hExchange o
  change ⟪W o, doubledLetter F J x y (W o)⟫_ℂ = _
  rw [he, W.inner_map_map]
  exact doubledLetter_vacuum F J _ _

end QG.Scalar.Measurements.Stations
