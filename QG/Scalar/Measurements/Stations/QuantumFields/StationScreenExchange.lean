import QG.Scalar.Measurements.Stations.QuantumFields.StationScreenFlip
import QG.Scalar.Measurements.Stations.QuantumFields.StationDoubledPlane
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

/-! Separate implementers for two symplectically orthogonal planes. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private screenWeyl_commute from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private station_split_left_mul from QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H R : Hilbert} {hbar : ℝ}

theorem stationScreenOrthogonal (F : Fock H hbar) {u v : dialScreen}
    (huv : (⟪u,v⟫_ℂ).im = 0) :
    unitaryOp (screenWeyl F (u+v)) =
      unitaryOp (screenWeyl F u) * unitaryOp (screenWeyl F v) := by
  rw [stationScreenMul, huv]
  simp [phase]

theorem stationSplitRightMul (J : Split H H R) (X Y : Op H) :
    J.right.pull (X * Y) = J.right.pull X * J.right.pull Y :=
  station_split_left_mul (swapLegs J) _ _

private theorem StationExchanges.mul {J : Split H H R} {W : Unitary R R} {A B : Op H}
    (h : StationExchanges J W A) (k : StationExchanges J W B) : StationExchanges J W (A * B) := by
  constructor
  · rw [station_split_left_mul, stationSplitRightMul, ← mul_assoc, h.1, mul_assoc, k.1, mul_assoc]
  · rw [stationSplitRightMul, station_split_left_mul, ← mul_assoc, h.2, mul_assoc, k.2, mul_assoc]

/-- The relative unitary exchanges all letters of the sum. The
individual unitaries still fix the full commutants on both copies. -/
theorem stationScreenExchange (F : Fock H hbar) (J : Split H H R)
    (L G : Submodule ℝ dialScreen) [Module.Finite ℝ L] [Module.Finite ℝ G]
    (hLG : ∀ u ∈ L, ∀ v ∈ G, (⟪u,v⟫_ℂ).im = 0)
    (hnd : ∀ x ∈ L ⊔ G, (∀ y ∈ L ⊔ G, (⟪x,y⟫_ℂ).im = 0) → x = 0) :
    ∃ U V : Unitary R R,
      (∀ T : Op H, (∀ u ∈ L, Commute T (unitaryOp (screenWeyl F u))) → StationFixes J U T) ∧
      (∀ T : Op H, (∀ u ∈ G, Commute T (unitaryOp (screenWeyl F u))) → StationFixes J V T) ∧
      (∀ x ∈ L ⊔ G, StationExchanges J (U.trans V.symm) (unitaryOp (screenWeyl F x))) ∧
      ∀ T : Op H, (∀ x ∈ L ⊔ G, Commute T (unitaryOp (screenWeyl F x))) →
        StationFixes J (U.trans V.symm) T := by
  have hL : L ≤ L ⊔ G := le_sup_left
  have hG : G ≤ L ⊔ G := le_sup_right
  obtain ⟨U,hU,hUfix⟩ := stationScreenFlip F J L (by
    intro u hu h
    apply hnd _ (hL hu)
    rintro _ hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [inner_add_right, Complex.add_im, h _ ha, hLG u hu b hb, zero_add])
  obtain ⟨V,hV,hVfix⟩ := stationScreenFlip F J G (by
    intro v hv h
    apply hnd _ (hG hv)
    rintro _ hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [inner_add_right, Complex.add_im, h _ hb, add_zero,
      ← inner_conj_symm (𝕜 := ℂ) v a, Complex.conj_im, hLG a ha v hv, neg_zero])
  refine ⟨U,V,hUfix,hVfix,?_,fun T hT => (hUfix T fun _ hu => hT _ (hL hu)).compare
    (hVfix T fun _ hv => hT _ (hG hv))⟩
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [stationScreenOrthogonal F (hLG u hu v hv)]
  exact ((hU u hu).compare (hVfix _ fun b hb => screenWeyl_commute F (hLG u hu b hb))).mul
    ((hUfix _ fun a ha => (screenWeyl_commute F (hLG a ha v hv)).symm).compare_exchange (hV v hv))

end QG.Scalar.Measurements.Stations
