import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingMiddleInverseCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFitProjection

/-! A bounded-energy price on the projected upper fitted source. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Scattering QG.Spectral
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private outgoing_complement_column from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInstalledSplit
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private outgoing_count_graph from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingMiddleInverseCount
open private inverseCount_closing inverseCount_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInverseCount

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 1600000 in
/-- The fitted part of the large-count middle column is paid by its
ordinary norm and a polynomial in the energy cap. The rest retains the
inverse-count price on the literal radial graph. -/
theorem rareReturn_outgoing_middle_radial_of_fit_price
    (R : RadialProduct.Data pack collision factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hRadial : GraphControl x.F.energy factors.radial) (hGain : RareReturnUpperInsertionGain R S)
    (m : ℕ) :
    ∃ Q > (0 : ℝ), ∃ k : ℕ, ∃ K₁ ≥ (0 : ℝ), ∃ K₂ ≥ (0 : ℝ), ∀ {a : ℝ}, 1 ≤ a →
      ∀ {v y : x.H.E},
      let E := x.F.energy
      let I := Icc (c.mass*R.M.B) (c.mass*a)
      let G := x.F.number.P (Ioi (max 3 (Q^2*a^4)))
      E.P I v = v → Graph E.operator v y →
      ∃ e, Graph E.operator (factors.radial v) (factors.radial y + e) ∧
        ‖e‖ ≤ K₁*a^k*‖closingInverseNumber S c.hbar m v‖ + K₂*a^k*‖R.upper.fit.X (G v)‖ := by
  obtain ⟨Q, hQ, k, K, hK, hCore⟩ := rareReturn_outgoing_middle_radial_of_inverse_count R S hF hRadial hGain m
  obtain ⟨l, D, hD, hFull⟩ := outgoing_complement_column factors.radial hRadial
  let J := D*(1+c.mass)^l
  have hJ : 0 ≤ J := by dsimp only [J]; positivity [planck_pos c]
  refine ⟨Q, hQ, max k l, K, hK, K+J, add_nonneg hK hJ, ?_⟩
  intro a ha v y E I G hv hy
  let X := R.upper.fit.X
  let b := X (G v)
  let z := X (G y)
  have hI : MeasurableSet I := measurableSet_Icc
  have hg : E.P I (G v) = G v := by
    change (E.P I * G) v = G v
    rw [energy_number_commute x hI measurableSet_Ioi, mul_apply_eq_comp, hv]
  have hb : E.P I b = b := by
    change (E.P I * X) (G v) = b
    rw [← (rareReturn_outgoing_fit_commutes_energy R.upper.fit hI).eq, mul_apply_eq_comp, hg]
  have hGX : G b = b := by
    change (G * X) (G v) = b
    rw [← (rareReturn_outgoing_fit_commutes_count R.upper.fit measurableSet_Ioi).eq, mul_apply_eq_comp]
    congr 1
    change (G * G) v = G v
    dsimp only [G]
    rw [← x.F.number.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]
  have hXb : X b = b := DFunLike.congr_fun R.upper.fit.projection.2 (G v)
  have hClean : X (G (v-b)) = 0 := by rw [map_sub, map_sub, hGX, hXb, sub_self]
  have hCleanCap : E.P I (v-b) = v-b := by rw [map_sub, hv, hb]
  have hFitGraph : Graph E.operator b z := rareReturn_outgoing_fit_graph R.upper.fit S hF
    (outgoing_count_graph S hF measurableSet_Ioi hy)
  have hCleanGraph := graphSub hy hFitGraph
  obtain ⟨er, her, herN⟩ := hCore ha hCleanCap hClean hCleanGraph
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨bGraph, hbGraph, hbGraphN⟩ := positivePower_of_upper_support E hE (Nat.cast_nonneg l)
    (show 0 ≤ c.mass*a by positivity [planck_pos c, zero_le_one.trans ha]) (v := b) (by
      conv in E.law b => rw [← hb, projLaw E hI]
      exact (ae_restrict_mem hI).mono fun _ he => he.2)
  obtain ⟨eb, heb, hebN⟩ := hFull hFitGraph hbGraph
  let inv := closingInverseNumber S c.hbar m
  have hCleanNorm : ‖inv (v-b)‖ ≤ ‖inv v‖+‖b‖ := by
    have hBound : ‖inv b‖ ≤ ‖b‖ := by
      dsimp only [inv]
      rw [← inverseCount_closing S c.hbar m]
      exact inverseCount_norm_le _ (number_nonnegative _) (Nat.cast_nonneg _) b
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right hBound _)
  have hl : (1+c.mass*a)^l ≤ (1+c.mass)^l*a^(max k l) := by
    have h₁ : 1+c.mass*a ≤ (1+c.mass)*a := by linarith
    calc
      _ ≤ ((1+c.mass)*a)^l := pow_le_pow_left₀ (by positivity [planck_pos c, zero_le_one.trans ha]) h₁ l
      _ = (1+c.mass)^l*a^l := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (le_max_right _ _))
        (by positivity [planck_pos c])
  have hEb : ‖eb‖ ≤ J*a^(max k l)*‖b‖ := calc
    _ ≤ D*((1+c.mass*a)^l*‖b‖) := hebN.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_natCast] using hbGraphN) hD.le)
    _ ≤ D*(((1+c.mass)^l*a^(max k l))*‖b‖) := by gcongr
    _ = _ := by dsimp only [J]; ring
  have hEr : ‖er‖ ≤ K*a^(max k l)*(‖inv v‖+‖b‖) := herN.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (le_max_left _ _)) hK) hCleanNorm
    (norm_nonneg _) (by positivity [zero_le_one.trans ha]))
  have hSum := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp her) (graphMem.mp heb))
  change Graph E.operator (factors.radial (v-b)+factors.radial b)
    (factors.radial (y-z)+er+(factors.radial z+eb)) at hSum
  rw [← map_add, sub_add_cancel, show factors.radial (y-z)+er+(factors.radial z+eb) =
    (factors.radial (y-z)+factors.radial z)+(er+eb) by abel, ← map_add, sub_add_cancel] at hSum
  exact ⟨er+eb, hSum, (norm_add_le _ _).trans ((add_le_add hEr hEb).trans_eq (by ring))⟩

end QG.Scalar.Fields
