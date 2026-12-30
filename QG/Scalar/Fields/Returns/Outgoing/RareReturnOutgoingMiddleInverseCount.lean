import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInverseCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperPrefixCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredGain

/-! The bounded upper radial column with an exact fitted-source boundary. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private outgoing_complement_column from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInstalledSplit
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

private theorem outgoing_count_cap_norm {H : Hilbert} (S : Sectors H) (h : ℝ) (m : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (v : H.E) :
    ‖(S.fock h).number.P (Iic K) v‖ ≤ (1+K)^m*‖closingInverseNumber S h m v‖ := by
  let N := (S.fock h).number
  let I := Iic K
  have hI : MeasurableSet I := measurableSet_Iic
  have hg := closingInverseNumberSymbol_borel m
  have hGraph := graphBounded N hg v
  have hDom : ∀ᵐ n ∂N.law v, ‖ind I n‖ ≤ (1+K)^m * ‖closingInverseNumberSymbol m n‖ := by
    filter_upwards [positiveAE (number_nonnegative (S.fock h)) v] with n hn
    by_cases h : n ∈ I
    · rw [ind, indicator_of_mem h, Pi.one_apply, norm_one, closingInverseNumberSymbol,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_nonneg hn, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right h 1) m
    · simp only [ind, indicator_of_notMem h, norm_zero]
      positivity
  obtain ⟨z, hz, hzN⟩ := graphOfDomination (indBB hI).1 hg.1 hGraph (by positivity) hDom
  rw [graphUnique hz (graphBounded N (indBB hI) v), boundedInd N hI] at hzN
  exact hzN

private theorem outgoing_count_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {J : Set ℝ} (hJ : MeasurableSet J) {v y : x.H.E} (hy : Graph x.F.energy.operator v y) :
    Graph x.F.energy.operator (x.F.number.P J v) (x.F.number.P J y) := by
  classical
  have hy' : Graph ((S.fock c.hbar).energy.mult freq) v y := by rwa [← hF]
  rw [hF]
  apply (S.energy_graph freqMeas _ _).mpr
  intro n
  filter_upwards [(S.energy_graph freqMeas _ _).mp hy' n, (S.fock c.hbar).count J hJ n v,
    (S.fock c.hbar).count J hJ n y] with k hk hv hyw
  change S.wave n ((S.fock c.hbar).number.P J v) k =
    (if (n : ℝ) ∈ J then S.wave n v k else 0) at hv
  change S.wave n ((S.fock c.hbar).number.P J y) k =
    (if (n : ℝ) ∈ J then S.wave n y k else 0) at hyw
  rw [hv, hyw, hk]
  by_cases hn : (n : ℝ) ∈ J <;> simp [hn]

set_option maxHeartbeats 1800000 in
/-- In the bounded upper interval, the low-count part costs the full
radial graph. Large count pays the insertion and removes the pulse and
exchange, provided its fitted-source projection vanishes. -/
theorem rareReturn_outgoing_middle_radial_of_inverse_count
    (R : RadialProduct.Data pack collision factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hRadial : GraphControl x.F.energy factors.radial) (hGain : RareReturnUpperInsertionGain R S)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ {a : ℝ}, 1 ≤ a → ∀ {v y : x.H.E},
      let E := x.F.energy
      let I := Icc (c.mass*R.M.B) (c.mass*a)
      let G := x.F.number.P (Ioi (max 3 (C^2*a^4)))
      E.P I v = v → R.upper.fit.X (G v) = 0 → Graph E.operator v y →
      ∃ e, Graph E.operator (factors.radial v) (factors.radial y + e) ∧
        ‖e‖ ≤ K*a^k*‖closingInverseNumber S c.hbar m v‖ := by
  obtain ⟨C, hC, hPrefix⟩ := rareReturn_outgoing_upper_prefix_of_count R S hF
  obtain ⟨l, D, hD, hFull⟩ := outgoing_complement_column factors.radial hRadial
  obtain ⟨B, hB, hInsert⟩ := hGain m
  let D₀ := D*(1+c.mass)^l*(4+C^2)^m
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity [planck_pos c]
  refine ⟨C, hC, l+4*m, B+D₀, add_nonneg hB hD₀, ?_⟩
  intro a ha v y E I G hv hX hy
  let T := max 3 (C^2*a^4)
  let N := x.F.number
  let F := N.P (Iic T)
  have hI : MeasurableSet I := measurableSet_Icc
  have hN : ∀ w, F w + G w = w := fun w => by
    simpa only [F, G, compl_Iic] using outer_projection_compl N measurableSet_Iic w
  have hFv : E.P I (F v) = F v := by
    change (E.P I * F) v = F v
    rw [energy_number_commute x hI measurableSet_Iic, mul_apply_eq_comp, hv]
  have hGv : E.P I (G v) = G v := by
    change (E.P I * G) v = G v
    rw [energy_number_commute x hI measurableSet_Ioi, mul_apply_eq_comp, hv]
  have hGG : G (G v) = G v := by
    change (N.P (Ioi T) * N.P (Ioi T)) v = _
    rw [← N.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]
  have hFG := outgoing_count_graph S hF (measurableSet_Iic (a := T)) hy
  have hGG' := outgoing_count_graph S hF (measurableSet_Ioi (a := T)) hy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨z, hz, hzN⟩ := positivePower_of_upper_support E hE (Nat.cast_nonneg l)
    (show 0 ≤ c.mass*a by positivity [planck_pos c, zero_le_one.trans ha]) (v := F v) (by
      conv in E.law (F v) => rw [← hFv, projLaw E hI]
      exact (ae_restrict_mem hI).mono (fun _ he => he.2))
  obtain ⟨eF, heF, heFN⟩ := hFull hFG hz
  obtain ⟨hMapV, hMapY⟩ := hPrefix hGv hGG hX hGG'
  obtain ⟨eG, heG, heGN⟩ := hInsert hGv hGG'
  rw [← hMapV, ← hMapY] at heG
  have hOcc : ‖closingInverseNumber S c.hbar m (G v)‖ ≤ ‖closingInverseNumber S c.hbar m v‖ := by
    change ‖closingInverseNumber S c.hbar m (x.F.number.P (Ioi T) v)‖ ≤ _
    rw [hF]
    let A := (S.fock c.hbar).number
    change ‖A.bounded (closingInverseNumberSymbol m) (A.P (Ioi T) v)‖ ≤ _
    rw [← boundedInd A measurableSet_Ioi, boundedMul A (closingInverseNumberSymbol_borel m)
      (indBB measurableSet_Ioi), mul_comm, ← boundedMul A (indBB measurableSet_Ioi)
      (closingInverseNumberSymbol_borel m), boundedInd A measurableSet_Ioi]
    exact reached_projection_contract _ measurableSet_Ioi _
  have hT : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left _ _)
  have hCapOcc : ‖F v‖ ≤ (1+T)^m * ‖closingInverseNumber S c.hbar m v‖ := by
    change ‖x.F.number.P (Iic T) v‖ ≤ _
    rw [hF]
    exact outgoing_count_cap_norm S c.hbar m hT v
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have ha₄ : 1 ≤ a^4 := one_le_pow₀ ha
  have hEnergy : 1+c.mass*a ≤ (1+c.mass)*a := by linarith
  have hCount : 1+T ≤ (4+C^2)*a^4 := by
    dsimp only [T]
    rcases le_total (3 : ℝ) (C^2*a^4) with hh | hh
    · rw [max_eq_right hh]
      nlinarith
    · rw [max_eq_left hh]
      nlinarith [mul_nonneg (sq_nonneg C) (pow_nonneg ha₀ 4)]
  have heFbound : ‖eF‖ ≤ D₀*a^(l+4*m)*‖closingInverseNumber S c.hbar m v‖ := calc
    _ ≤ D*((1+c.mass*a)^l*((1+T)^m*‖closingInverseNumber S c.hbar m v‖)) := by
      rw [Real.rpow_natCast] at hzN
      exact heFN.trans (mul_le_mul_of_nonneg_left (hzN.trans
        (mul_le_mul_of_nonneg_left hCapOcc (by positivity [planck_pos c]))) hD.le)
    _ ≤ D*(((1+c.mass)*a)^l*(((4+C^2)*a^4)^m*‖closingInverseNumber S c.hbar m v‖)) := by
      gcongr <;> positivity [planck_pos c]
    _ = _ := by dsimp only [D₀]; rw [pow_add, pow_mul, mul_pow, mul_pow]; ring
  have heGbound : ‖eG‖ ≤ B*a^(l+4*m)*‖closingInverseNumber S c.hbar m v‖ := calc
    _ ≤ B*‖closingInverseNumber S c.hbar m v‖ :=
      heGN.trans (mul_le_mul_of_nonneg_left hOcc hB)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (one_le_pow₀ ha)) (norm_nonneg _)
  have hSum := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp heF) (graphMem.mp heG))
  change Graph E.operator (factors.radial (F v) + factors.radial (G v))
    (factors.radial (F y)+eF+(factors.radial (G y)+eG)) at hSum
  rw [← map_add, hN, show factors.radial (F y)+eF+(factors.radial (G y)+eG) =
    (factors.radial (F y)+factors.radial (G y))+(eF+eG) by abel, ← map_add, hN] at hSum
  refine ⟨eF+eG, hSum, (norm_add_le _ _).trans ?_⟩
  exact (add_le_add heFbound heGbound).trans_eq (by ring)

end QG.Scalar.Fields
