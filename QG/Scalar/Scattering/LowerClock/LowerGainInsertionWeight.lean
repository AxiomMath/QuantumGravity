import QG.Scalar.Scattering.LowerClock.LowerGainInsert
import QG.Scalar.Scattering.LowerClock.LowerGainSummation
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceWeight

/-! Weighted propagation and the small-energy bound of the exact insertion. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields Canonical LogMass RadialGroup Recognition QG.Spectral

open private rareReturn_bandSymbol from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
open private rareReturn_group_symm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow
open private rareReturn_insert_displacement_in_low from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B q : ℝ} {w : ℕ → Option ℝ} {full : Bool}

private theorem lowerGain_insert_band_commutes (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op)) (t : ℝ) :
    Commute (x.F.energy.P (Icc 0 B)) (unitaryOp (F.run t)) := by
  let P := x.F.energy.P (Icc 0 B)
  let L := LowerClock.low x B
  let Z (s : ℝ) := unitaryOp (F.run s) - 1
  have hPL : P * L = L := by
    change x.F.energy.P (Icc 0 B) * x.F.energy.P (Ioo 0 B) = x.F.energy.P (Ioo 0 B)
    rw [← x.F.energy.inter _ _ measurableSet_Icc measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Icc_self]
  have hL (s : ℝ) : L * Z s = Z s := by
    ext v
    exact rareReturn_insert_displacement_in_low G hA hS hrows g T F hF s v
  have hP (s : ℝ) : P * Z s = Z s := by
    calc
      _ = P * (L * Z s) := congrArg (fun z => P * z) (hL s).symm
      _ = L * Z s := by rw [← mul_assoc, hPL]
      _ = _ := hL s
  have hZ (s : ℝ) : star (Z s) = Z (-s) := by
    have hs : (F.run s).symm = F.run (-s) := by
      ext v
      exact rareReturn_group_symm F s v
    change star (unitaryOp (F.run s) - 1) = unitaryOp (F.run (-s)) - 1
    rw [star_sub, star_one,
      show star (unitaryOp (F.run s)) = unitaryOp (F.run s).symm from (F.run s).adjoint_eq_symm, hs]
  have hPs : star P = P := (x.F.energy.symm _ measurableSet_Icc).star_eq
  have hr : Z t * P = Z t := by
    simpa only [star_mul, hPs, hZ, neg_neg] using congrArg star (hP (-t))
  have hc : Commute P (Z t) := (hP t).trans hr.symm
  simpa only [Z, sub_add_cancel] using hc.add_right (Commute.one_right P)

/-- The installed splice propagates every nonnegative homogeneous band
weight uniformly for signed times of absolute value at most one. -/
theorem lowerGain_insert_weight (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full)
    (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (F : Flow x) (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {D M : ℝ} (hD : 0 ≤ D) (hcut : ∀ t, |ϑ.value t| ≤ D) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x B u → finiteCount x n u →
      Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) :
    ∃ K ≥ (0 : ℝ), ∀ t, |t| ≤ 1 → ∀ v,
      ‖rareReturn_lowerWeight x B q (F.run t v)‖ ≤ K * ‖rareReturn_lowerWeight x B q v‖ := by
  rcases eq_or_lt_of_le hq with he | hq'
  · subst q
    have hsym : rareReturn_bandSymbol B 0 = ind (Icc 0 B) := by
      have hz : radialFockEnergySymbol 0 0 = (1 : ℝ → ℂ) := by
        funext e
        simp [radialFockEnergySymbol]
      rw [rareReturn_bandSymbol, hz, ind]
    refine ⟨1, zero_le_one, ?_⟩
    intro t _ v
    rw [rareReturn_lowerWeight, hsym, boundedInd x.F.energy measurableSet_Icc]
    have he : x.F.energy.P (Icc 0 B) (F.run t v) =
        F.run t (x.F.energy.P (Icc 0 B) v) :=
      DFunLike.congr_fun (lowerGain_insert_band_commutes G hA hS hrows g T F hF t).eq v
    rw [he, (F.run t).norm_map, one_mul]
  · obtain ⟨C, hC, hprop⟩ :=
      rareReturn_lowerClock_splice_weight_propagation G hA hS hrows g T hscreen F hF hD hcut hq' hM hprice
    refine ⟨Real.exp C, Real.exp_nonneg _, fun t ht v => (hprop t v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC ht)) (norm_nonneg _)

/-- The exact weighted insertion commutator supplies a small-energy bound
on each sharp occupation at every allowed signed time. -/
theorem lowerGain_insert_energy (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {δ C ρ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (i : ℕ)
    (hW : ∀ q : ℝ, 0 ≤ q → ∃ K ≥ 0, ∀ t, |t| ≤ 1 → ∀ v,
      ‖rareReturn_lowerWeight x B q (F.run t v)‖ ≤ K * ‖rareReturn_lowerWeight x B q v‖)
    {t : ℝ} (ht : |t| ≤ 1) :
    let W := rareReturn_lowerWeight x B (i : ℝ)
    let E := rareReturn_lowerWeight x B 1
    let U := unitaryOp (F.run t)
    LowerEnergyBound x (W * (E * U - U * E)) ((i : ℝ)+3-ρ) := by
  obtain ⟨η, hη, C', hC', hbound⟩ :=
    lowerGain_insert_small G hA hS hrows hgain g T hscreen F hF hδ hC hsmall hρ hρ₁ i hW
  refine ⟨η, hη, C', hC', ?_⟩
  intro h hh n u hu hn
  have hN : finiteCount x n u := by
    let P := x.F.number.P (Iic (n : ℝ))
    let Q := x.F.number.P {(n : ℝ)}
    have hsub : ({(n : ℝ)} : Set ℝ) ⊆ Iic (n : ℝ) := singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)
    have hPQ : P * Q = Q := by
      dsimp only [P, Q]
      rw [← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _), inter_eq_right.mpr hsub]
    change P u = u
    calc
      _ = (P * Q) u := by change P u = P (Q u); rw [hn]
      _ = u := by rw [hPQ, hn]
  exact hbound hh n hu hN ht

end QG.Scalar.Scattering
