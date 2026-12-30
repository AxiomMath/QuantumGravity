import QG.Scalar.Scattering.Clustering.FastShiftInsertion
import QG.Scalar.Scattering.Radial.SoftRadialDifference

/-! The two occupation cases of the linear shift correction to the dated insertion. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private fastShift_window from QG.Scalar.Scattering.Clustering.FastShiftInsertion
open private fastFlow_derivative_norm from QG.Scalar.Scattering.Clustering.FastFlowCorrection
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- Lowering annihilates a count-two input at every free date. -/
theorem softShift_countTwo_adjoint_zero (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {u : x.H.E} (hu : x.F.number.P {2} u = u) (t : ℝ) :
    delayFreeConjugate x (hardShiftGatedRaising hB hb).adjoint t u = 0 := by
  rw [delayFreeConjugate_apply, Fields.rareReturn_hardShift_countTwo_adjoint_zero hB hb
    (fastSharp_finite (i := 2) (by simpa using fastSharp_free hu t)), map_zero]

private theorem softShift_skew_split (hB : 0 < B) (hb : B ≤ c.mass / 2) (t : ℝ) (u : x.H.E) :
    delayFreeConjugate x (hardShiftGatedSkew hB hb) t u =
      delayFreeConjugate x (hardShiftGatedRaising hB hb) t u -
      delayFreeConjugate x (hardShiftGatedRaising hB hb).adjoint t u := by
  simp only [delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply, map_sub]

private theorem softShift_countTwo_raise (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {u : x.H.E} (hu : x.F.number.P {2} u = u) (t : ℝ) :
    let j := delayFreeConjugate x (hardShiftGatedSkew hB hb) t u
    j = delayFreeConjugate x (hardShiftGatedRaising hB hb) t u ∧
      x.F.number.P {3} j = j := by
  intro j
  have he : j = delayFreeConjugate x (hardShiftGatedRaising hB hb) t u := by
    dsimp only [j]
    rw [softShift_skew_split hB hb, softShift_countTwo_adjoint_zero hB hb hu, sub_zero]
  refine ⟨he, ?_⟩
  rw [he, delayFreeConjugate_apply]
  apply fastSharp_free
  simpa using fastShift_raise_sharp hB hb (n := 2) (by simpa using fastSharp_free hu t)

private theorem softShift_other_count_zero {a b : ℝ} (hab : a ≠ b) {v : x.H.E}
    (hv : x.F.number.P {b} v = v) : x.F.number.P {a} v = 0 := by
  have hP : x.F.number.P {a} * x.F.number.P {b} = 0 := by
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
      disjoint_iff_inter_eq_empty.mp (disjoint_singleton.mpr hab), jointEvent_empty]
  simpa only [mul_apply_eq_comp, hv, zero_apply] using DFunLike.congr_fun hP v

/-- On count three the raising and lowering pieces occupy counts four and two.
Both inherit the energy cap and norm bound of their skew combination. -/
theorem softShift_countThree_parts (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {v : x.H.E} (hv : x.F.number.P {3} v = v) (t : ℝ) (E : ℝ)
    (hE : boundedEnergy x E (delayFreeConjugate x (hardShiftGatedSkew hB hb) t v)) :
    let j := delayFreeConjugate x (hardShiftGatedSkew hB hb) t v
    let r := delayFreeConjugate x (hardShiftGatedRaising hB hb) t v
    let l := delayFreeConjugate x (hardShiftGatedRaising hB hb).adjoint t v
    (x.F.number.P {4} r = r ∧ boundedEnergy x E r ∧ ‖r‖ ≤ ‖j‖) ∧
      (x.F.number.P {2} l = l ∧ boundedEnergy x E l ∧ ‖l‖ ≤ ‖j‖) := by
  intro j r l
  have hJ : j = r - l := softShift_skew_split hB hb t v
  have hr : x.F.number.P {4} r = r := by
    dsimp only [r]
    rw [delayFreeConjugate_apply]
    apply fastSharp_free
    simpa using fastShift_raise_sharp hB hb (n := 3) (by simpa using fastSharp_free hv t)
  have hl : x.F.number.P {2} l = l := by
    dsimp only [l]
    rw [delayFreeConjugate_apply]
    apply fastSharp_free
    simpa using fastShift_lower_sharp hB hb (n := 2) (by simpa using fastSharp_free hv t)
  have hProj (n : ℝ) {w : x.H.E} (hw : boundedEnergy x E w) :
      boundedEnergy x E (x.F.number.P {n} w) ∧ ‖x.F.number.P {n} w‖ ≤ ‖w‖ := by
    refine ⟨?_, (Recognition.fromSpectral x.F.number).toEvents.contract
      (measurableSet_singleton _) w⟩
    unfold boundedEnergy at hw ⊢
    rw [← mul_apply_eq_comp, (energy_number_commute x measurableSet_Iic (measurableSet_singleton n)).eq,
      mul_apply_eq_comp, hw]
  have hR : x.F.number.P {4} j = r := by
    rw [hJ, map_sub, hr, softShift_other_count_zero (by norm_num : (4 : ℝ) ≠ 2) hl, sub_zero]
  obtain ⟨hrE, hrN⟩ := hR ▸ hProj 4 hE
  have hNeg : boundedEnergy x E (-j) := by
    change x.F.energy.P (Iic E) (-j) = -j
    rw [map_neg, show x.F.energy.P (Iic E) j = j from hE]
  have hL : x.F.number.P {2} (-j) = l := by
    rw [hJ, neg_sub, map_sub, hl, softShift_other_count_zero (by norm_num : (2 : ℝ) ≠ 4) hr, sub_zero]
  obtain ⟨hlE, hlN⟩ := hL ▸ hProj 2 hNeg
  exact ⟨⟨hr, hrE, hrN⟩, ⟨hl, hlE, hlN.trans_eq (norm_neg _)⟩⟩

private theorem softShift_dated_sub_right (F : RadialGroup.Flow x) (t : Dates)
    (u v w : x.H.E) :
    datedInsertion F t u (v - w) = datedInsertion F t u v - datedInsertion F t u w := by
  simp only [datedInsertion, map_sub, inner_sub_left]
  ring

private theorem softShift_dated_bound {F : RadialGroup.Flow x} {u v : x.H.E}
    {P Q : ℝ} (hcol : FastFlowColumn F P u) (hpair : FastFlowSmallPair F Q u v) (t : Dates) :
    ‖datedInsertion F t u v‖ ≤ 2 * Q := by
  obtain ⟨a, ha, _⟩ := hcol t.incoming
  obtain ⟨b, hb, _⟩ := hcol t.outgoing
  dsimp only [datedInsertion]
  rw [ha.deriv, hb.deriv, norm_div, Complex.norm_I, div_one, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hpair t.incoming a ha) (hpair t.outgoing b hb))

private theorem softShift_dated_cauchy {F : RadialGroup.Flow x} {u v : x.H.E}
    {P : ℝ} (hcol : FastFlowColumn F P u) (t : Dates) :
    ‖datedInsertion F t u v‖ ≤ 2 * (‖v‖ * P) := by
  refine softShift_dated_bound hcol (fun s y hy => ?_) t
  exact ((norm_inner_le_norm (x.F.free s v) y).trans
    (mul_le_mul_of_nonneg_left (fastFlow_derivative_norm hcol hy)
      (norm_nonneg _))).trans_eq (by rw [free_norm])

/-- At count two both linear corrections are small. At count three the
raising of the outgoing column is a six-leg error, leaving the two displayed terms. -/
theorem softShift_linear (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) {M : ℝ} (hM : 0 < M) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      ‖u‖ ≤ M → ‖v‖ ≤ M → x.F.number.P {2} u = u →
      ∀ t : Dates,
        let J := delayFreeConjugate x (hardShiftGatedSkew L.shifts.small.1 hp.half)
        let R := delayFreeConjugate x (hardShiftGatedRaising L.shifts.small.1 hp.half)
        let T := delayFreeConjugate x (hardShiftGatedRaising L.shifts.small.1 hp.half).adjoint
        let F := datedInsertion L.insert t
        let z := F (J t.incoming u) v + F u (J t.outgoing v)
        (x.F.number.P {2} v = v → ‖z‖ ≤ C * b^13) ∧
          (x.F.number.P {3} v = v →
            ‖z - (F (R t.incoming u) v - F u (T t.outgoing v))‖ ≤ C * b^16) := by
  have hB := L.shifts.small.1
  obtain ⟨S, hS, hshift⟩ := fastShift_window x hB hp.half hM
  obtain ⟨η₀, hη₀, P, hP, hcol⟩ := fastInsertion_column L hp h g hgain
  obtain ⟨η₁, hη₁, Q, hQ, hsix⟩ := fastSix_insertion L hp h
  let C := 4 * P * S * M + 16 * Q * S * M
  have hC₄ : 4 * P * S * M ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₁₆ : 16 * Q * S * M ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨min (c.mass / 4) (min η₀ (η₁ / 2)), by positivity [planck_pos c], C, by positivity, ?_⟩
  intro b hb hb₁ hcap u v heu hev hmu hmv hnu t J R T F z
  have hMass : 4 * b^5 ≤ c.mass := by linarith [hcap.trans (min_le_left _ _)]
  have hcap' := hcap.trans (min_le_right _ _)
  have hcap₀ := hcap'.trans (min_le_left _ _)
  have hcap₁ : 2 * b^5 ≤ η₁ := by linarith [hcap'.trans (min_le_right _ _)]
  have hE : b^5 ≤ 2 * b^5 := by linarith [pow_pos hb 5]
  have huE := boundedEnergy_mono hE heu
  have huC := finiteCount_mono (by decide : 2 ≤ 4)
    (fastSharp_finite (i := 2) (by simpa using hnu))
  have hBase := hcol hb hcap₀ huE huC
  obtain ⟨hJuE, hJuN, _⟩ := hshift hb hMass heu hmu t.incoming
  obtain ⟨hJvE, hJvN, _⟩ := hshift hb hMass hev hmv t.outgoing
  obtain ⟨hJu, hJu₃⟩ := softShift_countTwo_raise hB hp.half hnu t.incoming
  constructor
  · intro _
    have hJuC := finiteCount_mono (by decide : 3 ≤ 4)
      (fastSharp_finite (i := 3) (by simpa using hJu₃))
    have hShift := hcol hb hcap₀ hJuE hJuC
    have hLeft : ‖F (J t.incoming u) v‖ ≤ 2 * P * S * M * b^13 := by
      refine (softShift_dated_cauchy hShift t).trans ?_
      calc
        _ ≤ 2 * (M * (P * b^9 * (S * b^4))) := by
          gcongr
        _ = _ := by ring
    have hRight : ‖F u (J t.outgoing v)‖ ≤ 2 * P * S * M * b^13 := by
      refine (softShift_dated_cauchy (v := J t.outgoing v) hBase t).trans ?_
      calc
        _ ≤ 2 * ((S * b^4) * (P * b^9 * M)) := by
          gcongr
        _ = _ := by ring
    calc
      ‖z‖ ≤ 2 * P * S * M * b^13 + 2 * P * S * M * b^13 :=
        (norm_add_le _ _).trans (add_le_add hLeft hRight)
      _ = (4 * P * S * M) * b^13 := by ring
      _ ≤ C * b^13 := mul_le_mul_of_nonneg_right hC₄ (by positivity)
  · intro hnv
    obtain ⟨⟨hR₄, hRE, hRN⟩, _⟩ :=
      softShift_countThree_parts hB hp.half hnv t.outgoing _ hJvE
    have hRnorm := hRN.trans hJvN
    have hPair := hsix (by positivity : 0 < 2*b^5) hcap₁ huE hRE
      (.inl ⟨hnu, hR₄⟩)
    have hEq : z - (F (R t.incoming u) v - F u (T t.outgoing v)) = F u (R t.outgoing v) := by
      dsimp only [z]
      rw [hJu, softShift_skew_split hB hp.half]
      change _ + datedInsertion L.insert t u (R t.outgoing v - T t.outgoing v) - _ = _
      rw [softShift_dated_sub_right]
      ring
    rw [hEq]
    refine (softShift_dated_bound hBase hPair t).trans ?_
    calc
      _ ≤ 2 * (Q * (2 * b^5)^3 * M * (S * b^4)) := by gcongr
      _ = (16 * Q * S * M) * b^19 := by ring
      _ ≤ C * b^16 := mul_le_mul hC₁₆
        (pow_le_pow_of_le_one hb.le hb₁ (by decide)) (by positivity) (by positivity)

end QG.Scalar.Scattering
