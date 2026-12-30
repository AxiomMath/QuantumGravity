import QG.Scalar.BlackHoles.Records.Release.ReleasedAgeConcentration
import QG.Scalar.BlackHoles.Records.Release.Shell
import Mathlib.MeasureTheory.Integral.Prod
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

/-! The lower-mass event on the original released tag law can be tested on
the original lower regular-energy projections in the joined clock blocks. -/

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analyse analysed bandProject blockVector)
open QG.Recognition QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic.ClockAnalysisDilation
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open private baseBump_contDiff baseBump_nonneg from QG.Scalar.BlackHoles.Records.Release.Shell

private theorem tent_boundedBorel (b W : ℝ) :
    IsBoundedBorel (fun e => (tent ((e-b)/W) : ℂ)) := by
  let g : ℝ → ℝ := fun u => baseBump (4*u)
  have hgc : Continuous g := baseBump_contDiff.continuous.comp (by fun_prop)
  have hg : Integrable g := by
    apply hgc.integrable_of_hasCompactSupport
    have hs : Function.support g ⊆ Icc (-1 : ℝ) 1 := by
      intro u hu
      have hlt : |4*u| < 1 := by
        by_contra! hh
        exact hu (by unfold g baseBump; rw [ite_eq_right (not_lt_of_ge hh)])
      rw [abs_lt] at hlt
      exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)
  have hg₀ (u : ℝ) : 0 ≤ g u := baseBump_nonneg _
  have hg_pos : 0 < ∫ u, g u :=
    integral_pos_of_integrable_nonneg_nonzero hgc hg hg₀
      (show g 0 ≠ 0 by norm_num [g, baseBump])
  let p (x u : ℝ) := max (1 - |x-u|) 0
  have hp₀ (x u : ℝ) : 0 ≤ p x u := le_max_right _ _
  have hp₁ (x u : ℝ) : p x u ≤ 1 :=
    max_le (by linarith [abs_nonneg (x-u)]) zero_le_one
  have hp_int (x : ℝ) : Integrable (fun u => p x u * g u) := by
    refine hg.mono' (by dsimp [p]; fun_prop) ?_
    apply Eventually.of_forall
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp₀ x u) (hg₀ u))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp₁ x u) (hg₀ u)
  have hmeas : Measurable (fun x : ℝ => ∫ u, p x u * g u) := by
    have h : StronglyMeasurable (fun q : ℝ × ℝ => p q.1 q.2 * g q.2) := by
      dsimp [p]
      fun_prop
    exact h.integral_prod_right'.measurable
  have htent : Measurable tent :=
    Real.continuous_sqrt.measurable.comp (hmeas.div_const _)
  refine ⟨Complex.continuous_ofReal.measurable.comp (htent.comp (by fun_prop)), 1, ?_⟩
  intro e
  rw [Complex.norm_real, Real.norm_eq_abs, tent, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_iff).2
  refine ⟨zero_le_one, (div_le_iff₀ hg_pos).2 ?_⟩
  simp only [one_pow, one_mul]
  apply integral_mono (hp_int _) hg
  intro u
  exact (mul_le_mul_of_nonneg_right (hp₁ _ u) (hg₀ u)).trans_eq (one_mul _)

private theorem weight_le_sqrt (s : Schedule) (j : ℕ) :
    BH.weight s j ≤ Real.sqrt (r j) := by
  have hp : 0 < r j := by unfold r; positivity
  have h₁ : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  unfold BH.weight gain
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow, div_mul_eq_mul_div]
  apply Real.rpow_le_rpow_of_exponent_le h₁
  apply (div_le_iff₀ (by positivity)).2
  norm_num
  linarith [show 0 ≤ (s.m j : ℝ) by positivity]

/-- For a sufficiently large launch scale, every nonzero energy hat
with a centre below (0.96R) lies inside the regular-energy cut (0.98R).
This includes all dyads, with no restriction to the active dyads. -/
private theorem lowCentre_support (s : Schedule) (j : ℕ) {R b e : ℝ}
    (hR : 15625 ≤ R) (hb : b < 24 * R / 25)
    (he : r j / 2 ≤ e) (hlarge : 49 * R / 50 ≤ e) :
    tent ((e-b)/BH.weight s j) = 0 := by
  have hW : 0 < BH.weight s j := by unfold BH.weight gain r; positivity
  have hw := weight_le_sqrt s j
  have hMargin : (5/4 : ℝ) * BH.weight s j ≤ e-b := by
    by_cases hj : r j ≤ 4*R
    · have hs := (Real.sqrt_le_sqrt hj)
      have hR0 : 0 ≤ R := by linarith
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hs
      have hroot : 125 ≤ Real.sqrt R := by
        apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt hR0]
        linarith
      have hsq := Real.sq_sqrt hR0
      have hprod := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg R)
      nlinarith only [hw, hs, hsq, hprod, hb, hlarge]
    · have hr : 25 ≤ r j := by linarith [lt_of_not_ge hj]
      have hroot : 5 ≤ Real.sqrt (r j) := by
        apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by linarith)]
        linarith
      have hsq := Real.sq_sqrt (show 0 ≤ r j by linarith)
      have hprod := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (r j))
      nlinarith only [hw, hsq, hprod, hb, he, lt_of_not_ge hj, hR]
  apply tent_zero_of_abs_ge
  exact ((le_div_iff₀ hW).2 hMargin).trans (le_abs_self _)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

/-- The lower regular-energy projection on the original left leg of
the joined dyad. It includes the original dyadic band. -/
def releaseLowEnergy (R : ℝ) (j : ℕ) : Op (B.clock.H j) :=
  (B.clock.join j).left.pull
    (B.clock.data.C.P (Icc (r j / 2) (2 * r j) ∩ Iio (49 * R / 50)))

/-- Dyads whose original band starts above the lower-energy cut
make exactly zero contribution to the release tail. -/
theorem releaseLowEnergy_eq_zero (R : ℝ) (j : ℕ) (hj : 49 * R / 50 ≤ r j / 2) :
    releaseLowEnergy B R j = 0 := by
  have hempty : Icc (r j / 2) (2 * r j) ∩ Iio (49 * R / 50) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro e ⟨he, hlt⟩
    exact (not_lt_of_ge (hj.trans he.1)) hlt
  have hz : B.clock.data.C.P ∅ = 0 := by
    ext v
    exact (lawZero B.clock.data.C MeasurableSet.empty v).mp measure_empty
  rw [releaseLowEnergy, hempty, hz, map_zero]

private theorem lineFibre_pull_left (j : ℕ) {v : (B.clock.H j).E}
    {y : ℝ → x.H.E} (hy : LineFibre B.clock j v y) (P : Op x.H) :
    LineFibre B.clock j ((B.clock.join j).left.pull P v) (fun u => P (y u)) := by
  constructor
  · exact P.comp_memLp' hy.1
  · intro z a
    have hAdj : ((B.clock.join j).left.pull P).adjoint =
        (B.clock.join j).left.pull P.adjoint := by rw [QG.Witness.pullAdjoint]
    rw [← adjoint_inner_left, hAdj, (B.clock.join j).first, hy.2]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    simp only [adjoint_inner_left]

/-- Cutting this regular-energy interval leaves the actual analysed
coefficient unchanged for every low rounded centre. -/
private theorem analysed_lowEnergy_eq (j : ℕ) {R b : ℝ} (hR : 15625 ≤ R)
    (hb : b < 24 * R / 25) (z : ℝ) (y : ℝ → x.H.E) (u : ℝ) :
    let P := B.clock.data.C.P (Icc (r j / 2) (2 * r j) ∩ Iio (49 * R / 50))
    analysed B.clock B.Y.Z j b z (fun t => P (y t)) u =
      analysed B.clock B.Y.Z j b z y u := by
  let D := B.clock.data.C
  let A (e : ℝ) : ℂ := tent ((e-b)/BH.weight B.clock.s j)
  let C := Icc (r j / 2) (2 * r j)
  let S := C ∩ Iio (49 * R / 50)
  let W := D.bounded (forward 1 (-u))
  let G := B.clock.data.P
  have hC : MeasurableSet C := measurableSet_Icc
  have hS : MeasurableSet S := hC.inter measurableSet_Iio
  have hA : IsBoundedBorel A := tent_boundedBorel _ _
  have hGW (q : x.H.E) : W (D.P S q) = D.P S (W q) := by
    rw [← boundedInd D hS, boundedMul D (forwardBB _ _) (indBB hS),
      boundedMul D (indBB hS) (forwardBB _ _), mul_comm]
  have hGS (q : x.H.E) : G (D.P S q) = D.P S (G q) :=
    DFunLike.congr_fun (B.clock.data.form.2.2.1 S hS).eq q
  have hAS : A * (ind C * ind S) = A * ind C := by
    funext e
    by_cases he : e ∈ C
    · by_cases hl : e ∈ Iio (49 * R / 50)
      · have hse : e ∈ S := ⟨he, hl⟩
        simp [ind, he, hse]
      · have hse : e ∉ S := fun h => hl h.2
        have ha : A e = 0 := by
          dsimp only [A]
          rw [lowCentre_support B.clock.s j hR hb he.1 (le_of_not_gt hl), Complex.ofReal_zero]
        simp [ind, he, hse, ha]
    · simp [ind, he]
  have hCut (q : x.H.E) :
      D.bounded A (D.P C (G (W (D.P S q)))) = D.bounded A (D.P C (G (W q))) := by
    rw [hGW, hGS, ← boundedInd D hS, ← boundedInd D hC,
      boundedMul D (indBB hC) (indBB hS),
      boundedMul D hA (bbMul (indBB hC) (indBB hS)), hAS,
      boundedMul D hA (indBB hC)]
  simp only [analysed, analyse, mul_apply_eq_comp, bandProject]
  rw [hCut]

private theorem lowTotal_tag_event (R t : ℝ) (j : ℕ) :
    {l : Tag | l.1 = j ∧ (QG.ScalarModel.BH.IdleLaw.key l, t-shift l) ∈
      ({p : ClockLabel | p.1.2.1 < 24 * R / 25} : Set ClockLabel)} =
    {l : Tag | l.1 = j ∧ BH.total l < 24 * R / 25} := rfl

private theorem blockVector_placed (j : ℕ) (v : (B.clock.H j).E) :
    blockVector B.clock j ((f.regular.trans f.particle) (B.clock.put j v)) = v := by
  unfold blockVector
  rw [LinearIsometryEquiv.symm_apply_apply, adjointIso]

/-- The entire below-threshold tag event on a live dyad is bounded by
the squared norm of the indicated projection of the same input. -/
theorem release_lowTotal_dyad_le (t : ℝ) (v : x.H.E) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) {R : ℝ} (hR : 15625 ≤ R) :
    B.Y.μ t v {l | l.1 = j ∧ BH.total l < 24 * R / 25} ≤
      ENNReal.ofReal (‖releaseLowEnergy B R j (blockVector B.clock j v)‖ ^ 2) := by
  let q := releaseLowEnergy B R j (blockVector B.clock j v)
  let v' := (f.regular.trans f.particle) (B.clock.put j q)
  let U : Set ClockLabel := {p | p.1.2.1 < 24 * R / 25}
  have hU : MeasurableSet U :=
    measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_const
  obtain ⟨y, hy, _⟩ := (B.Y.actualLaw t v).2.2.2 j hj
  let P := B.clock.data.C.P (Icc (r j / 2) (2 * r j) ∩ Iio (49 * R / 50))
  let y' := fun s => P (y s)
  have hy' : LineFibre B.clock j (blockVector B.clock j v') y' := by
    rw [blockVector_placed]
    exact lineFibre_pull_left B j hy P
  have he : B.Y.μ t v {l | l.1 = j ∧ BH.total l < 24 * R / 25} =
      B.Y.μ t v' {l | l.1 = j ∧ BH.total l < 24 * R / 25} := by
    rw [← lowTotal_tag_event R t j, actualLaw_joint_event B hj t v hy hU,
      actualLaw_joint_event B hj t v' hy' hU]
    apply tsum_congr
    intro p
    by_cases hb : p.val.1 < 24 * R / 25
    · congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      exact congrArg (fun a : x.H.E => ‖a‖^2)
        (analysed_lowEnergy_eq B j hR hb p.val.2 y u).symm
    · have hp : label B j p ⁻¹' U = ∅ := by
        ext s
        simp [U, label, hb]
      simp [hp]
  rw [he]
  let : IsFiniteMeasure (B.Y.μ t v') := (B.Y.actualLaw t v').1
  calc
    _ ≤ B.Y.μ t v' univ := measure_mono (subset_univ _)
    _ = ENNReal.ofReal ((B.Y.μ t v').real univ) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (‖v'‖ ^ 2) := ENNReal.ofReal_le_ofReal (B.Y.actualLaw t v').2.1
    _ = _ := by simp [v', q]

/-- The complete rounded-total lower tail on the canonical tag law.
The sum is over all installed dyads. The remaining dyads have zero
tag measure by the support statement of the same law. -/
theorem release_lowTotal_le (t : ℝ) (v : x.H.E) {R : ℝ} (hR : 15625 ≤ R) :
    B.Y.μ t v {l | BH.total l < 24 * R / 25} ≤
      ∑' j : {j : ℕ // B.clock.s.floor ≤ j},
        ENNReal.ofReal (‖releaseLowEnergy B R j (blockVector B.clock j v)‖ ^ 2) := by
  let S (j : {j : ℕ // B.clock.s.floor ≤ j}) : Set Tag :=
    {l | l.1 = j ∧ BH.total l < 24 * R / 25}
  have hcover : {l : Tag | BH.total l < 24 * R / 25} =ᵐ[B.Y.μ t v] ⋃ j, S j := by
    filter_upwards [(B.Y.actualLaw t v).2.2.1] with l hl
    apply propext
    constructor
    · intro ht
      exact mem_iUnion.mpr ⟨⟨l.1, hl.1⟩, rfl, ht⟩
    · intro ht
      obtain ⟨_, _, ht⟩ := mem_iUnion.mp ht
      exact ht
  rw [measure_congr hcover]
  exact (measure_iUnion_le S).trans (ENNReal.tsum_le_tsum fun j =>
    release_lowTotal_dyad_le B t v j j.property hR)

/-- On the occupied load column, the physical-mass lower tail is bounded
by the regular-energy concentration term, uniformly for arbitrary incident
vectors. -/
theorem arrival_release_lowMass_le (A : QG.Canonical.BH.Occupation B)
    (i : Bool) {R : ℝ} (hR : 15625 ≤ R) (h : A.first ≤ R) (v : Letters.E) :
    B.Y.μ (loadTime R) (arrival A i R h v) {l | M l < 9 * R / 10} ≤
      ∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseLowEnergy B R j (blockVector B.clock j (arrival A i R h v))‖ ^ 2) := by
  refine (measure_mono ?_).trans (release_lowTotal_le B (loadTime R) _ hR)
  intro l hl
  let z : QG.Canonical.ReleasedColumn.ReleaseIndex := ((l, false, 0), 0, 0)
  have hz : z ∈ releaseLowMass (9 * R / 10) := hl
  exact releaseLowMass_subset_lowTotal (by linarith) hz

/-- A bound for the sum of the projected norm squares on each of
the three occupied letters suffices on the entire incident unit ball.
One extra inverse power absorbs the number of letters. -/
theorem arrival_release_lowMass_eventually_of_letter_energy (A : QG.Canonical.BH.Occupation B)
    (i : Bool)
    (hEnergy : ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseLowEnergy B R j (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤
          ENNReal.ofReal ((R ^ m)⁻¹)) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ v : Letters.E, ‖v‖ ≤ 1 →
      B.Y.μ (loadTime R) (arrival A i R h v) {l | M l < 9 * R / 10} ≤
        ENNReal.ofReal ((R ^ m)⁻¹) := by
  intro m
  filter_upwards [eventually_ge_atTop (15625 : ℝ), hEnergy (m+1)] with R hR hE
  intro h v hv
  let ι := {j : ℕ // B.clock.s.floor ≤ j}
  let w (k : Fin 3) (j : ι) := ENNReal.ofReal
    (‖releaseLowEnergy B R j (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)
  have hn : 0 ≤ (R ^ (m+1))⁻¹ := by positivity
  refine (arrival_release_lowMass_le B A i hR h v).trans ?_
  calc
    _ ≤ ∑' j : ι, ∑ k : Fin 3, w k j := by
      apply ENNReal.tsum_le_tsum
      intro j
      let D : Letters.E →ₗ[ℂ] (B.clock.H j).E :=
        (releaseLowEnergy B R j).toLinearMap.comp
          (((B.clock.put j).toContinuousLinearMap.adjoint).toLinearMap.comp
            ((f.regular.trans f.particle).symm.toLinearMap.comp (arrival A i R h).toLinearMap))
      have hD := QG.Scalar.Binding.squared_defect_le_columns
        (EuclideanSpace.basisFun (Fin 3) ℂ) D v
      change ENNReal.ofReal (‖D v‖^2) ≤ ∑ k : Fin 3, ENNReal.ofReal (‖D (ket k)‖^2)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin 3) _ => sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hBall : ‖v‖^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2
      have hNonneg : 0 ≤ ∑ k : Fin 3, ‖D (ket k)‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact hD.trans (mul_le_of_le_one_left hNonneg hBall)
    _ = ∑ k : Fin 3, ∑' j : ι, w k j := by
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ∑ _ : Fin 3, ENNReal.ofReal ((R ^ (m+1))⁻¹) :=
      Finset.sum_le_sum fun k _ => hE h k
    _ = ENNReal.ofReal (3 * (R ^ (m+1))⁻¹) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin 3) _ => hn)]
      simp
    _ ≤ ENNReal.ofReal ((R^m)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ, mul_inv_rev, ← mul_assoc]
      have hR₀ : 0 < R := by linarith
      have h₃ : 3 * R⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hR₀, one_mul]
        linarith
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h₃ (inv_nonneg.mpr (pow_nonneg hR₀.le _))

end QG.Scalar.Records
