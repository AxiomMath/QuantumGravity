import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowFubini
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionPairAnchor

/-! The fixed installed row has the analytic bounds required by the
bounded local shell and its seven-place energy commutator. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition FittedTaylorWickSymmetry QG.Spectral
open private rawActiveCut rawActiveCut_finite from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds

variable {H : Hilbert} (S : Sectors H)

private theorem sectorMass_le (n : ℕ) (v : H.E) :
    (sectorInner (S.wave n v) (S.wave n v)).re ≤ ‖v‖ ^ 2 := by
  have hs : HasSum (fun n => (sectorInner (S.wave n v) (S.wave n v)).re) (‖v‖ ^ 2) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact Complex.reCLM.hasSum (S.inner v v)
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n fun k _ => by
    rw [← sector_integral_sq (S.valid k v)]
    exact integral_nonneg fun _ => sq_nonneg _

private theorem rowCut_contract (c : Constants) (r D : ℝ) (v : H.E) :
    ‖responseCalibrationRowCut S c r D v‖ ≤ ‖v‖ := by
  let E := (S.fock (c.hbar/r)).energy
  have hN := boundedNorm E (indBB (measurableSet_Icc (a := (0 : ℝ)) (b := D))) zero_le_one (fun e => by
    by_cases he : e ∈ Icc 0 D <;> simp [ind, he])
  rw [boundedInd E measurableSet_Icc] at hN
  change ‖E.P (Icc 0 D) v‖ ≤ ‖v‖
  simpa only [one_mul] using (E.P (Icc 0 D)).le_of_opNorm_le hN v

private def positionProfileCost (c : Constants) (r a : ℝ) (n m : ℕ) (mark : Option Bool) : ℝ :=
  (((n+m).factorial : ℝ) / m.factorial) *
    (responseCalibrationMarkCost c a mark)^2 *
    (2 * c.hbar * (min 1 a⁻¹ * a) / r^2 * (1+(n+m) : ℕ))

private theorem positionProfileCost_nonnegative (c : Constants) {r a : ℝ}
    (ha : 0 < a) (n m : ℕ) (mark : Option Bool) :
    0 ≤ positionProfileCost c r a n m mark := by
  have := c.quantum.le
  unfold positionProfileCost
  positivity

private theorem positionProfile_mass_cut (c : Constants) (r a D : ℝ) {B : Set Space3}
    (hB : MeasurableSet B) (ha : 0 < a) (hr : 0 ≤ r) (n m : ℕ)
    (mark : Option Bool) (v : H.E) :
    let P := responseCalibrationPositionOutsideProfile S c r a B n m mark
      (responseCalibrationRowCut S c r D v)
    let ν := ((dm n).prod (dm m)).prod (volume : Measure Space3)
    (∀ d, MemLp (P d) 2 ν) ∧
      ∀ d, (∫ z, ‖P d z‖^2 ∂ν) ≤ positionProfileCost c r a n m mark * ‖v‖^2 := by
  intro P ν
  let u := responseCalibrationRowCut S c r D v
  have h := responseCalibration_positionOutsideProfile_bound S c r a hB ha hr n m mark u
  have hcost := positionProfileCost_nonnegative c (r := r) ha n m mark
  refine ⟨h.1, fun d => ?_⟩
  calc
    _ ≤ ∑ e : Spins 1, ∫ z, ‖P e z‖^2 ∂ν :=
      Finset.single_le_sum (fun e _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ d)
    _ ≤ positionProfileCost c r a n m mark *
          (sectorInner (S.wave (1+(n+m)) u) (S.wave (1+(n+m)) u)).re := by
      refine h.2.trans_eq ?_
      unfold positionProfileCost
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sectorMass_le S (1+(n+m)) u).trans
      (pow_le_pow_left₀ (norm_nonneg _) (rowCut_contract S c r D v) 2)) hcost

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    (m : ℕ)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "K" => installedPolarizedKernel c B L r ε

set_option maxHeartbeats 300000 in
private theorem installedPolarizedKernel_position (hL : 0 < L) (hr : 0 < r)
    (place : Option ResponseCalibrationSevenSlots) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : H.E,
      (Integrable fun b => ∫ p, responseCalibrationRowIntegrand (m := m) S c r D ω K place x y b p
        ∂responseCalibrationRowMeasure (i+1) (o+1) m) ∧
      ‖responseCalibrationPositionRow (m := m) S c r D ω K place x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let p := o+1
  let n := i+1
  let α := dm p
  let β := dm n
  let τ := dm m
  let U := rawActiveCut j p
  let V := rawActiveCut j n
  let Z := ResponseCalibrationMiddleModes n p m
  let ν := responseCalibrationMiddleMeasure n p m
  let mark := responseCalibrationPositionMark ω place
  let a := radius B.1
  let E₁ := positionProfileCost c r a p m (mark (.inl 0))
  let E₂ := positionProfileCost c r a n m (mark (.inl 1))
  have ha : 0 < a := radius_pos B.1
  have hE₁ : 0 ≤ E₁ := positionProfileCost_nonnegative c ha p m _
  have hE₂ : 0 ≤ E₂ := positionProfileCost_nonnegative c ha n m _
  have hU : MeasurableSet U := measurable_fst (trialLegSet_measurable (unitBand_measurable j) p)
  have hV : MeasurableSet V := measurable_fst (trialLegSet_measurable (unitBand_measurable j) n)
  obtain ⟨C, hC, hM, hB, hS⟩ := installedPositionMiddleKernel_bounds c B L r ε hL hr.ne'
  let W := C * Real.sqrt (β.real V * E₁) * Real.sqrt (α.real U * E₂)
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine ⟨(Fintype.card (Spins 1) : ℝ) * W, mul_nonneg (Nat.cast_nonneg _) hW, ?_⟩
  intro x y
  let P := responseCalibrationRowCut S c r D
  let F := responseCalibrationPositionOutsideProfile S c r a (unitBand j) p m (mark (.inl 0)) (P y)
  let G := responseCalibrationPositionOutsideProfile S c r a (unitBand j) n m (mark (.inl 1)) (P x)
  have hF := positionProfile_mass_cut S c r a D (unitBand_measurable j) ha hr.le p m (mark (.inl 0)) y
  have hG := positionProfile_mass_cut S c r a D (unitBand_measurable j) ha hr.le n m (mark (.inl 1)) x
  let _ : SigmaFinite α := instSigmaFiniteModesDm p
  let _ : SigmaFinite β := instSigmaFiniteModesDm n
  let _ : SigmaFinite τ := instSigmaFiniteModesDm m
  let J : Z × Space3 → Space3 × (Modes (o+1) × Modes (i+1)) := fun z => (z.2,z.1.1)
  have hJ : Measurable J := measurable_snd.prodMk measurable_fst.fst
  let middleMark : Fin 5 → Option Bool := fun t => mark (.inr t)
  let M := (fun z : Space3 × (Modes (o+1) × Modes (i+1)) =>
    installedPositionMiddleKernel c B L r ε middleMark z.1 z.2.1 z.2.2) ∘ J
  have hMeas := (hM middleMark).comp hJ
  let T (d : Spins 1) (z : Z × Space3) :=
    M z * conj (F d ((z.1.1.1,z.1.2),z.2)) * G d ((z.1.1.2,z.1.2),z.2)
  have hp := fun (d : Spins 1) => responseCalibration_positionPair_anchor
    (α := α) (β := β) (τ := τ) (ξ := volume) (f := F d) (g := G d) («K» := M) hU hV
    (rawActiveCut_finite j p) (rawActiveCut_finite j n) (hF.1 d) (hG.1 d) hC
    hMeas.aestronglyMeasurable (fun z => hB middleMark z.2 z.1.1.1 z.1.1.2)
    (fun z hz => hS middleMark z.2 z.1.1.1 z.1.1.2 hz)
  have hInt (d : Spins 1) : Integrable (fun b => ∫ z, T d (z,b) ∂ν) := (hp d).2.1
  have hb (d : Spins 1) : ‖∫ b, ∫ z, T d (z,b) ∂ν‖ ≤ W * ‖x‖ * ‖y‖ := by
    refine (hp d).2.2.trans ?_
    have h₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hF.2 d) (measureReal_nonneg (μ := β) (s := V)))
    have h₂ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hG.2 d) (measureReal_nonneg (μ := α) (s := U)))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC) h₂ (Real.sqrt_nonneg _)
      (mul_nonneg hC (Real.sqrt_nonneg _))).trans_eq ?_
    rw [← mul_assoc (β.real V) E₁, ← mul_assoc (α.real U) E₂,
      Real.sqrt_mul' _ (sq_nonneg ‖y‖), Real.sqrt_mul' _ (sq_nonneg ‖x‖),
      Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)]
    unfold W
    ring
  have hrow (b : Space3) :
      (∫ q, responseCalibrationRowIntegrand (m := m) S c r D ω K place x y b q
        ∂responseCalibrationRowMeasure n p m) =
      ∫ z, ∑ d : Spins 1, T d (z,b) ∂ν :=
    installedPolarizedKernel_anchor_eq c B L r D ε (m := m) S hL place x y b
  have hsum (d : Spins 1) : ∀ᵐ b ∂volume, Integrable (fun z => T d (z,b)) ν := (hp d).1
  have hsplit : ∀ᵐ b ∂volume,
      (∫ q, responseCalibrationRowIntegrand (m := m) S c r D ω K place x y b q
        ∂responseCalibrationRowMeasure n p m) = ∑ d : Spins 1, ∫ z, T d (z,b) ∂ν := by
    filter_upwards [ae_all_iff.mpr hsum] with b hi
    rw [hrow, integral_finsetSum _ (fun d _ => hi d)]
  refine ⟨(integrable_finsetSum Finset.univ (fun d _ => hInt d)).congr (Filter.EventuallyEq.symm hsplit), ?_⟩
  unfold responseCalibrationPositionRow
  rw [integral_congr_ae hsplit, integral_finsetSum _ (fun d _ => hInt d)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun d _ => hb d)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- All eight position rows are integrable at the original cap and
spectator occupation. The unmarked row defines a bounded sesquilinear form. -/
theorem installedPolarizedKernel_positionRowBounds (hL : 0 < L) (hr : 0 < r) :
    ∃ C : ℝ, ResponseCalibrationPositionRowBounds (m := m) S c r D ω K C := by
  obtain ⟨C, hC, hNone⟩ := installedPolarizedKernel_position S c B L r D ε m hL hr none
  refine ⟨C, hC, ?_, ?_, fun x y => (hNone x y).2⟩
  · intro place x y
    exact ae_of_all _ (installedPolarizedKernel_momenta c B L r D ε (m := m) S hL place x y)
  · intro place x y
    obtain ⟨_, _, h⟩ := installedPolarizedKernel_position S c B L r D ε m hL hr place
    exact (h x y).1

end QG.Scalar.Scattering.ParticleCalibration
