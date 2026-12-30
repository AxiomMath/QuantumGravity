import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMass
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedEnergy

/-! The two measured copies of the biased Wick word on one Fock space. -/

noncomputable section
open MeasureTheory Set
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 1 ≤ r)
variable {b : ℝ} (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18)

private def trialOrderedHeight (b : ℝ) : ℝ := max 4 (Real.log (2+b))
private def trialOrderedBiasCorrection (j : ℕ) : ℝ :=
  3 * Real.exp (-(j : ℝ)) / (1 - 3 * Real.exp (-(j : ℝ)))
private def trialOrderedDamping (j : ℕ) : ℝ := (bandScale j ^ 500)⁻¹
private def trialOrderedGuard (a : ℝ) (j : ℕ) : ℝ := Real.sqrt a * Real.exp (-(j : ℝ)/2)

variable (p H : ℝ[X]) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)

local notation "β" => trialOrderedGuard a j
local notation "Γ" => trialOrderedDamping j
local notation "δ" => trialOrderedBiasCorrection j
local notation "h" => trialOrderedHeight b

/-- Use the two separate energy insertions with the taper selected for
this copy. Its height is common, so the two edges use the same reserve
function and the same slack approximation. -/
def trialOrderedWickCopy {q : ℝ} (hq : 1 ≤ q) : Op x.H :=
  let M := trialOrderedPhysicalMass x F j hj ha hq hr p L hL β ps
  let E₀ := trialStagePhysicalEnergyPair x F j hj ha hq hr L hL
    (w := fun _ => 1) measurable_const (C := 1) (fun _ => abs_one.le)
  let Eν := trialStagePhysicalReservePair x F j hj ha hq hr L hL hb hb'
  trialOrderedEnergyCopy x F j q r h a H δ Γ β M E₀ Eν

/-- The exterior sine is read using only the first lower edge. -/
def trialOrderedWickSoft : Op x.H :=
  movingOrderedWait_soft
    (trialOrderedRead x F j 1 r h (trialOrderedSineSymbol a) 1)
    (trialOrderedWickCopy x F j hj ha hr hb hb' p H L hL ps (q := 1) le_rfl)
    (trialOrderedWickCopy x F j hj ha hr hb hb' p H L hL ps (q := 2) (by norm_num))

theorem trialOrderedWickCopy_spec {q : ℝ} (hq : 1 ≤ q)
    (hp₀ : p.eval 0 = 0) (ϑ : Canonical.LogMass.Cutoff)
    {C D B : ℝ} (hD : 0 ≤ D) (hB : c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound h a ≤ B)
    (hC : ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤ C)
    (hp : ∀ t ∈ Icc (-C) C, |p.eval t| ≤ D)
    (hH : ∀ t ∈ Icc (-B) B, H.eval t ∈ Icc (0 : ℝ) 1) :
    let T := trialOrderedWickCopy x F j hj ha hr hb hb' p H L hL ps hq
    IsSelfAdjoint T ∧ decaysOnFree x T ∧
      ∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V)) := by
  obtain ⟨hM, hMB, hMF⟩ := trialOrderedPhysicalMass_spec x F j hj ha hq hr p hp₀ L hL β ps
    ϑ hD hC hp
  obtain ⟨hE, hEC, hEF⟩ := trialStagePhysicalEnergyPair_spec x F j hj ha hq hr L hL
    (w := fun _ => 1) measurable_const (C := 1) (fun _ => abs_one.le) ϑ
  have hν := trialStagePhysicalEnergyPair_spec x F j hj ha hq hr L hL
    ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
    (fun k => abs_of_nonneg (trialReserveWeight_bound hj hb hb' (omega c 1 k)).1 ▸
      (trialReserveWeight_bound hj hb hb' (omega c 1 k)).2) ϑ
  obtain ⟨hT, _, hTF⟩ := trialOrderedEnergyCopy_spec x F j q r h a ha (zero_lt_one.trans_le hr)
    H δ Γ β hM hE hν.1 hMF hEF hν.2.2 hMB hB hH
  refine ⟨hT, hTF, fun V hV => ?_⟩
  exact trialOrderedEnergyCopy_charge x F j q r h a ha (zero_lt_one.trans_le hr)
    H δ Γ β hM hV
    (trialOrderedPhysicalMass_charge x F j hj ha hq hr p L hL β ps ϑ hV)
    (hEC V hV) (hν.2.1 V hV)

/-- The full signed soft word has both physical free limits and is
self-adjoint at the original cuts. The two masses use the same fixed
stage saturation bound, including their different lower-edge tapers. -/
theorem trialOrderedWickSoft_spec (hp₀ : p.eval 0 = 0) (ϑ : Canonical.LogMass.Cutoff)
    {C D B : ℝ} (hD : 0 ≤ D) (hB : c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound h a ≤ B)
    (hC : ∀ q : ℝ, (q = 1 ∨ q = 2) → ∀ hq : 1 ≤ q,
      ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤ C)
    (hp : ∀ t ∈ Icc (-C) C, |p.eval t| ≤ D)
    (hH : ∀ t ∈ Icc (-B) B, H.eval t ∈ Icc (0 : ℝ) 1) :
    IsSelfAdjoint (trialOrderedWickSoft x F j hj ha hr hb hb' p H L hL ps) ∧
      decaysOnFree x (trialOrderedWickSoft x F j hj ha hr hb hb' p H L hL ps) ∧
      ∀ V : Set Space3, MeasurableSet V →
        Commute (trialOrderedWickSoft x F j hj ha hr hb hb' p H L hL ps)
          (x.F.charge.P (Prod.snd ⁻¹' V)) := by
  have h₁ := trialOrderedWickCopy_spec x F j hj ha hr hb hb' p H L hL ps
    (q := 1) le_rfl hp₀ ϑ hD hB (hC 1 (Or.inl rfl) _) hp hH
  have h₂ := trialOrderedWickCopy_spec x F j hj ha hr hb hb' p H L hL ps
    (q := 2) (by norm_num) hp₀ ϑ hD hB (hC 2 (Or.inr rfl) _) hp hH
  refine ⟨movingOrderedWait_soft_selfAdjoint
      (trialOrderedRead_selfAdjoint x F j 1 r h (trialOrderedSineSymbol_measurable a) zero_le_one)
      h₁.1 h₂.1,
    movingOrderedWait_soft_decays _ _ _
      (trialOrderedRead_free x F j 1 r h (trialOrderedSineSymbol_measurable a) zero_le_one
        (fun _ _ => Real.abs_sin_le_one (trialOrderedMeasuredAngle a _))) h₁.2.1 h₂.2.1, ?_⟩
  intro V hV
  have hJ := trialOrderedRead_charge x F j 1 r h (trialOrderedSineSymbol_measurable a)
    zero_le_one (fun _ _ => Real.abs_sin_le_one (trialOrderedMeasuredAngle a _)) _
    (measurable_snd hV)
  have h₁' := h₁.2.2 V hV
  have h₂' := h₂.2.2 V hV
  exact h₁'.add_left (((hJ.mul_left (h₁'.sub_left h₂')).mul_left hJ).smul_left (1/7 : ℝ))

/-- A fixed stage chooses both polynomials before its physical radii.
One slack interval also covers any supplied classical radius. -/
theorem exists_trialOrderedWickSoft (C₀ : ℝ) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (ϑ : Canonical.LogMass.Cutoff) :
    ∃ p H : ℝ[X], p.eval 0 = 0 ∧
      (∀ i ≤ j, ∀ t ∈ Icc (-(b₀*a^3)) (b₀*a^3),
        |iteratedDeriv i p.eval t - iteratedDeriv i id t| ≤ Real.exp (-8*(j : ℝ)^4)*b₀*a^3) ∧
      (∀ i ≤ j, ∀ t ∈ Icc (-C₀) C₀,
        |iteratedDeriv i H.eval t -
          iteratedDeriv i (fun u => Real.smoothTransition (h*u/a^3-1)) t| ≤ Real.exp (-8*(j : ℝ)^4)) ∧
      ∀ r : ℝ, ∀ hr : 1 ≤ r,
        let T := trialOrderedWickSoft x F j hj ha hr hb hb' p H L hL ps
        IsSelfAdjoint T ∧ decaysOnFree x T ∧
          ∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V)) := by
  obtain ⟨C, p, _, hp₀, hp, hpJet, hC⟩ := exists_trialOrderedMass_saturation x F j hj ha L hL β ps hb₀
  let D := 2*b₀*a^3
  let B := max C₀ (c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound h a)
  have hD : 0 ≤ D := by positivity
  have hB : 0 ≤ B := by
    have hL : 0 ≤ trialOrderedLengthBound h a := by unfold trialOrderedLengthBound; positivity
    exact (add_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _) hD) hL).trans (le_max_right _ _)
  obtain ⟨H, hH, hJet⟩ := movingOrderedWait_exists_slack_polynomial j (a := a) (height := h) hB
    (Real.exp_pos (-8*(j : ℝ)^4))
  refine ⟨p, H, hp₀, hpJet, ?_, ?_⟩
  · intro i hi t ht
    exact hJet i hi t (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _) ht)
  · intro r hr
    exact trialOrderedWickSoft_spec x F j hj ha hr hb hb' p H L hL ps hp₀ ϑ hD
      (le_max_right _ _) (fun q hq hq₁ => hC q hq hq₁ r hr) hp hH

private def trialOrderedLegWidth (c : Constants) (j : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  c.hbar * ((n+3 : ℕ) : ℝ) * (2 * bandScale j ^ 16 / c.length) / r

private theorem trialOrderedLegWidth_nonneg (hr : 0 < r) (n : ℕ) :
    0 ≤ trialOrderedLegWidth c j r n := by
  have hc : 0 < c.hbar := c.quantum
  have hL : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  unfold trialOrderedLegWidth
  positivity

private theorem trialOrderedWickCopy_transfer (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N)
    {q : ℝ} (hq : 1 ≤ q) :
    let m := (p.natDegree : ℝ) * trialOrderedLegWidth c j r N
    let e := trialOrderedLegWidth c j r 2
    TrialTransferUp x.F.energy (trialOrderedWickCopy x F j hj ha hr hb hb' p H L hL ps hq)
      (2*((H.natDegree : ℝ)*m)+max m e) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hm : 0 ≤ (p.natDegree : ℝ) * trialOrderedLegWidth c j r N :=
    mul_nonneg (Nat.cast_nonneg _) (trialOrderedLegWidth_nonneg (c := c) j hr₀ N)
  have hx : ∀ (t : TrialRealTaylorTerm), t.degree = 2 →
      ∀ z ∈ [t], z.degree ≤ 2 := by
    intro t ht z hz
    simp [List.mem_singleton.mp hz, ht]
  apply trialOrderedEnergyCopy_transfer x F j q r h a ha hr₀ H δ Γ β hm
  · exact trialOrderedPhysicalMass_transfer x F j hj ha hq hr p L hL β ps N hN
  · unfold trialStagePhysicalEnergyPair
    exact trialStagePhysicalTaylorWick_transfer x F j hj ha hq hr _ _ _ _ 2 (hx _ rfl)
  · unfold trialStagePhysicalReservePair trialStagePhysicalEnergyPair
    exact trialStagePhysicalTaylorWick_transfer x F j hj ha hq hr _ _ _ _ 2 (hx _ rfl)

/-- On every occupation, the signed word transfers at most the two
slack powers and the larger of the mass and reserve widths. The exterior
sine adds no transfer. -/
theorem trialOrderedWickSoft_transfer (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N) :
    let m := (p.natDegree : ℝ) * trialOrderedLegWidth c j r N
    let e := trialOrderedLegWidth c j r 2
    TrialTransferUp x.F.energy (trialOrderedWickSoft x F j hj ha hr hb hb' p H L hL ps)
      (2*((H.natDegree : ℝ)*m)+max m e) := by
  have h₁ := trialOrderedWickCopy_transfer x F j hj ha hr hb hb' p H L hL ps N hN (q := 1) le_rfl
  have h₂ := trialOrderedWickCopy_transfer x F j hj ha hr hb hb' p H L hL ps N hN (q := 2) (by norm_num)
  have hJ : TrialTransferUp x.F.energy
      (trialOrderedRead x F j 1 r h (trialOrderedSineSymbol a) 1) 0 :=
    TrialTransferUp.of_commutes fun t => by
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact trialOrderedRead_charge x F j 1 r h (trialOrderedSineSymbol_measurable a) zero_le_one
        (fun _ _ => Real.abs_sin_le_one (trialOrderedMeasuredAngle a _)) _ (measurable_fst measurableSet_Iic)
  have hEnd := ((hJ.mul (h₁.sub h₂)).mul hJ).smulReal (1/7)
  exact h₁.add (by simpa only [zero_add, add_zero] using hEnd)

/-- A common lower threshold makes the full signed word transfer by
at most one physical energy unit on every later radius of the stage. -/
theorem exists_trialOrderedWickSoft_transferThreshold (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, ∀ hr : 1 ≤ r, R ≤ r →
      TrialTransferUp x.F.energy (trialOrderedWickSoft x F j hj ha hr hb hb' p H L hL ps) 1 := by
  let X := (p.natDegree : ℝ) * trialOrderedLegWidth c j 1 N
  let Y := trialOrderedLegWidth c j 1 2
  let B := (2*(H.natDegree : ℝ)+1)*X + Y
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (trialOrderedLegWidth_nonneg j zero_lt_one N)
  have hY : 0 ≤ Y := trialOrderedLegWidth_nonneg j zero_lt_one 2
  refine ⟨max 1 B, le_max_left _ _, fun r hr hR => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have heq (n : ℕ) : trialOrderedLegWidth c j r n = trialOrderedLegWidth c j 1 n / r := by
    simp [trialOrderedLegWidth]
  refine (trialOrderedWickSoft_transfer x F j hj ha hr hb hb' p H L hL ps N hN).mono ?_
  rw [heq N, heq 2, ← mul_div_assoc]
  change 2*((H.natDegree : ℝ)*(X/r)) + max (X/r) (Y/r) ≤ 1
  have hMax : max (X/r) (Y/r) ≤ X/r + Y/r :=
    max_le (le_add_of_nonneg_right (div_nonneg hY hr₀.le))
      (le_add_of_nonneg_left (div_nonneg hX hr₀.le))
  calc
    _ ≤ 2*((H.natDegree : ℝ)*(X/r)) + (X/r + Y/r) := add_le_add le_rfl hMax
    _ = B/r := by unfold B; ring
    _ ≤ 1 := (div_le_iff₀ hr₀).mpr (by simpa only [one_mul] using (le_max_right 1 B).trans hR)

end QG.Scalar.Scattering
