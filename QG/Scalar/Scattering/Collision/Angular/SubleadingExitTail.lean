import QG.Scalar.Scattering.Collision.Angular.SubleadingExit
import QG.Scalar.Scattering.Collision.Angular.SubleadingHigherRows
import QG.Scalar.Scattering.Collision.Angular.SubleadingLiftedRows

/-! Summing the positive occupation exits of the scalar angular injection. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

/-- The zeroth occupation of a unit-rest vector, embedded into the full sum. -/
def subleadingSlotZero (v : AnnularFrame.UnitRestCoefficient) : AnnularFrame.UnitRestCoefficient :=
  lp.single 2 0 (v 0)

private theorem subleadingTail_norm_le {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    (v : lp E 2) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (hv : ∀ n > 0, ‖v n‖ ≤ a n) :
    ‖v - lp.single 2 0 (v 0)‖ ≤ ∑' n, a n := by
  let w := v - lp.single 2 0 (v 0)
  let f (n : ℕ) : lp E 2 := lp.single 2 n (w n)
  have hsum : HasSum f w := lp.hasSum_single ENNReal.ofNat_ne_top w
  have hslot (n : ℕ) : ‖f n‖ ≤ a n := by
    have hnorm : ‖f n‖ = ‖w n‖ := lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) n (w n)
    rw [hnorm]
    change ‖v n - lp.single 2 0 (v 0) n‖ ≤ a n
    by_cases hn : n = 0
    · subst n
      rw [lp.single_apply_self, sub_self, norm_zero]
      exact ha 0
    · rw [lp.single_apply_ne _ _ _ hn, sub_zero]
      exact hv n (Nat.pos_of_ne_zero hn)
  have hsn : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hslot hs
  change ‖w‖ ≤ _
  calc
    _ = ‖∑' n, f n‖ := congrArg norm hsum.tsum_eq.symm
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ _ := hsn.tsum_mono hs hslot

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

private theorem subleadingExit_apply_pos {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo)
    (n : ℕ) (hn : 0 < n) :
    D.subleadingExit hξ u n = D.subleadingGenerator (physicalRestCentre c ⟨ξ,hξ⟩) u n := by
  change D.subleadingGenerator (physicalRestCentre c ⟨ξ,hξ⟩) u n -
    subleadingInjection ((subleadingElasticFibre c A hξ).operator phaseTwo u) n = _
  rw [subleadingInjection_apply_pos _ n hn, sub_zero]

private theorem subleadingGenerator_row_norm (P : futureCone) (u : Lp ℂ 2 phaseTwo) (n : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ (i : Spins 2) (j : Spins (2+n)), ∀ᵐ p ∂occupationFibreMeasure 0 P,
      (∫⁻ q, ‖trialPrescribedBlock A c (mixedAdjustmentProfile D.solution.contraction.fixedPoint)
        2 (2+n) p q i j‖ₑ ^ 2 ∂occupationFibreMeasure n P) ≤ ENNReal.ofReal (B ^ 2)) :
    ‖D.subleadingGenerator P u n‖ ≤
      (Fintype.card (Spins 2) : ℝ) * (Fintype.card (Spins (2+n)) * B) *
        (∫ a, ‖u a‖ ∂phaseTwo) := by
  let g := D.subleadingGenerator P u
  let gP := fixedTotalOccupationSumUnitary P P.property g
  let E (m : ℕ) := (fixedTotalOccupationHilbert m P P.property).E
  let t : E n := gP n
  let z : fixedTotalFiniteOccupations P P.property :=
    ⟨lp.single (E := E) 2 n t, ⟨n, fun m hm => lp.single_apply_ne (E := E) 2 n t (Nat.ne_of_gt hm)⟩⟩
  have hz (m : ℕ) (hm : m ≠ n) : z.val m = 0 := lp.single_apply_ne (E := E) 2 n t hm
  have hzn : z.val n = t := lp.single_apply_self (E := E) 2 n t
  have hEntry := D.subleadingGenerator_entry P u z n hz
  have hnormInner : ‖⟪z.val, gP⟫_ℂ‖ = ‖t‖ ^ 2 := by
    change ‖⟪lp.single (E := E) 2 n t, gP⟫_ℂ‖ = ‖t‖ ^ 2
    rw [lp.inner_single_left]
    change ‖⟪t, t⟫_ℂ‖ = ‖t‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    change ‖(‖t‖ : ℂ)‖ ^ 2 = ‖t‖ ^ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)]
  let K := (Fintype.card (Spins 2) : ℝ) * (Fintype.card (Spins (2+n)) * B) *
    (∫ a, ‖u a‖ ∂phaseTwo)
  have hI : 0 ≤ ∫ a, ‖u a‖ ∂phaseTwo := integral_nonneg fun a => norm_nonneg (u a)
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  let β := mixedAdjustmentProfile D.solution.contraction.fixedPoint
  have hmeas (i : Spins 2) (j : Spins (2+n)) :
      Measurable (fun z : Shell 2 × Shell (2+n) => trialPrescribedBlock A c β 2 (2+n) z.1 z.2 i j) :=
    measurable_trialPrescribedBlock A c β (continuousOn_mixedAdjustmentProfile _) i j
  have hb := subleadingLiftedRows (trialPrescribedBlock A c β) P n B hB hmeas hrow u z.val
  have hsq : ‖t‖ * ‖t‖ ≤ K * ‖t‖ := calc
    _ = ‖⟪z.val, gP⟫_ℂ‖ := (pow_two ‖t‖).symm.trans hnormInner.symm
    _ = _ := congrArg norm hEntry
    _ ≤ K * ‖z.val n‖ := hb
    _ = _ := congrArg (fun x => K * ‖x‖) hzn
  have ht : ‖t‖ ≤ K := by
    by_cases hzero : ‖t‖ = 0
    · rwa [hzero]
    · have hpos : 0 < ‖t‖ := lt_of_le_of_ne (norm_nonneg t) (fun h => hzero h.symm)
      exact (mul_le_mul_iff_of_pos_right hpos).mp hsq
  have hnorm : ‖t‖ = ‖g n‖ := by
    change ‖fixedTotalOccupationSumUnitary P P.property g n‖ = ‖g n‖
    rw [fixedTotalOccupationSumUnitary_apply]
    exact (fixedTotalOccupationUnitary n P P.property).norm_map (g n)
  exact hnorm.symm.le.trans ht

/-- The positive outgoing occupations have a common vanishing bound after
division by the incoming invariant-mass parameter. -/
theorem subleadingExit_tail (h : SubleadingHigherRows c A) :
    ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ξ : ℝ) (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo), let v := D.subleadingExit hξ u
        ‖v - subleadingSlotZero v‖ ≤ ξ * L ξ * (∫ a, ‖u a‖ ∂phaseTwo) := by
  obtain ⟨L, hL, hlim, hrows⟩ := h
  let C : ℝ := Fintype.card (Spins 2)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  refine ⟨fun ξ => C * L ξ, fun ξ hξ => mul_nonneg hC (hL ξ hξ), ?_, ?_⟩
  · simpa only [mul_zero] using hlim.const_mul C
  intro ξ hξ u v
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  obtain ⟨B, hB, hs, hcost, hrows⟩ := hrows ξ hξ
  let d (n : ℕ) : ℝ := Fintype.card (Spins (2+n))
  let I := ∫ a, ‖u a‖ ∂phaseTwo
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  let a (n : ℕ) := C * (d n * B n) * I
  have ha (n : ℕ) : 0 ≤ a n := by
    have hd : 0 ≤ d n := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg hC (mul_nonneg hd (hB n))) hI
  have hsa : Summable a := (hs.mul_left C).mul_right I
  have hslot (n : ℕ) (hn : 0 < n) : ‖v n‖ ≤ a n := by
    change ‖D.subleadingExit hξ u n‖ ≤ a n
    rw [D.subleadingExit_apply_pos hξ u n hn]
    exact D.subleadingGenerator_row_norm P u n (B n) (hB n) (hrows _ n hn)
  calc
    _ ≤ ∑' n, a n := subleadingTail_norm_le (E := fun n => (fixedTotalOccupationHilbert n (1,0)
      unitOccupationTotal_future).E) v a ha hsa hslot
    _ = C * (∑' n, d n * B n) * I := by
      simp only [a, tsum_mul_right, tsum_mul_left]
    _ ≤ C * (ξ * L ξ) * I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hC) hI
    _ = _ := by ring

end SmoothMixedCollision
end QG.Scalar.Scattering
