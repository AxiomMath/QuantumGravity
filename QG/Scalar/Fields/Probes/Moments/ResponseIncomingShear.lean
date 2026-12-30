import QG.Scalar.Fields.Probes.Moments.ResponseIncomingMoment
import QG.Scalar.Fields.Probes.Moments.ResponseDilatedShearSuffix
import QG.Boson.Removal.Quadratic

/-! The actual quadratic symbol with one incoming clipped-moment graph. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Boson.Removal
open private response_homogeneous_shear_supported from QG.Scalar.Fields.Probes.Moments.ResponseDilatedShearSuffix
open private response_unweighted_modes_measurable response_pairLift_support
  from QG.Scalar.Fields.Probes.Moments.ResponseWeightedShearSuffix
open private phasedPlane legValue phasedPlane_eval from QG.Boson.Removal.Pair
open private realPlane_memLp realPlane_support from QG.Boson.Removal.Pair.Plane
open private integral_firstLeg firstLeg_support from QG.Boson.Removal.Spin
open private quadratic_difference from QG.Boson.Removal.Quadratic

private theorem response_plane_unweight {F : MomentumPair → ℂ}
    (hF : MemLp (responseWeightedPlane F) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0) : MemLp F 2 volume := by
  let g (p : MomentumPair) : ℝ :=
    ‖p.1‖ ^ (23 / 30 : ℝ) * ‖p.2‖ ^ (23 / 30 : ℝ)
  have hg : Measurable (fun p => (g p : ℂ)) := by dsimp [g]; fun_prop
  have hEq : (fun p => responseWeightedPlane F p * (g p : ℂ)) =ᵐ[volume] F := by
    change _ =ᵐ[(volume : Measure Space3).prod volume] _
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : Space3)),
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : Space3))] with p h₁ h₂
    have h (k : Space3) (hk : k ≠ 0) :
        ‖k‖ ^ (-23 / 30 : ℝ) * ‖k‖ ^ (23 / 30 : ℝ) = 1 := by
      rw [← Real.rpow_add (norm_pos_iff.mpr hk)]
      norm_num
    simp only [g, responseWeightedPlane, Complex.ofReal_mul]
    calc
      _ = F p * ((‖p.1‖ ^ (-23 / 30 : ℝ) * ‖p.1‖ ^ (23 / 30 : ℝ) : ℝ) : ℂ) *
          ((‖p.2‖ ^ (-23 / 30 : ℝ) * ‖p.2‖ ^ (23 / 30 : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      _ = F p := by rw [h _ h₁, h _ h₂]; simp
  have hFm : AEStronglyMeasurable F volume :=
    (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable).congr hEq
  refine (hF.norm.const_mul (responseEdgeFactor ^ 2)).mono' hFm ?_
  filter_upwards [hEq] with p hp
  by_cases h : 2 < ‖p.1‖ ∨ 2 < ‖p.2‖
  · rw [hs _ h, norm_zero]
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have h₁ : ‖p.1‖ ≤ 2 := le_of_not_gt fun h₁ => h (Or.inl h₁)
  have h₂ : ‖p.2‖ ≤ 2 := le_of_not_gt fun h₂ => h (Or.inr h₂)
  have hg₀ : 0 ≤ g p := by dsimp [g]; positivity
  have hgb : g p ≤ responseEdgeFactor ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h₁ (by norm_num))
      (Real.rpow_le_rpow (norm_nonneg _) h₂ (by norm_num)) (by positivity)
      (by unfold responseEdgeFactor; positivity)
  rw [← hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg₀]
  exact (mul_le_mul_of_nonneg_left hgb (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem response_reflected_incoming {H : Hilbert} (S : Sectors H) {d e : ℕ} (h : d + e = 2)
    (r t : Bool) (a b : Component) {F : MomentumPair → ℂ}
    (hF : MemLp (responseWeightedPlane F) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0) :
    let K := pairLift h a b (phasedPlane r t a b F)
    ∃ T : Op H, ‖T‖ ≤ 9 * responseEdgeFactor ^ 2 * Real.sqrt (∫ p, ‖responseWeightedPlane F p‖ ^ 2) ∧
      ∀ u v : realFrameSpace, ∀ y, ResponseMomentGraph S 2 (S.expVec (configuration v)) y →
        ⟪S.expVec (configuration u), T y⟫_ℂ =
          Removal.symbol K (configuration u) (configuration v) *
            Complex.exp (pairAmp (configuration u) (configuration v)) := by
  let K := pairLift h a b (phasedPlane r t a b F)
  have hP (p : MomentumPair) (hp : 2 < ‖p.1‖ ∨ 2 < ‖p.2‖) : phasedPlane r t a b F p = 0 := by
    have hp' : 2 < ‖(reflectPair r t p).1‖ ∨ 2 < ‖(reflectPair r t p).2‖ := by
      simpa only [reflectPair_apply, norm_reflectLeg] using hp
    simp only [phasedPlane, realPlane_support hs _ hp', zero_mul]
  obtain ⟨hW, hI⟩ := response_weighted_pairLift h r t a b hF
  obtain ⟨T, hT, hPair⟩ := response_normal_incoming_moment S h
    (response_unweighted_modes_measurable hW) (response_pairLift_support h a b hP) hW
  have hK : MemLp K 2 ((dm d).prod (dm e)) :=
    pairLift_memLp h a b ((((realPlane_memLp (response_plane_unweight hF hs)).comp_measurePreserving
      (reflectPair_preserving r t)).mul_const _).mul_const _)
  refine ⟨T, hT.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI) (by positivity)), ?_⟩
  intro u v y hy
  exact (hPair hy _).trans (normal_coherent S hK (config_valid u) (config_valid v))

private theorem response_spin_incoming {H : Hilbert} (S : Sectors H) (a b : Component)
    {F : MomentumPair → ℂ} (hF : MemLp (responseWeightedPlane F) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0) :
    let q (u v : realFrameSpace) : ℂ :=
      ((∫ p, F p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ)
    ∃ T : Op H, ‖T‖ ≤ 4 * (9 * responseEdgeFactor ^ 2 *
        Real.sqrt (∫ p, ‖responseWeightedPlane F p‖ ^ 2)) ∧
      ∀ u v : realFrameSpace, ∀ y, ResponseMomentGraph S 2 (S.expVec (configuration v)) y →
        ⟪S.expVec (configuration u), T y⟫_ℂ =
          (q u u - 2 * q u v + q v v) * Complex.exp (pairAmp (configuration u) (configuration v)) := by
  let B := 9 * responseEdgeFactor ^ 2 * Real.sqrt (∫ p, ‖responseWeightedPlane F p‖ ^ 2)
  obtain ⟨T20, h20, hP20⟩ := response_reflected_incoming S (rfl : 2 + 0 = 2) true true a b hF hs
  obtain ⟨T11, h11, hP11⟩ := response_reflected_incoming S (rfl : 1 + 1 = 2) true false a b hF hs
  obtain ⟨T02, h02, hP02⟩ := response_reflected_incoming S (rfl : 0 + 2 = 2) false false a b hF hs
  let T : Op H := T20 - (2 : ℂ) • T11 + T02
  refine ⟨T, ?_, ?_⟩
  · calc
      _ ≤ ‖T20 - (2 : ℂ) • T11‖ + ‖T02‖ := norm_add_le _ _
      _ ≤ (‖T20‖ + ‖(2 : ℂ) • T11‖) + ‖T02‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (B + 2 * B) + B := by
        rw [norm_smul, Complex.norm_ofNat]
        exact add_le_add (add_le_add h20 (mul_le_mul_of_nonneg_left h11 (by norm_num))) h02
      _ = _ := by change _ = 4 * B; ring
  intro u v y hy
  let q (u v : realFrameSpace) : ℂ :=
    ((∫ p, F p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ)
  have hPlain := response_plane_unweight hF hs
  have e20 : Removal.symbol (pairLift (rfl : 2 + 0 = 2) a b (phasedPlane true true a b F))
      (configuration u) (configuration v) = q u u := by
    simp_rw [symbol_pairLift, pairJoin_symm_20]
    simpa [q, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval true true a b hPlain u u
  have e11 : Removal.symbol (pairLift (rfl : 1 + 1 = 2) a b (phasedPlane true false a b F))
      (configuration u) (configuration v) = q u v := by
    simp_rw [symbol_pairLift, pairJoin_symm_11]
    simpa [legValue, modeProd, Fin.prod_univ_one] using
      phasedPlane_eval true false a b hPlain u v
  have e02 : Removal.symbol (pairLift (rfl : 0 + 2 = 2) a b (phasedPlane false false a b F))
      (configuration u) (configuration v) = q v v := by
    simp_rw [symbol_pairLift, pairJoin_symm_02]
    simpa [q, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval false false a b hPlain v v
  change ⟪S.expVec (configuration u), T y⟫_ℂ =
    (q u u - 2 * q u v + q v v) * Complex.exp (pairAmp (configuration u) (configuration v))
  simp only [T, add_apply, sub_apply,
    smul_apply, inner_add_right, inner_sub_right, inner_smul_right,
    hP20 u v y hy, hP11 u v y hy, hP02 u v y hy, e20, e11, e02]
  ring

set_option maxHeartbeats 1000000 in
/-- The quadratic part of the literal cut Stone symbol has a bounded
    realization on the incoming first clipped moment, uniformly in the
    cut and the amplitude at its homogeneous contracted weight. -/
theorem response_shear_incoming_symbol (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) {H : Hilbert} (S : Sectors H) {f : Amp},
      Amplitude f → Amplitude (weightAmp responseContractedWeight f) →
      ∃ T : Op H, ‖T‖ ≤ C * normAmp (weightAmp responseContractedWeight f) ∧
        ∀ u v : realFrameSpace, ∀ y, ResponseMomentGraph S 2 (S.expVec (configuration v)) y →
          ⟪S.expVec (configuration u), T y⟫_ℂ =
            ((3 / (c.hbar : ℂ)) * A.A (shift f) (v-u) (v-u)) *
              Complex.exp (pairAmp (configuration u) (configuration v)) := by
  obtain ⟨D, hD, hSym⟩ := response_homogeneous_shear_supported c
  let B := 4 * (9 * responseEdgeFactor ^ 2 * Real.sqrt D)
  let p : ℂ := 3 / c.hbar
  have hp : p ≠ 0 := div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr c.quantum.ne')
  let C : ℝ := ‖p‖ * ((Fintype.card (Spins 3) : ℝ) * B)
  have hC : 0 < C := by
    have hc : (0 : ℝ) < Fintype.card (Spins 3) := Nat.cast_pos.mpr Fintype.card_pos
    dsimp [C, B, responseEdgeFactor]
    positivity [norm_pos_iff.mpr hp, hD, hc]
  refine ⟨C, hC, fun A {H} S {f} hf hw => ?_⟩
  obtain ⟨K, hK, hEq, hW⟩ := hSym A
  let q (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ k,
    spinTriple (i 0) (i 1) (i 2) (fun k => K k i) (frameRep (shift f)) (frameRep u) (frameRep v) k).re : ℂ)
  have hEach (i : Spins 3) : ∃ T : Op H, ‖T‖ ≤ B * normAmp (weightAmp responseContractedWeight f) ∧
      ∀ u v : realFrameSpace, ∀ y, ResponseMomentGraph S 2 (S.expVec (configuration v)) y →
        ⟪S.expVec (configuration u), T y⟫_ℂ =
          (q i u u - 2 * q i u v + q i v v) * Complex.exp (pairAmp (configuration u) (configuration v)) := by
    have hs := firstLeg_support (fun k j => hK k i j) (frameRep (shift f)) (i 0)
    have hf' := hW f hf hw i
    obtain ⟨T, hT, hP⟩ := response_spin_incoming S (i 1) (i 2) hf'.1 hs
    refine ⟨T, hT.trans ?_, ?_⟩
    · have hroot := Real.sqrt_le_sqrt hf'.2
      rw [Real.sqrt_mul hD.le, Real.sqrt_sq (show 0 ≤ normAmp (weightAmp responseContractedWeight f) from Real.sqrt_nonneg _)] at hroot
      simpa only [B, mul_assoc] using
        (mul_le_mul_of_nonneg_left hroot (show 0 ≤ 4 * (9 * responseEdgeFactor ^ 2) by positivity))
    · intro u v y hy
      have hpair (u v : realFrameSpace) := integral_firstLeg (i 0) (i 1) (i 2)
        (fun k => K k i) (frameRep (shift f)) (frameRep u) (frameRep v)
      simpa only [q, hpair u u, hpair u v, hpair v v] using hP u v y hy
  choose T hT hP using hEach
  refine ⟨p • ∑ i, T i, ?_, ?_⟩
  · rw [norm_smul]
    have hnorm : ‖∑ i, T i‖ ≤ (Fintype.card (Spins 3) : ℝ) *
        (B * normAmp (weightAmp responseContractedWeight f)) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : Spins 3, B * normAmp (weightAmp responseContractedWeight f) :=
          Finset.sum_le_sum fun i _ => hT i
        _ = _ := by simp
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hnorm (norm_nonneg p)
  · intro u v y hy
    have hSum (u v : realFrameSpace) : ∑ i, q i u v = (A.A (shift f) u v : ℂ) := by
      rw [hEq, Complex.re_sum, Complex.ofReal_sum]
    simp only [smul_apply, sum_apply, inner_smul_right,
      inner_sum, hP _ _ _ _ hy, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hSum]
    have hQ : (A.A (shift f) u u : ℂ) - 2 * (A.A (shift f) u v : ℂ) + (A.A (shift f) v v : ℂ) =
        (A.A (shift f) (v-u) (v-u) : ℂ) := by
      have h := quadratic_difference A (shift f) u v
      exact_mod_cast (show A.A (shift f) u u - 2 * A.A (shift f) u v + A.A (shift f) v v = _ by
        linarith only [h])
    rw [hQ, mul_assoc]

end QG.Scalar.Fields
