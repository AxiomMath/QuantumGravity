import QG.Boson.Removal.Pair
import QG.Boson.WeightedPair

/-! Quadratic removal symbols for one spin component of a contracted cubic. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Boson.Removal
open ScalarModel

private theorem weight_shiftAmp (w : Space3 → ℝ) (he : ∀ k, w (-k) = w k) (f : Amp) :
    weightAmp w (shiftAmp f) = shiftAmp (weightAmp w f) := by
  funext k i
  by_cases hi : i = sc <;>
    simp only [weightAmp, shiftAmp, rotateScalar, signAmp, undoScalar, hi, ite_true, ite_false,
      realMate, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_neg, he,
      Complex.conj_ofReal, Complex.conj_I] <;> ring

theorem weighted_shift_bound (w : Space3 → ℝ) (he : ∀ k, w (-k) = w k) {f : Amp}
    (hf : Amplitude f) (hw : Amplitude (weightAmp w f)) :
    Amplitude (weightAmp w (frameRep (shift f))) ∧
      normAmp (weightAmp w (frameRep (shift f))) ≤ 2 * normAmp (weightAmp w f) := by
  have h : weightAmp w (frameRep (shift f)) =ᵐ[volume] frameRep (shift (weightAmp w f)) := by
    filter_upwards [shift_rep hf, shift_rep hw] with k h₁ h₂
    change (w k : ℂ) • frameRep (shift f) k = _
    rw [h₁, h₂]
    exact congrFun (weight_shiftAmp w he f) k
  have hv := (frameRep_real (shift (weightAmp w f))).1
  refine ⟨⟨fun a => (hv.1 a).ae_eq (h.symm.mono fun _ hk => congrFun hk a), ?_⟩, ?_⟩
  · filter_upwards [hv.2, h] with k hk heq
    rwa [heq]
  · let u := weightAmp w (frameRep (shift f))
    change Real.sqrt (pairAmp u u).re ≤ _
    rw [realFrame_pair_congr h h, realFrame_pair_rep, Complex.ofReal_re,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact shift_bound hw

private theorem firstLeg_apply (a : Component) (K : Shell 3 → ℂ) (g : Amp) (p : MomentumPair) :
    firstLeg a K g p = K ![-p.1 - p.2, p.1, p.2] * g (-p.1 - p.2) a := by
  have h : -(-p.1 - p.2) - p.1 = p.2 := by abel
  simp only [firstLeg, planeTriple, h]

private theorem weighted_firstLeg (a : Component) (K : Shell 3 → ℂ) (g : Amp) :
    weightedPlane (firstLeg a K g) = weightedPairKernel a K g := by
  funext p
  rw [weightedPlane, firstLeg_apply, weightedPairKernel]

private theorem firstLeg_support {C : ℝ} {n : ℕ} {K : Shell 3 → ℂ}
    (hk : ∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i)) (g : Amp) (a : Component) :
    ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → firstLeg a K g p = 0 := by
  have htwo : 2 / (2 : ℝ) ^ n ≤ 2 := by
    apply div_le_self (by norm_num)
    exact one_le_pow₀ (by norm_num)
  have hzero (k : Shell 3) (i : Fin 3) (hi : 2 < ‖k i‖) : K k = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [shellMajorant, ite_eq_right (htwo.trans_lt hi).not_ge, mul_zero] using hk k i
  intro p hp
  rw [firstLeg_apply]
  obtain h | h := hp
  · rw [hzero ![-p.1 - p.2, p.1, p.2] 1 h, zero_mul]
  · rw [hzero ![-p.1 - p.2, p.1, p.2] 2 h, zero_mul]

private theorem firstLeg_memLp_of_weighted (a : Component) {K : Shell 3 → ℂ} {g : Amp}
    (hk : Measurable K) (hg : Amplitude g)
    (hw : MemLp (weightedPlane (firstLeg a K g)) 2 volume) :
    MemLp (firstLeg a K g) 2 volume := by
  apply hw.norm.mono' (firstLeg_meas a hk hg)
  apply ae_of_all
  intro p
  have h (k : Space3) : 1 ≤ removalWeight k := by
    unfold removalWeight
    exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  simp only [weightedPlane, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (removalWeight_nonneg _)]
  exact (le_mul_of_one_le_right (norm_nonneg _) (h p.1)).trans
    (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (removalWeight_nonneg _)) (h p.2))

private theorem spinTriple_firstLeg (a b d : Component) (K : Shell 3 → ℂ)
    (f g h : Amp) (p : MomentumPair) :
    firstLeg a K f (p.2, -p.1 - p.2) * g p.2 b * h (-p.1 - p.2) d =
      spinTriple a b d K f g h p := by
  have hp : -p.2 - (-p.1 - p.2) = p.1 := by abel
  rw [firstLeg_apply, hp]
  rfl

private def planeCycle : MomentumPair ≃ᵐ MomentumPair where
  toFun p := (p.2, -p.1 - p.2)
  invFun p := (-p.1 - p.2, p.1)
  left_inv p := by
    apply Prod.ext
    · change -p.2 - (-p.1 - p.2) = p.1
      abel
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · change -(-p.1 - p.2) - p.1 = p.2
      abel
  measurable_toFun := measurable_snd.prodMk (measurable_fst.neg.sub measurable_snd)
  measurable_invFun := (measurable_fst.neg.sub measurable_snd).prodMk measurable_fst

private theorem integral_firstLeg (a b d : Component) (K : Shell 3 → ℂ) (f g h : Amp) :
    (∫ p, firstLeg a K f p * g p.1 b * h p.2 d) = ∫ p, spinTriple a b d K f g h p := by
  let F (p : MomentumPair) := firstLeg a K f p * g p.1 b * h p.2 d
  have hT : MeasurePreserving planeCycle (volume : Measure MomentumPair) volume :=
    plane_pair 1 2 (by decide)
  calc
    _ = ∫ p, F (planeCycle p) := (hT.integral_comp' F).symm
    _ = _ := integral_congr_ae (ae_of_all _ (spinTriple_firstLeg a b d K f g h))

/-- Contracting one spin component against the white shift gives the three
quadratic symbols with a common cutoff-independent estimate. -/
theorem spin_pair_symbols (m : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (K : Shell 3 → ℂ), Measurable K →
      (∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i)) →
      ∀ f : Amp, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
      ∀ a b d : Component, ∃ (K20 : Modes 2 × Modes 0 → ℂ) (K11 : Modes 1 × Modes 1 → ℂ)
        (K02 : Modes 0 × Modes 2 → ℂ),
        (MemLp K20 2 ((dm 2).prod (dm 0)) ∧
          MemLp (costly m K20) 2 ((dm 2).prod (dm 0)) ∧
          (∫ p, ‖costly m K20 p‖ ^ 2 ∂(dm 2).prod (dm 0)) ≤
            D * normAmp (weightAmp (labelWeight 0) f) ^ 2) ∧
        (MemLp K11 2 ((dm 1).prod (dm 1)) ∧
          MemLp (costly m K11) 2 ((dm 1).prod (dm 1)) ∧
          (∫ p, ‖costly m K11 p‖ ^ 2 ∂(dm 1).prod (dm 1)) ≤
            D * normAmp (weightAmp (labelWeight 0) f) ^ 2) ∧
        (MemLp K02 2 ((dm 0).prod (dm 2)) ∧
          MemLp (costly m K02) 2 ((dm 0).prod (dm 2)) ∧
          (∫ p, ‖costly m K02 p‖ ^ 2 ∂(dm 0).prod (dm 2)) ≤
            D * normAmp (weightAmp (labelWeight 0) f) ^ 2) ∧
        ∀ u v : realFrameSpace,
          symbol K20 (configuration u) (configuration v) =
            ((∫ p, spinTriple a b d K (frameRep (shift f)) (frameRep u) (frameRep u) p).re : ℂ) ∧
          symbol K11 (configuration u) (configuration v) =
            ((∫ p, spinTriple a b d K (frameRep (shift f)) (frameRep u) (frameRep v) p).re : ℂ) ∧
          symbol K02 (configuration u) (configuration v) =
            ((∫ p, spinTriple a b d K (frameRep (shift f)) (frameRep v) (frameRep v) p).re : ℂ) := by
  obtain ⟨D, hD, hpair⟩ := weightedPair_bound C hC
  let A : ℝ := (3 ^ (2 * m) : ℝ)^2
  refine ⟨A * D * 4, by dsimp [A]; positivity, fun n K hKm hK f hf hwf a b d => ?_⟩
  let g : Amp := frameRep (shift f)
  have hg : Amplitude g := (frameRep_real (shift f)).1
  obtain ⟨hwg, hnorm⟩ := weighted_shift_bound (labelWeight 0)
    (fun k => by simp only [labelWeight, norm_neg]) hf hwf
  have hw := hpair n K hKm hK g hg hwg a
  have hw' : MemLp (weightedPlane (firstLeg a K g)) 2 volume := by
    rw [weighted_firstLeg]
    exact hw.1
  have hbound : A * (∫ p, ‖weightedPlane (firstLeg a K g) p‖ ^ 2) ≤
      A * D * 4 * normAmp (weightAmp (labelWeight 0) f) ^ 2 := by
    have hA : 0 ≤ A := sq_nonneg _
    calc
      _ ≤ A * (D * normAmp (weightAmp (labelWeight 0) g) ^ 2) := by
        rw [weighted_firstLeg]
        exact mul_le_mul_of_nonneg_left hw.2.1 hA
      _ ≤ A * (D * (2 * normAmp (weightAmp (labelWeight 0) f)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2) hD.le) hA
      _ = _ := by ring
  obtain ⟨K20, K11, K02, h20, h11, h02, heval⟩ := pair_symbols b d m (firstLeg a K g)
    (firstLeg_memLp_of_weighted a hKm hg hw') hw' (firstLeg_support hK g a)
  refine ⟨K20, K11, K02, ⟨h20.1, h20.2.1, h20.2.2.trans hbound⟩,
    ⟨h11.1, h11.2.1, h11.2.2.trans hbound⟩, ⟨h02.1, h02.2.1, h02.2.2.trans hbound⟩,
    fun u v => ?_⟩
  have h (u v : realFrameSpace) := integral_firstLeg a b d K g (frameRep u) (frameRep v)
  simpa only [h u u, h u v, h v v] using heval u v

end QG.Boson.Removal
