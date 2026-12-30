import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenFixedScaleTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! Identify the mixed analytic price with the literal undivided mass,
principal, and quadratic Fourier coefficients by their physical readouts. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private analyticAt_reducedUndividedCoefficientTailValue reducedUndividedCoefficientTailValue_zero from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
open private carrierRootMode_two_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private theorem affineFrozen_analytic_split {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : (ι → ℝ) → ℝ} (hg : AnalyticAt ℝ g 0) (hg₀ : g 0 = 0) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧ ∀ m : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (ε : ℝ) (f a : ι → ModeDensity) {h A D : ℝ≥0∞},
      h ≤ δ → 1 ≤ A → A < ∞ → D < ∞ →
      (∀ i l, Measurable (f i l)) → (∀ i l, Measurable (a i l)) →
      (∀ i, modeSourceNorm 0 1 (f i) ≤ h) → (∀ i, modeSourceNorm 0 1 (a i) ≤ h) →
      (∀ i, affineFrozenNorm ε m (a i) ≤ A*h) →
      (∀ i, carrierRescaledNorm ε m (f i - a i) ≤ D) →
      ∃ F Z : ModeDensity, (∀ l, Measurable (F l)) ∧ (∀ l, Measurable (Z l)) ∧
        modeSourceNorm 0 1 F < ∞ ∧ modeSourceNorm 0 1 Z < ∞ ∧
        affineFrozenNorm ε m Z ≤ K*(A*h) ∧
        carrierRescaledNorm ε m (F-Z) ≤ K*(A*D) ∧
        (∀ Q t x (z : ι → ℝ),
          (∀ i, evalMode Q (f i) t x = (z i : ℂ)) → evalMode Q F t x = (g z : ℂ)) ∧
        (∀ Q t x (z : ι → ℝ),
          (∀ i, evalMode Q (a i) t x = (z i : ℂ)) → evalMode Q Z t x = (g z : ℂ)) := by
  classical
  obtain ⟨p,R,hp⟩ := hg
  obtain ⟨r,hr₀,hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : 0 < r := by exact_mod_cast hr₀
  have hrp := hrR.trans_le hp.r_le
  let N : ℝ≥0∞ := Fintype.card ι
  let L := ‖(auxFourierNormalization : ℂ)‖ₑ
  let B := 12*L*N
  have hB : B ≠ ∞ := by dsimp [B,L,N]; finiteness
  let d : ℝ := (r : ℝ) / (B.toReal + 1)
  have hd : 0 < d := div_pos (by exact_mod_cast hr) (by positivity)
  have hfitD : B * ENNReal.ofReal d ≤ (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    calc
      B.toReal * d ≤ (B.toReal + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = r := by dsimp [d]; field_simp
  refine ⟨ENNReal.ofReal d,ENNReal.ofReal_pos.mpr hd,ENNReal.ofReal_lt_top,?_⟩
  intro m
  obtain ⟨K,hK,hTaylor⟩ := exists_affineFrozen_fixed_scale_Taylor m p hr hrp
  refine ⟨K,hK,?_⟩
  intro ε f a h A D hh hA hAfin hD hf ha hF hZ hHigh hDiff
  have hhfin := hh.trans_lt ENNReal.ofReal_lt_top
  have hfit : 12*L*(N*h) ≤ (r : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul_right hh B).trans hfitD
  have hN : 1 ≤ N := by
    change (1 : ℝ≥0∞) ≤ (Fintype.card ι : ℕ)
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hLowFit : L*(N*h) ≤ (r : ℝ≥0∞) :=
    (mul_le_mul' (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 12)) le_rfl).trans hfit
  have hLh : L*h ≤ (r : ℝ≥0∞) :=
    (mul_le_mul' le_rfl (le_mul_of_one_le_left' hN)).trans hLowFit
  have hSeries {b : ι → ModeDensity} (hb : ∀ i l, Measurable (b i l))
      (hLow : ∀ i, modeSourceNorm 0 1 (b i) ≤ h) :
      modeSourceNorm 0 1 (modeTaylorSeries (coordinateTaylorCoefficient p) b) < ∞ ∧
      ∀ (Q t : ℝ) (x : Space3) (z : ι → ℝ),
        (∀ i, evalMode Q (b i) t x = (z i : ℂ)) →
        evalMode Q (modeTaylorSeries (coordinateTaylorCoefficient p) b) t x = (g z : ℂ) := by
    have hMajor := coordinateTaylorMajorant_lt_top 0 p hLow hhfin
      (by simpa only [pow_zero,ENNReal.ofReal_one,mul_one,L,N] using hLowFit) hr hrp
    refine ⟨(modeTaylorSeries_L1 0 _ hb).trans_lt hMajor,?_⟩
    intro Q t x z hz
    have hz' (i : ι) : ‖z i‖ ≤ (r : ℝ) := by
      apply ENNReal.ofReal_le_coe.mp
      rw [← Complex.norm_real,ofReal_norm,← hz i]
      exact (evalMode_enorm_le (s := 0) Q t x (fun l => (hb i l).aestronglyMeasurable)).trans
        ((mul_le_mul_right (hLow i) _).trans hLh)
    have hzBall : z ∈ eball (0 : ι → ℝ) R := by
      rw [mem_eball_zero_iff]
      exact (ENNReal.coe_le_coe.mpr ((pi_norm_le_iff_of_nonneg r.coe_nonneg).mpr hz')).trans_lt hrR
    simpa only [hg₀,Complex.ofReal_zero,zero_add] using
      (evalMode_formalTaylor 0 hp hzBall Q t x hb (fun i => (hLow i).trans_lt hhfin) hz hMajor)
  obtain ⟨hFfin,hFread⟩ := hSeries hf hF
  obtain ⟨hZfin,hZread⟩ := hSeries ha hZ
  obtain ⟨hZH,hΔH⟩ := hTaylor ε hhfin hA hAfin hD hf ha hF hZ hHigh hDiff hfit
  exact ⟨_,_,modeTaylorSeries_measurable _ hf,modeTaylorSeries_measurable _ ha,
    hFfin,hZfin,hZH,hΔH,hFread,hZread⟩

private theorem affineFrozenNorm_cylinderL1 (ε : ℝ) (m : ℕ) (b : CylinderL1) :
    affineFrozenNorm ε m (fun l ξ => b (l,ξ)) = eLpNorm (carrierRootMode ε (2*m) b) 1
      phaseFrequencyMeasure := by
  rw [carrierRootMode_two_mul]

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3000000 in
/-- The literal coefficients have a high frozen L¹ price and a high
developed L² price on one radius for all orders. -/
theorem exists_cylinderUndividedCoefficient_affine_fixed_scale {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧ ∀ m : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (s : ℕ) (ε : ℝ) (a z : ReducedComponent → HarmonicLp 1) {h A D : ℝ≥0∞},
      h ≤ δ → 1 ≤ A → A < ∞ → D < ∞ →
      (∀ i, modeSourceNorm 0 1 (sourceDensity s (z i)) ≤ h) →
      (∀ i, modeSourceNorm 0 1 (sourceDensity s (a i)) ≤ h) →
      (∀ i, affineFrozenNorm ε m (sourceDensity s (a i)) ≤ A*h) →
      (∀ i, carrierRescaledNorm ε m (sourceDensity s (z i)-sourceDensity s (a i)) ≤ D) →
      (∀ b : Bool, let u := if b then z else a
        P.Fits s u ∧ M.Fits s u ∧
        ∀ θ x, ∃ v : ReducedComponent → ℝ,
          (∀ j, evalMode 0 (sourceDensity s (u j)) θ x = (v j : ℂ)) ∧
          (∀ i, v ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) ∧
          v ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
      ∀ k,
        let C := cylinderUndividedCoefficient P M s z k
        let C₀ := cylinderUndividedCoefficient P M s a k
        eLpNorm (carrierRootMode ε (2*m) C₀) 1 phaseFrequencyMeasure ≤ K*(A*h) ∧
        eLpNorm (carrierRootMode ε (2*m) (⇑(C-C₀))) 2 phaseFrequencyMeasure ≤ K*(A*D) := by
  classical
  let g (k : Option ReducedCoefficient) (u : ReducedComponent → ℝ) :=
    auxFourierNormalization * reducedUndividedCoefficientTailValue c k u
  have hg (k : Option ReducedCoefficient) : AnalyticAt ℝ (g k) 0 :=
    analyticAt_const.fun_mul (analyticAt_reducedUndividedCoefficientTailValue c k)
  have hg₀ (k : Option ReducedCoefficient) : g k 0 = 0 := by
    simp [g,reducedUndividedCoefficientTailValue_zero]
  choose δ hδ hδfin hSplit using fun k => affineFrozen_analytic_split (hg k) (hg₀ k)
  let δ₀ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ₀k (k) : δ₀ ≤ δ k := Finset.inf'_le δ (Finset.mem_univ k)
  have hδ₀ : 0 < δ₀ := by
    unfold δ₀
    rw [Finset.lt_inf'_iff]
    exact fun k _ => hδ k
  refine ⟨δ₀,hδ₀,(hδ₀k none).trans_lt (hδfin none),?_⟩
  intro m
  choose K hK hPrice using fun k => hSplit k m
  let K₀ := ∑ k, K k
  have hK₀ (k) : K k ≤ K₀ := Finset.single_le_sum (f := K) (fun _ _ => bot_le) (Finset.mem_univ k)
  refine ⟨K₀,ENNReal.sum_lt_top.mpr (fun k _ => hK k),?_⟩
  intro s ε a z h A D hh hA hAfin hD hz ha hHigh hDiff hChart k C C₀
  let a' (i : ReducedComponent) := sourceDensity s (a i)
  let z' (i : ReducedComponent) := sourceDensity s (z i)
  obtain ⟨F,Z,hF,hZ,hFfin,hZfin,hZH,hΔH,hFread,hZread⟩ :=
    hPrice k ε z' a' (hh.trans (hδ₀k k)) hA hAfin hD
      (fun i => sourceDensity_measurable s (z i)) (fun i => sourceDensity_measurable s (a i))
      hz ha hHigh hDiff
  have hRead (b : Bool) : let u := if b then z else a
      ∀ θ x, ∃ v : ReducedComponent → ℝ,
        (∀ j, evalMode 0 (sourceDensity s (u j)) θ x = (v j : ℂ)) ∧
        evalMode 0 (fun l ξ => cylinderUndividedCoefficient P M s u k (l,ξ)) θ x = (g k v : ℂ) := by
    dsimp only
    intro θ x
    obtain ⟨hP,hM,hChart⟩ := hChart b
    obtain ⟨v,hv,hvP,hvM⟩ := hChart θ x
    exact ⟨v,hv,evalMode_cylinderUndividedCoefficient P M s 0 θ x hP hM v hv hvP hvM k⟩
  have hAE (u : CylinderL1) (f : ModeDensity) (hf : ∀ l, Measurable (f l))
      (hfin : modeSourceNorm 0 1 f < ∞)
      (hread : ∀ θ x, evalMode 0 (fun l ξ => u (l,ξ)) θ x = evalMode 0 f θ x) :
      (⇑u) =ᵐ[phaseFrequencyMeasure] fun p => f p.1 p.2 := by
    have hmeas (l : ℤ) : Measurable (fun ξ => u (l,ξ)) :=
      (Lp.stronglyMeasurable u).measurable.comp (measurable_const.prodMk measurable_id)
    have hU : modeSourceNorm 0 1 (fun l ξ => u (l,ξ)) < ∞ := by
      rw [← eLpNorm_cylinderMode_L1_eq _ hmeas]
      simpa only [Prod.eta] using (Lp.memLp u).eLpNorm_lt_top
    have he := evalMode_injective_ae 0 hmeas hf hU hfin hread
    simpa only [Prod.eta] using cylinder_ae_of_mode hmeas hf he
  have hFae : ⇑C =ᵐ[phaseFrequencyMeasure] fun p => F p.1 p.2 := by
    apply hAE C F hF hFfin
    intro θ x
    obtain ⟨v,hv,he⟩ := hRead true θ x
    exact he.trans ((hFread 0 θ x v hv).symm)
  have hZae : ⇑C₀ =ᵐ[phaseFrequencyMeasure] fun p => Z p.1 p.2 := by
    apply hAE C₀ Z hZ hZfin
    intro θ x
    obtain ⟨v,hv,he⟩ := hRead false θ x
    exact he.trans ((hZread 0 θ x v hv).symm)
  constructor
  · rw [← affineFrozenNorm_cylinderL1]
    exact (eLpNorm_congr_ae (hZae.mono fun p hp => by simp only [cylinderRescaledMode,hp])).le.trans
      (hZH.trans (mul_le_mul' (hK₀ k) le_rfl))
  · rw [carrierRootMode_two_mul]
    have he : cylinderRescaledMode ε m (fun l ξ => (C-C₀) (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε m (F-Z) := by
      filter_upwards [Lp.coeFn_sub C C₀,hFae,hZae] with p hp hF hZ
      simp only [cylinderRescaledMode,Prod.eta,hp,Pi.sub_apply,hF,hZ]
    exact (eLpNorm_congr_ae he).le.trans (hΔH.trans (mul_le_mul' (hK₀ k) le_rfl))

end QG.Scalar.Geometry.AuxiliaryPrice
