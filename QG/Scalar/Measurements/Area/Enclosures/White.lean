import QG.Scalar.Measurements.Area.Enclosures.Column
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.DyadicWhiteBasis
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Spectral QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Physical

open private whiteVal whiteVal_zero from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph
open private whiteCut whiteCut_real whiteCut_pair whiteCut_supported whiteSupport_linear
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
open private configuration_point_zero_iff from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalWhite
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

variable {c : Constants}

def shearRadius (a : Shear c) : ℝ := (2 : ℝ) ^ (2 - (a.cut.first : ℤ))

theorem shearRadius_pos (a : Shear c) : 0 < shearRadius a := by unfold shearRadius; positivity

theorem shearRadius_eq (a : Shear c) : shearRadius a = 4 / (2 : ℝ) ^ a.cut.first := by
  rw [shearRadius, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  norm_num

private theorem cutoff_lt_shearRadius (a : Shear c) :
    2 / (2 : ℝ) ^ a.cut.first < shearRadius a := by
  rw [shearRadius_eq]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

private theorem shear_vanish_middle (a : Shear c) (u v w : realFrameSpace)
    (hv : ∀ᵐ k ∂volume, ‖k‖ < shearRadius a → frameRep v k = 0) :
    a.A u v w = 0 := by
  rw [a.eval]
  have hz (i : Spins 3) :
      (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => a.K k i)
        (frameRep u) (frameRep v) (frameRep w) p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(plane_leg_quasiMeasurePreserving (1 : Fin 3)).ae hv] with p hp
    change ‖p.2‖ < shearRadius a → frameRep v p.2 = 0 at hp
    by_cases h : ‖p.2‖ < shearRadius a
    · simp [spinTriple, hp h]
    · have hOut : ¬‖p.2‖ ≤ 2 / (2 : ℝ) ^ a.cut.first :=
        not_le_of_gt ((cutoff_lt_shearRadius a).trans_le (le_of_not_gt h))
      have hBound := a.bound (planeTriple p) i 1
      change ‖a.K (planeTriple p) i‖ ≤ a.C * shellMajorant a.cut.first p.2 at hBound
      simp only [shellMajorant, hOut, ↓reduceIte, mul_zero] at hBound
      have hZero := norm_le_zero_iff.mp hBound
      simp [spinTriple, hZero]
  simp [hz]

private theorem wick_vanish_leg (a : Shear c) (d v : realFrameSpace)
    (hv : ∀ᵐ k ∂volume, ‖k‖ < shearRadius a → frameRep v k = 0) :
    (∀ w, (a.form d).B v w = 0) ∧ (a.form d).L v = 0 := by
  refine ⟨fun w => ?_, ?_⟩
  · rw [a.form_B, shear_vanish_middle a d v w hv, mul_zero]
  · rw [a.form_L, a.swap₂ d d v, shear_vanish_middle a d v d hv, mul_zero]

set_option maxHeartbeats 1200000 in
/-- The three coefficients of the Wick phase only see the bounded white
momentum cut of their incident translation. -/
theorem exists_support_form_eq (a : Shear c) (d : realFrameSpace) :
    ∃ d₀ : realFrameSpace, a.form d = a.form d₀ ∧
      ∀ᵐ k ∂volume, shearRadius a < ‖k‖ → frameRep d₀ k = 0 := by
  let D := {k : Space3 | ‖k‖ ≤ shearRadius a}
  have hD : MeasurableSet D := measurableSet_le continuous_norm.measurable measurable_const
  have hEven (k : Space3) : -k ∈ D ↔ k ∈ D := by simp [D]
  let d₀ := whiteCut D hD hEven d
  refine ⟨d₀, ?_, ?_⟩
  · have hRep : frameRep d₀ =ᵐ[volume] D.indicator (frameRep d) :=
      realFrameOfAmp_rep _ (whiteCut_real D hD hEven d)
    have hDiff : ∀ᵐ k ∂volume, ‖k‖ < shearRadius a → frameRep (d - d₀) k = 0 := by
      filter_upwards [hRep, frameRep_sub d d₀] with k hCut hSub hk
      change frameRep ((d - d₀ : realFrameSpace) : RealFrameAmbient) k = 0
      rw [hSub, Pi.sub_apply, hCut, indicator_of_mem (show k ∈ D from hk.le), sub_self]
    have hFirst (u v : realFrameSpace) : a.A d u v = a.A d₀ u v := by
      have h := shear_vanish_middle a u (d - d₀) v hDiff
      rw [a.swap₁] at h
      simp only [map_sub, sub_apply] at h
      exact sub_eq_zero.mp h
    have hSecond (u v : realFrameSpace) : a.A u d v = a.A u d₀ v := by
      exact (a.swap₁ u d v).trans ((hFirst u v).trans (a.swap₁ d₀ u v))
    have hThird (u v : realFrameSpace) : a.A u v d = a.A u v d₀ := by
      exact (a.swap₂ u v d).trans ((hSecond u v).trans (a.swap₂ u d₀ v))
    have hB : (a.form d).B = (a.form d₀).B := by
      ext u v
      rw [a.form_B, a.form_B, hFirst]
    have hL : (a.form d).L = (a.form d₀).L := by
      ext u
      rw [a.form_L, a.form_L, hFirst, hSecond]
    have hr : (a.form d).r = (a.form d₀).r := by
      rw [a.form_r, a.form_r, hFirst, hSecond, hThird]
    generalize a.form d = P at hB hL hr ⊢
    generalize a.form d₀ = Q at hB hL hr ⊢
    cases P
    cases Q
    rw [WickForm.mk.injEq]
    exact ⟨hB, hL, hr⟩
  · filter_upwards [whiteCut_supported D hD hEven d] with k hk hgt
    exact congrArg WithLp.ofLp (hk (not_le_of_gt hgt))

private theorem wick_commutes_of_split_basis {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    (P : WickForm) (keep : ℕ → Prop) [DecidablePred keep]
    (hB : ∀ i, ¬keep i → ∀ y, P.B (b i) y = 0)
    (hLin : ∀ i, ¬keep i → P.L (b i) = 0)
    (T : Op H) (ht : ∀ n (x : Fin n → ℝ) v,
      T (S.M (assemble b fun i => if keep i.val then x i else 0) v) =
        S.M (assemble b fun i => if keep i.val then x i else 0) (T v))
    (t : ℝ) (v : H.E) : T (P.action S b t v) = P.action S b t (T v) := by
  refine tendsto_nhds_unique (((T.continuous.tendsto _).comp (P.tendsto S b t v)).congr ?_)
    (P.tendsto S b t (T v))
  intro n
  let cut (x : Fin n → ℝ) (i : Fin n) := if keep i.val then x i else 0
  have hm : Measurable cut := by
    apply Measurable.of_eval
    intro i
    by_cases hi : keep i.val
    · simpa [cut, hi] using measurable_pi_apply i
    · simp [cut, hi]
  have hPoly (x : Fin n → ℝ) : P.poly b n (cut x) = P.poly b n x := by
    simp only [WickForm.poly_eq, WickForm.bilinear_assemble, WickForm.linear_assemble, wickLinear]
    have hLinear : ∑ i : Fin n, P.linear b i.val * cut x i = ∑ i : Fin n, P.linear b i.val * x i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : keep i.val
      · simp [cut, hi]
      · simp [cut, hi, WickForm.linear, hLin _ hi]
    have hQuad : ∑ i : Fin n, ∑ j : Fin n, P.matrix b i.val j.val * (cut x i * cut x j) =
        ∑ i : Fin n, ∑ j : Fin n, P.matrix b i.val j.val * (x i * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : keep i.val
      · by_cases hj : keep j.val
        · simp [cut, hi, hj]
        · simp [cut, hi, hj, WickForm.matrix, P.symm (b i.val) (b j.val), hB _ hj]
      · simp [cut, hi, WickForm.matrix, hB _ hi]
    rw [hLinear, hQuad]
  let J := (marginal (S.joint b n) hm).spectral
  have hChar (x : Fin n → ℝ) : gaussChar x ∘ cut = gaussChar (cut x) := by
    funext y
    simp only [Function.comp_apply, gaussChar]
    congr 2
    have hSum : ∑ i, x i * cut y i = ∑ i, cut x i * y i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : keep i.val <;> simp [cut, hi]
    exact congrArg Complex.ofReal hSum
  have hComm := character_intertwine J J T (fun x v => by
    simpa only [J, marginalBounded _ hm (gaussBB x), hChar, S.joint_M, cut] using ht n x v) (bb_comp (waveBB t) (P.measurable b n)) v
  have he : (Recognition.wave t ∘ P.poly b n) ∘ cut = Recognition.wave t ∘ P.poly b n := by
    funext x
    simp only [Function.comp_apply, hPoly x]
  simpa only [J, marginalBounded _ hm (bb_comp (waveBB t) (P.measurable b n)), he,
    WickForm.step, S.cylinder_apply, Function.comp_apply] using hComm

theorem shearDrift_support (a : Shear c) (d : realFrameSpace) (t : ℝ) :
    ∀ᵐ k ∂volume, shearRadius a < ‖k‖ → frameRep ((a.form d).drift t) k = 0 := by
  let u := riesz (a.form d).L
  let D := {k : Space3 | shearRadius a ≤ ‖k‖}
  have hD : MeasurableSet D := measurableSet_le measurable_const continuous_norm.measurable
  have hEven (k : Space3) : -k ∈ D ↔ k ∈ D := by simp [D]
  let v := whiteCut D hD hEven u
  have hv : ∀ᵐ k ∂volume, ‖k‖ < shearRadius a → frameRep v k = 0 := by
    filter_upwards [whiteCut_supported D hD hEven u] with k hk hlt
    exact congrArg WithLp.ofLp (hk (not_le_of_gt hlt))
  have hZero : v = 0 := by
    have hV := (wick_vanish_leg a d v hv).2
    have he : ⟪v, v⟫_ℝ = 0 := by
      rw [show ⟪v, v⟫_ℝ = ⟪v, u⟫_ℝ from whiteCut_pair hD hEven
        (whiteCut_supported D hD hEven u) u, real_inner_comm]
      exact (riesz_apply _ v).trans hV
    exact inner_self_eq_zero.mp he
  have hRep : frameRep v =ᵐ[volume] D.indicator (frameRep u) :=
    realFrameOfAmp_rep _ (whiteCut_real D hD hEven u)
  have hRepZero : frameRep v =ᵐ[volume] 0 := by rw [hZero]; exact realFrame_rep_zero
  filter_upwards [hRep, hRepZero, frameRep_real_smul (-t) u] with k hk hz hd hgt
  rw [indicator_of_mem (show k ∈ D from hgt.le), hz, Pi.zero_apply] at hk
  change frameRep (((-t) • u : realFrameSpace) : RealFrameAmbient) k = 0
  rw [hd, Pi.smul_apply, ← hk, smul_zero]

/-- The literal Wick phase commutes with every operator commuting with all
white configurations at the stated, finite momentum radius. -/
theorem shearTwist_commutes_of_white {H : Hilbert} (a : Shear c) (S : Sectors H) (b : WhiteBasis)
    (d : realFrameSpace) (T : Op H)
    (ht : ∀ u : realFrameSpace, (∀ᵐ k ∂volume, shearRadius a < ‖k‖ → frameRep u k = 0) →
      ∀ v, T (S.M u v) = S.M u (T v)) (t : ℝ) (v : H.E) :
    T ((a.form d).action S b t v) = (a.form d).action S b t (T v) := by
  obtain ⟨b', band, hBand⟩ := exists_dyadicWhiteBasis
  rw [(a.form d).action_independent S b b', (a.form d).action_independent S b b']
  let keep (i : ℕ) := band i < 2 - (a.cut.first : ℤ)
  have hVanish (i : ℕ) (hi : ¬keep i) :
      (∀ u, (a.form d).B (b' i) u = 0) ∧ (a.form d).L (b' i) = 0 := by
    apply wick_vanish_leg
    filter_upwards [hBand i] with k hk hSmall
    apply congrArg WithLp.ofLp
    apply hk
    intro hkBand
    have hl : (2 : ℝ) ^ (2 - (a.cut.first : ℤ)) ≤ (2 : ℝ) ^ band i :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hi)
    exact (not_le_of_gt hSmall) (hl.trans hkBand.1)
  apply wick_commutes_of_split_basis S b' (a.form d) keep
    (fun i hi => (hVanish i hi).1) (fun i hi => (hVanish i hi).2) T _ t v
  intro n x r
  apply ht
  let D := {k : Space3 | ‖k‖ ≤ shearRadius a}
  have hSupport : assemble b' (fun i : Fin n => if keep i.val then x i else 0) ∈
      whiteSupport_linear D := by
    rw [Boson.assemble]
    apply (whiteSupport_linear D).sum_mem
    intro i _
    by_cases hi : keep i.val
    · rw [ite_eq_left hi]
      apply (whiteSupport_linear D).smul_mem
      filter_upwards [hBand i.val] with k hk hOutside
      apply hk
      intro hs
      have hHi : (2 : ℝ) ^ (band i.val + 1) ≤ shearRadius a :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [keep] at hi; omega)
      exact hOutside (hs.2.le.trans hHi)
    · rw [ite_eq_right hi, zero_smul]
      exact (whiteSupport_linear D).zero_mem
  change WhiteSupported D _ at hSupport
  filter_upwards [hSupport] with k hk hgt
  exact congrArg WithLp.ofLp (hk (not_le_of_gt hgt))

end QG.Scalar.Measurements.Area.Physical
