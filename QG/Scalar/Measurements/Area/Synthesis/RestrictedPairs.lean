import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyData
import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyGeometry
import QG.Scalar.Measurements.Area.Exterior.Generators

/-! Normalizing the physical pairs and putting their finite probes and
legs in the single infrared subspace used by the slot construction. -/

noncomputable section

open Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.LowBlock QG.Scalar.Measurements.Area.Exterior
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

private theorem project_row_zero_of_generator (β : ℝ) (M : ℕ) (u : realFrameSpace)
    (j : ModeIndex)
    (h : ∀ l ≤ M, ⟪whiteMomentGenerator β j l, u⟫_ℝ = 0) :
    whiteRadialEquiv (whiteMomentProjection β M u) j = 0 := by
  rw [whiteMomentProjection_coordinate]
  split_ifs <;> try rfl
  change (radialMomentSpace β M).starProjection (whiteRadialEquiv u j) = 0
  apply (Submodule.starProjection_apply_eq_zero_iff (K := radialMomentSpace β M)).mpr
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  apply Submodule.span_induction (p := fun w _ => ⟪w, whiteRadialEquiv u j⟫_ℝ = 0)
    _ _ _ _ hv
  · rintro _ ⟨l, rfl⟩
    exact (whiteMomentGenerator_inner β j l u).symm.trans (h l (Nat.le_of_lt_succ l.isLt))
  · exact inner_zero_left _
  · intro v w _ _ hv hw
    rw [inner_add_left, hv, hw, add_zero]
  · intro B v _ hv
    rw [real_inner_smul_left, hv, mul_zero]

variable {c : Constants} {L : ℝ}

private theorem scaledVector_smul (shear : Shear c) (hL : 0 < L)
    (d : ℝ) (v w : realFrameSpace) :
    scaledShearVector shear hL (d • v) w = d • scaledShearVector shear hL v w := by
  exact congrArg (fun F : realFrameSpace →ₗ[ℝ] realFrameSpace => F w)
    ((slotShearVectorBilinear shear hL).map_smul d v)

private theorem scaledVector_smul_right (shear : Shear c) (hL : 0 < L)
    (d : ℝ) (v w : realFrameSpace) :
    scaledShearVector shear hL v (d • w) = d • scaledShearVector shear hL v w :=
  ((slotShearVectorBilinear shear hL) v).map_smul d w

private theorem scaledKernel_smul (shear : Shear c) (hL : 0 < L)
    (d : ℝ) (v : realFrameSpace) :
    scaledKernel shear hL (d • v) = d • scaledKernel shear hL v := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  simp only [smul_apply, smul_eq_mul, ← scaledKernel_inner, scaledVector_smul]
  exact real_inner_smul_left (scaledShearVector shear hL v u) w d

/-- Normalize both real families while preserving their exact moment
tests and the crossed bound for the projection onto their common span. -/
theorem infraredPairs_of_raw (shear : Shear c) (b : WhiteBasis) (q : ℕ) (hL : 0 < L)
    {a R X Y : ℝ} {k : ℕ} (ha : 2 ≤ a) (hR : a^100 ≤ R) (hRq : R ≤ a^q)
    (hX : 1 ≤ X) (hY : 1 ≤ Y)
    {ι ξ : Type} [Fintype ι] [Fintype ξ]
    (probes : ξ → realFrameSpace) (r s : Fin k → Bool → ι → realFrameSpace)
    (y₀ y₁ : realFrameSpace)
    (hCount : 4*(k : ℝ)*(Fintype.card ι : ℝ) + (Fintype.card ξ : ℝ) ≤ a^q)
    (hPairs : 2*(Fintype.card ι : ℝ) ≤ a^q)
    (hPrice : 2*(Fintype.card ι : ℝ)*c.hbar*X*Y ≤ Real.exp (((⌈a^8⌉₊ : ℝ)+2+1/16)*R))
    (hNorm : ∀ i f t, ‖r i f t‖ ≤ X ∧ ‖s i f t‖ ≤ Y)
    (hFixed : ∀ i f t, let A := whiteInfraredResidual (lowRadius R) ⌈a^16⌉₊
      A (r i f t) = r i f t ∧ A (s i f t) = s i f t)
    (hMarked : ∀ i f t, let K := scaledKernel shear hL (r i f t)
      let D := whiteInfraredCut (lowRadius R)
      let P := whiteMomentProjection (lowRadius R) ⌈a^16⌉₊
      (∀ u v, K (D u) (D v) = K u v) ∧ (∀ u v, K (P u) (P v) = 0) ∧
      ∀ Q : realFrameSpace →L[ℝ] realFrameSpace, ‖Q‖ ≤ 2 →
        (∀ u t, ⟪probes t, Q u⟫_ℝ = 0) →
        SquareBound b (K.bilinearComp P Q) (Real.exp (-(a^16*R))))
    (hOff : ∀ i j, i ≠ j → ∀ f g t p,
      scaledShearVector shear hL (r i f t) (r j g p) = 0 ∧
      scaledShearVector shear hL (r i f t) (s j g p) = 0)
    (hHigh : ∀ i f (j : ModeIndex), a < (j.degree : ℝ) → ∀ l ≤ ⌈a^16⌉₊,
      ∑ t, scaledShear shear hL (r i f t) (s i f t) (whiteMomentGenerator (lowRadius R) j l) = 0)
    (hMom : ∀ i f (j : ModeIndex), ∀ l ≤ ⌈a^8⌉₊,
      ∑ t, scaledShear shear hL (r i f t) (s i f t) (whiteMomentGenerator (lowRadius R) j l) =
        ⟪radialMoment a l, whiteRadialEquiv (if f then y₁ else y₀) j⟫_ℝ) :
    InfraredPairs shear b q hL a k y₀ y₁ := by
  classical
  let β := lowRadius R
  let M := ⌈a^16⌉₊
  let P := whiteMomentProjection β M
  let A := whiteInfraredResidual β M
  let V := Sum (Fin k × Bool × ι × Bool) ξ
  let carrier : V → realFrameSpace := Sum.elim
    (fun p => if p.2.2.2 then s p.1 p.2.1 p.2.2.1 else r p.1 p.2.1 p.2.2.1)
    (fun t => A (probes t))
  let E := Submodule.span ℝ (range carrier)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (finite_range carrier)
  let _ : CompleteSpace E := E.closed_of_finiteDimensional.completeSpace_coe
  let e := E.starProjection
  have hDim : (Module.finrank ℝ E : ℝ) ≤ a^q := by
    have hCard : (Fintype.card V : ℝ) = 4*(k : ℝ)*(Fintype.card ι : ℝ) + (Fintype.card ξ : ℝ) := by
      simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hRank : Module.finrank ℝ E ≤ Fintype.card V := finrank_range_le_card (R := ℝ) carrier
    have hRank' : (Module.finrank ℝ E : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hRank
    exact hRank'.trans (hCard.le.trans hCount)
  have hrMem i f t : r i f t ∈ E :=
    Submodule.subset_span ⟨Sum.inl (i, f, t, false), rfl⟩
  have hsMem i f t : s i f t ∈ E :=
    Submodule.subset_span ⟨Sum.inl (i, f, t, true), rfl⟩
  have hpMem (t : ξ) : A (probes t) ∈ E := Submodule.subset_span ⟨Sum.inr t, rfl⟩
  have hIdem (u : realFrameSpace) : A (A u) = A u := by
    change whiteInfraredCut β (A u) - P (A u) = A u
    rw [whiteInfraredCut_residual, whiteMomentProjection_residual, sub_zero]
  have hAFixed (u : realFrameSpace) (hu : u ∈ E) : A u = u := by
    refine Submodule.span_induction (p := fun u _ => A u = u) ?_ (map_zero A) ?_ ?_ hu
    · rintro _ ⟨v, rfl⟩
      cases v with
      | inl p =>
        obtain ⟨i, f, t, g⟩ := p
        cases g
        · exact (hFixed i f t).1
        · exact (hFixed i f t).2
      | inr t => exact hIdem (probes t)
    · intro v w _ _ hv hw
      rw [map_add, hv, hw]
    · intro d v _ hv
      rw [map_smul, hv]
  have hNormQ : ‖A-e‖ ≤ 2 := by
    calc
      ‖A-e‖ ≤ ‖A‖ + ‖e‖ := norm_sub_le A e
      _ ≤ 1 + 1 := add_le_add (slot_residual_norm_le β M) (slot_projection_norm_le E)
      _ = 2 := by norm_num
  have hSymm (u v : realFrameSpace) : ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (slot_residual_selfAdjoint β M)) u v
  have hOrth (u : realFrameSpace) (t : ξ) : ⟪probes t, (A-e) u⟫_ℝ = 0 := by
    have h₁ : ⟪probes t, A u⟫_ℝ = ⟪A (probes t), u⟫_ℝ := (hSymm _ _).symm
    have h₂ : ⟪probes t, e u⟫_ℝ = ⟪A (probes t), e u⟫_ℝ := by
      rw [hSymm (probes t) (e u), hAFixed _ (E.starProjection_apply_mem u)]
    rw [sub_apply, inner_sub_right, h₁, h₂, ← E.inner_starProjection_left_eq_right,
      E.starProjection_eq_self_iff.mpr (hpMem t), sub_self]
  let r' (i : Fin k) (j : Bool × ι) := X⁻¹ • r i j.1 j.2
  let s' (i : Fin k) (j : Bool × ι) := Y⁻¹ • s i j.1 j.2
  let C := c.hbar*X*Y
  let coeff (_ : Fin k) (j : Bool × ι) : ℂ :=
    if j.1 then (C : ℂ) * Complex.I else (C : ℂ)
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hC : 0 < C := mul_pos (mul_pos c.quantum hXpos) hYpos
  have hCoeffNorm (i : Fin k) (j : Bool × ι) : ‖coeff i j‖ = C := by
    rcases j with ⟨f, t⟩
    cases f <;> simp [coeff, Real.norm_of_nonneg hC.le]
  have hNewNorm : ∀ i j, r' i j ∈ E ∧ s' i j ∈ E ∧ ‖r' i j‖ ≤ 1 ∧ ‖s' i j‖ ≤ 1 := by
    intro i j
    refine ⟨E.smul_mem _ (hrMem i j.1 j.2), E.smul_mem _ (hsMem i j.1 j.2), ?_, ?_⟩
    · dsimp only [r']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hXpos.le), ← div_eq_inv_mul]
      exact (div_le_one hXpos).mpr (hNorm i j.1 j.2).1
    · dsimp only [s']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hYpos.le), ← div_eq_inv_mul]
      exact (div_le_one hYpos).mpr (hNorm i j.1 j.2).2
  have hNewMarked (i : Fin k) (j : Bool × ι) :
      let K := scaledKernel shear hL (r' i j)
      let D := whiteInfraredCut β
      (∀ u v, K (D u) (D v) = K u v) ∧ (∀ u v, K (P u) (P v) = 0) ∧
      SquareBound b (K.bilinearComp P (A-e)) (Real.exp (-(a^16*R))) := by
    dsimp only [r']
    rw [scaledKernel_smul]
    obtain ⟨hD, hPP, hQ⟩ := hMarked i j.1 j.2
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      exact congrArg (fun d : ℝ => X⁻¹ • d) (hD u v)
    · intro u v
      exact (congrArg (fun d : ℝ => X⁻¹ • d) (hPP u v)).trans (smul_zero _)
    · rw [show (X⁻¹ • scaledKernel shear hL (r i j.1 j.2)).bilinearComp P (A-e) =
          X⁻¹ • (scaledKernel shear hL (r i j.1 j.2)).bilinearComp P (A-e) by
        ext u v
        simp only [ContinuousLinearMap.bilinearComp_apply, smul_apply]]
      exact ((hQ _ hNormQ hOrth).smul X⁻¹).mono
        (mul_le_of_le_one_left (Real.exp_nonneg _)
          (by rw [abs_of_nonneg (inv_nonneg.mpr hXpos.le)]; exact inv_le_one_of_one_le₀ hX))
  let U (i : Fin k) (f : Bool) := ∑ t, scaledShearVector shear hL (r i f t) (s i f t)
  have hNormalize (i : Fin k) (j : Bool × ι) :
      (C/c.hbar) • P (scaledShearVector shear hL (r' i j) (s' i j)) =
        P (scaledShearVector shear hL (r i j.1 j.2) (s i j.1 j.2)) := by
    simp only [r', s', scaledVector_smul, scaledVector_smul_right, map_smul, smul_smul]
    rw [show C/c.hbar*(Y⁻¹*X⁻¹) = 1 by dsimp [C]; field_simp [c.quantum.ne', hXpos.ne', hYpos.ne']]
    exact one_smul _ _
  have hSynthesis (i : Fin k) (f : Bool) :
      (∑ j : Bool × ι, ((if f then Complex.im else Complex.re) (coeff i j)/c.hbar) •
        P (scaledShearVector shear hL (r' i j) (s' i j))) = P (U i f) := by
    have hRe (t : ι) : (coeff i (false, t)).re = C := by simp [coeff]
    have hIm (t : ι) : (coeff i (true, t)).im = C := by simp [coeff, Complex.mul_im]
    have hReZero (t : ι) : (coeff i (true, t)).re = 0 := by simp [coeff, Complex.mul_re]
    have hImZero (t : ι) : (coeff i (false, t)).im = 0 := by simp [coeff]
    dsimp only [U]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, map_sum]
    cases f <;> simp only [Bool.false_eq_true, ↓reduceIte, hRe, hIm, hReZero, hImZero,
      zero_div, zero_smul, sum_const_zero, add_zero, zero_add, hNormalize]
  have hTest (i : Fin k) (f : Bool) (j : ModeIndex) (l : ℕ) :
      ⟪whiteMomentGenerator β j l, U i f⟫_ℝ =
        ∑ t, scaledShear shear hL (r i f t) (s i f t) (whiteMomentGenerator β j l) := by
    dsimp only [U]
    rw [inner_sum]
    exact sum_congr rfl (fun t _ => (real_inner_comm _ _).trans (slot_shearVector_inner _ _ _ _ _))
  have hHighProj (i : Fin k) (f : Bool) (j : ModeIndex) (hj : a < (j.degree : ℝ)) :
      whiteRadialEquiv (P (U i f)) j = 0 :=
    project_row_zero_of_generator β M (U i f) j (fun l hl => (hTest i f j l).trans (hHigh i f j hj l hl))
  have hLeM : ⌈a^8⌉₊ ≤ M := Nat.ceil_le_ceil (pow_le_pow_right₀ (by linarith only [ha]) (by decide))
  have hFit (i : Fin k) (f : Bool) (j : ModeIndex) (l : ℕ) (hl : l ≤ ⌈a^8⌉₊) :
      ⟪radialMoment a l, whiteRadialEquiv (if f then y₁ else y₀) j⟫_ℝ =
        ⟪radialMoment β l, whiteRadialEquiv (P (U i f)) j⟫_ℝ := by
    rw [← hMom i f j l hl, ← hTest i f j l]
    by_cases hj : momentRow M j
    · rw [whiteMomentProjection_moment hj (hl.trans hLeM), whiteMomentGenerator_inner]
    · have hj' : a < (j.degree : ℝ) := by
        have hn : M < j.degree := lt_of_not_ge (fun hh => hj (Or.inr hh))
        have hM : a ≤ (M : ℝ) := (le_self_pow₀ (by linarith only [ha]) (by decide : (16 : ℕ) ≠ 0)).trans
          (Nat.le_ceil _)
        exact hM.trans_lt (Nat.cast_lt.mpr hn)
      rw [hHighProj i f j hj', inner_zero_right, hTest]
      exact hHigh i f j hj' l (hl.trans hLeM)
  refine ⟨R, hR, hRq, E, inferInstance, Bool × ι, inferInstance, hDim,
    by simpa only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] using hPairs,
    hAFixed, r', s', coeff, hNewNorm, hNewMarked, ?_, ?_, ?_⟩
  · intro i j hij t p
    rcases hOff i j hij t.1 p.1 t.2 p.2 with ⟨hrr, hrs⟩
    exact ⟨by simp only [r', scaledVector_smul, scaledVector_smul_right, hrr, smul_zero],
      by simp only [r', s', scaledVector_smul, scaledVector_smul_right, hrs, smul_zero]⟩
  · intro i
    simpa only [hCoeffNorm, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat, C, mul_assoc] using hPrice
  · intro z i j
    have hRe : z i Complex.re = P (U i false) := hSynthesis i false
    have hIm : z i Complex.im = P (U i true) := hSynthesis i true
    constructor
    · intro hj
      exact ⟨by rw [hRe]; exact hHighProj i false j hj, by rw [hIm]; exact hHighProj i true j hj⟩
    · intro l hl
      exact ⟨by rw [hRe]; exact hFit i false j l hl, by rw [hIm]; exact hFit i true j l hl⟩

end QG.Scalar.Measurements.Area.Synthesis
