import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbol

/-! Frozen division along the odd cubic tensor polarization. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private grazingCross_norm_sq grazingAngularPart_norm_le from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbol

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The cubic carrier symbol written in Cartesian polynomial coordinates. -/
def pilotGrazingOddSymbol (y p : Space3) (i j : Axis) : ℂ :=
  Complex.I * (((‖p‖^2*y i - ⟪y,p⟫_ℝ * p i) * grazingCross y p j +
    (‖p‖^2*y j - ⟪y,p⟫_ℝ * p j) * grazingCross y p i : ℝ) : ℂ)

private abbrev CubicEntries := Axis → Axis → ℂ

private def contract (H : CubicEntries) (v u : Space3) : ℂ :=
  ∑ i : Axis, ∑ j : Axis, (v i : ℂ) * (u j : ℂ) * H i j

private def mixed (b c : Space3) (i j : Axis) : ℂ :=
  (b i : ℂ) * (c j : ℂ) + (c i : ℂ) * (b j : ℂ)

private theorem contract_symm {H : CubicEntries} (hH : ∀ i j, H i j = H j i) (v u : Space3) :
    contract H v u = contract H u v := by
  unfold contract
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hH j i]
  ring

private theorem contract_smul (H : CubicEntries) (r : ℝ) (v u : Space3) :
    contract H (r • v) u = (r : ℂ) * contract H v u := by
  simp [contract, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem contract_mixed_sub (H : CubicEntries) (b c v u : Space3) (s : ℂ) :
    contract (fun i j => H i j - mixed b c i j * s) v u =
      contract H v u - s * ((⟪v,b⟫_ℝ : ℂ) * (⟪u,c⟫_ℝ : ℂ) +
        (⟪v,c⟫_ℝ : ℂ) * (⟪u,b⟫_ℝ : ℂ)) := by
  simp [contract, mixed, grazingInner_coords, Fin.sum_univ_three]
  ring

private theorem contract_same_sum {H : CubicEntries} (hH : ∀ i j, H i j = H j i)
    (a b : Space3) (t s : ℝ) :
    contract H (t • a + s • b) (t • a + s • b) =
      (t : ℂ)^2 * contract H a a + 2 * (t : ℂ) * (s : ℂ) * contract H a b +
      (s : ℂ)^2 * contract H b b := by
  have h := contract_symm hH b a
  simp [contract, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (t : ℂ) * (s : ℂ) * h

private theorem unit_coord_norm {u : Space3} (hu : ‖u‖ = 1) (i : Axis) : ‖(u i : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, ← hu]
  exact PiLp.norm_apply_le u i

private theorem contract_row_bound (H : CubicEntries) (p v : Space3) {δ : ℝ} (hv : ‖v‖ = 1)
    (hp : ∀ j, ‖∑ i : Axis, (p i : ℂ) * H i j‖ ≤ δ) :
    ‖contract H p v‖ ≤ 3 * δ := by
  have hEq : contract H p v = ∑ j : Axis, (v j : ℂ) * (∑ i : Axis, (p i : ℂ) * H i j) := by
    simp [contract, Fin.sum_univ_three]
    ring
  rw [hEq]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ j : Axis, δ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (unit_coord_norm hv j) (norm_nonneg _)).trans
        (by rw [one_mul]; exact hp j)
    _ = _ := by simp

private theorem frame_complete (B : OrthonormalBasis Axis ℝ Space3) (i j : Axis) :
    (∑ a : Axis, (B a i : ℂ) * (B a j : ℂ)) = if i = j then 1 else 0 := by
  let E := EuclideanSpace.basisFun Axis ℝ
  have hCoord : ∑ a : Axis, B a i * B a j = E j i := by
    have h := congrArg (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) (B.sum_repr' (E j))
    rw [map_sum] at h
    simp only [E, map_smul, EuclideanSpace.inner_basisFun_real, smul_eq_mul] at h
    change (∑ a : Axis, B a j * B a i) = E j i at h
    simpa only [mul_comm] using h
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, hCoord]
  by_cases hij : i = j <;> simp [E, hij]

private theorem trace_in_frame (B : OrthonormalBasis Axis ℝ Space3) (H : CubicEntries) :
    (∑ a : Axis, contract H (B a) (B a)) = ∑ i : Axis, H i i := by
  calc
    _ = ∑ i : Axis, ∑ j : Axis,
        (∑ a : Axis, (B a i : ℂ) * (B a j : ℂ)) * H i j := by
      simp [contract, Fin.sum_univ_three]
      ring
    _ = _ := by simp [frame_complete]

private theorem entries_in_frame (B : OrthonormalBasis Axis ℝ Space3) (H : CubicEntries) (i j : Axis) :
    H i j = ∑ a : Axis, ∑ d : Axis, (B a i : ℂ) * (B d j : ℂ) * contract H (B a) (B d) := by
  symm
  calc
    _ = ∑ u : Axis, ∑ v : Axis,
      (∑ a : Axis, (B a i : ℂ) * (B a u : ℂ)) *
        (∑ d : Axis, (B d j : ℂ) * (B d v : ℂ)) * H u v := by
      simp [contract, Fin.sum_univ_three]
      ring
    _ = _ := by simp [frame_complete]

private theorem grazing_frame (y p : Space3) (hp : 0 < ‖p‖) (hc : 0 < ‖grazingCross y p‖) :
    ∃ (B : OrthonormalBasis Axis ℝ Space3) (t s : ℝ),
      0 < s ∧ |t| ≤ ‖y‖ ∧ s ≤ ‖y‖ ∧
      p = ‖p‖ • B 0 ∧ y = t • B 0 + s • B 1 ∧
      s * ‖p‖ = ‖grazingCross y p‖ ∧
      (∀ i j, pilotGrazingOddSymbol y p i j =
        (Complex.I * (‖p‖ * ‖grazingCross y p‖^2 : ℝ)) * mixed (B 1) (B 2) i j) := by
  let a := grazingUnitRadius p
  let u := grazingAngularPart p y
  let c₀ := grazingCross y p
  let b := grazingUnitRadius u
  let c := grazingUnitRadius c₀
  let t := ⟪a,y⟫_ℝ
  let s := ‖u‖
  have hpn : p ≠ 0 := norm_pos_iff.mp hp
  have hcn : c₀ ≠ 0 := norm_pos_iff.mp hc
  have hScale : s * ‖p‖ = ‖c₀‖ := by
    have hCross : ‖c₀‖^2 = ‖p‖^2 * s^2 := by
      rw [show c₀ = grazingCross y p from rfl, grazingCross_norm_sq]
      rw [show s = ‖grazingAngularPart p y‖ from rfl, grazingAngularPart_norm_sq hpn y,
        grazingUnitRadius, real_inner_smul_left, real_inner_comm p y]
      field_simp
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, mul_comm, hCross]
  have hs : 0 < s := by
    by_contra! hn
    have hBad := mul_nonpos_of_nonpos_of_nonneg hn hp.le
    rw [hScale] at hBad
    exact hc.not_ge hBad
  have hun : u ≠ 0 := norm_pos_iff.mp hs
  have haN : ‖a‖ = 1 := grazingUnitRadius_norm hpn
  have hbN : ‖b‖ = 1 := grazingUnitRadius_norm hun
  have hcN : ‖c‖ = 1 := grazingUnitRadius_norm hcn
  have hab : ⟪a,b⟫_ℝ = 0 := by
    rw [show b = ‖u‖⁻¹ • u from rfl, real_inner_smul_right]
    rw [show ⟪a,u⟫_ℝ = 0 from grazingAngularPart_orthogonal hpn y, mul_zero]
  have hac : ⟪a,c⟫_ℝ = 0 := by
    simp [a, c, c₀, grazingUnitRadius, real_inner_smul_left, real_inner_smul_right, grazingCross_right]
  have hbc : ⟪b,c⟫_ℝ = 0 := by
    simp [b, c, c₀, u, grazingAngularPart, grazingUnitRadius, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, grazingCross_left, grazingCross_right]
  let V : Axis → Space3 := ![a,b,c]
  have hba : ⟪b,a⟫_ℝ = 0 := (real_inner_comm a b).trans hab
  have hca : ⟪c,a⟫_ℝ = 0 := (real_inner_comm a c).trans hac
  have hcb : ⟪c,b⟫_ℝ = 0 := (real_inner_comm b c).trans hbc
  have hV : Orthonormal ℝ V := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [V, haN, hbN, hcN, hab, hac, hbc, hba, hca, hcb]
  let B : OrthonormalBasis Axis ℝ Space3 := OrthonormalBasis.mk hV
    (hV.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space3, Axis])).ge
  have hBV : ⇑B = V := OrthonormalBasis.coe_mk ..
  have hA : B 0 = a := congrFun hBV 0
  have hB : B 1 = b := congrFun hBV 1
  have hC : B 2 = c := congrFun hBV 2
  have hP : p = ‖p‖ • a := (grazingUnitRadius_scale hpn).symm
  have hY : y = t • a + s • b := by
    change y = t • a + ‖u‖ • grazingUnitRadius u
    rw [grazingUnitRadius_scale hun]
    change y = t • a + (y - t • a)
    abel
  refine ⟨B, t, s, hs, ?_, grazingAngularPart_norm_le hpn y, ?_, ?_, hScale, ?_⟩
  · simpa [t, haN] using abs_real_inner_le_norm a y
  · exact hA.symm ▸ hP
  · exact hA.symm ▸ hB.symm ▸ hY
  · intro i j
    rw [hB, hC]
    have hU (i : Axis) : ‖p‖^2 * y i - ⟪y,p⟫_ℝ * p i = (‖p‖^2 * s) * b i := by
      have hUi := congrArg (fun v : Space3 => v i) (grazingUnitRadius_scale hun)
      change s * b i = u i at hUi
      have hUi' : u i = y i - (‖p‖⁻¹ * ⟪p,y⟫_ℝ) * (‖p‖⁻¹ * p i) := by
        simp [u, grazingAngularPart, grazingUnitRadius, real_inner_smul_left,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mul_assoc, hUi, hUi', real_inner_comm y p]
      field_simp
    have hC₀ (i : Axis) : grazingCross y p i = ‖c₀‖ * c i := by
      exact (congrArg (fun v : Space3 => v i) (grazingUnitRadius_scale hcn)).symm
    have hFactor : ‖p‖^2 * s * ‖c₀‖ = ‖p‖ * ‖c₀‖^2 := by
      calc
        _ = ‖p‖ * (s * ‖p‖) * ‖c₀‖ := by ring
        _ = _ := by rw [hScale]; ring
    simp only [pilotGrazingOddSymbol, hU, hC₀, mixed]
    have hBase : ∀ v q : ℝ, (‖p‖^2 * s * v) * (‖c₀‖ * q) =
        (‖p‖ * ‖c₀‖^2) * (v * q) := by
      intro v q
      calc
        _ = (‖p‖^2 * s * ‖c₀‖) * (v * q) := by ring
        _ = _ := by rw [hFactor]
    rw [hBase, hBase]
    push_cast
    ring

/-- Uniform inverse on the mixed polarization with explicit control of
the remaining tensor components by the transverse and radial defects. -/
theorem pilotGrazingPolarization {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ C ≥ (1:ℝ), ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∃ L : Axis → Axis → ℂ, (∀ i j, ‖L i j‖ ≤ C/w) ∧
    ∀ (H : Axis → Axis → ℂ) {δ : ℝ}, 0 ≤ δ →
      (∀ i j, H i j = H j i) → (∑ i : Axis, H i i) = 0 →
      (∀ j, ‖∑ i : Axis, (p i : ℂ) * H i j‖ ≤ δ) →
      ‖∑ i : Axis, ∑ j : Axis, (y i : ℂ) * (y j : ℂ) * H i j‖ ≤ δ →
      ∀ i j, ‖H i j - pilotGrazingOddSymbol y p i j *
        (∑ a : Axis, ∑ d : Axis, L a d * H a d)‖ ≤ C/w * δ := by
  let K := 4 * (1 + 18 * R^2) / α
  let C := 9 * (6 + K) + 2 / α + 1
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 / α by positivity]
  refine ⟨C, hC, ?_⟩
  intro w hw hw₁ y p hy hp hp₂ hCross
  have hpPos : 0 < ‖p‖ := (by norm_num : (0:ℝ) < 1/2).trans_le hp
  have hCrossPos : 0 < ‖grazingCross y p‖ := by
    have h := (mul_pos hα hw).trans_le hCross
    exact lt_of_le_of_ne (norm_nonneg _) (fun hz => h.ne' (by rw [← hz]; norm_num))
  obtain ⟨B, t, s, hs, ht, hsY, hP, hY, hScale, hLeading⟩ := grazing_frame y p hpPos hCrossPos
  let factor : ℂ := Complex.I * (‖p‖ * ‖grazingCross y p‖^2 : ℝ)
  have hFactorNorm : ‖factor‖ = ‖p‖ * ‖grazingCross y p‖^2 := by
    simp [factor, Complex.norm_real]
  have hFactorLower : α*w/2 ≤ ‖factor‖ := by
    rw [hFactorNorm]
    exact (mul_le_mul hp hCross (by positivity) (norm_nonneg _)).trans_eq' (by ring)
  have hFactorPos : 0 < ‖factor‖ := (by positivity : 0 < α*w/2).trans_le hFactorLower
  have hFactorNe : factor ≠ 0 := norm_pos_iff.mp hFactorPos
  let L (i j : Axis) := ((B 1 i : ℂ) * (B 2 j : ℂ)) / factor
  refine ⟨L, ?_, ?_⟩
  · intro i j
    have hC₂ : 2/α ≤ C := by dsimp [C]; linarith
    calc
      ‖L i j‖ ≤ 1 / ‖factor‖ := by
        rw [show L i j = _ from rfl, norm_div, norm_mul]
        exact div_le_div_of_nonneg_right
          ((mul_le_mul (unit_coord_norm (B.orthonormal.norm_eq_one 1) i)
            (unit_coord_norm (B.orthonormal.norm_eq_one 2) j) (norm_nonneg _) zero_le_one).trans_eq
              (by norm_num)) hFactorPos.le
      _ ≤ 1 / (α*w/2) := one_div_le_one_div_of_le (by positivity) hFactorLower
      _ = (2 / α) / w := by ring
      _ ≤ C / w := div_le_div_of_nonneg_right hC₂ hw.le
  · intro H δ hδ hSym hTrace hTrans hRad i j
    let T := contract H (B 1) (B 2)
    let Q (i j : Axis) := H i j - mixed (B 1) (B 2) i j * T
    have hL : (∑ a : Axis, ∑ d : Axis, L a d * H a d) = T / factor := by
      simp [L, T, contract, Fin.sum_univ_three, div_eq_mul_inv]
      ring
    have hQ (i j : Axis) : H i j - pilotGrazingOddSymbol y p i j *
        (∑ a : Axis, ∑ d : Axis, L a d * H a d) = Q i j := by
      rw [hL, hLeading]
      change H i j - (factor * mixed (B 1) (B 2) i j) * (T / factor) = _
      unfold Q
      field_simp
    rw [hQ]
    have hBInner (i j : Axis) : ⟪B i,B j⟫_ℝ = if i = j then (1 : ℝ) else 0 :=
      orthonormal_iff_ite.mp B.orthonormal i j
    have hQSym (i j : Axis) : Q i j = Q j i := by
      simp only [Q, hSym i j, mixed]
      ring
    have hQTrace : ∑ i : Axis, Q i i = 0 := by
      have hCrossTrace : ∑ i : Axis, (B 1 i : ℂ) * (B 2 i : ℂ) = 0 := by
        have h : ⟪B 1,B 2⟫_ℝ = 0 := by norm_num [hBInner]
        rw [grazingInner_coords] at h
        exact_mod_cast h
      calc
        _ = (∑ i : Axis, H i i) - 2 * T * (∑ i : Axis, (B 1 i : ℂ) * (B 2 i : ℂ)) := by
          simp [Q, mixed, Fin.sum_univ_three]
          ring
        _ = _ := by rw [hTrace, hCrossTrace, mul_zero, sub_zero]
    have hRadC : ⟪y,B 2⟫_ℝ = 0 := by
      rw [hY, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      norm_num [hBInner]
    have hQRad : ‖contract Q y y‖ ≤ δ := by
      rw [show contract Q y y = contract H y y by
        simp [Q, contract_mixed_sub, hRadC]]
      exact hRad
    let U (a d : Axis) := contract Q (B a) (B d)
    have hRow (d : Axis) : ‖U 0 d‖ ≤ 6 * δ := by
      have hEq : U 0 d = contract H (B 0) (B d) := by
        norm_num [U, Q, contract_mixed_sub, hBInner]
      have hRowP := contract_row_bound H p (B d) (B.orthonormal.norm_eq_one d) hTrans
      rw [hP, contract_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hRowP
      rw [hEq]
      linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (contract H (B 0) (B d)))]
    have hUSym (a d : Axis) : U a d = U d a := contract_symm hQSym _ _
    have hMixedZero : U 1 2 = 0 := by
      norm_num [U, Q, contract_mixed_sub, hBInner, T]
    have hDiagonal : U 2 2 = - U 0 0 - U 1 1 := by
      have h := trace_in_frame B Q
      rw [hQTrace, Fin.sum_univ_three] at h
      change U 0 0 + U 1 1 + U 2 2 = 0 at h
      linear_combination h
    have hRadExpand : contract Q y y =
        (t : ℂ)^2 * U 0 0 + 2 * (t : ℂ) * (s : ℂ) * U 0 1 + (s : ℂ)^2 * U 1 1 := by
      rw [hY]
      exact contract_same_sum hQSym _ _ _ _
    have hSLower : α*w/4 ≤ s^2 := by
      have heq : ‖grazingCross y p‖^2 = s^2 * ‖p‖^2 := by rw [← hScale, mul_pow]
      have hpSq := pow_le_pow_left₀ (norm_nonneg p) hp₂ 2
      have hMul := mul_le_mul_of_nonneg_left hpSq (sq_nonneg s)
      rw [heq] at hCross
      linarith
    have hMiddle : ‖U 1 1‖ ≤ K / w * δ := by
      have htR : ‖(t : ℂ)‖ ≤ R := (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht.trans hy)
      have hsR : ‖(s : ℂ)‖ ≤ R := by
        simpa [Complex.norm_real, Real.norm_of_nonneg hs.le] using hsY.trans hy
      have h₁ : ‖(t : ℂ)^2 * U 0 0‖ ≤ R^2 * (6 * δ) := by
        rw [norm_mul, norm_pow]
        gcongr
        exact hRow 0
      have h₂ : ‖2 * (t : ℂ) * (s : ℂ) * U 0 1‖ ≤ 2 * R * R * (6 * δ) := by
        simp only [norm_mul, Complex.norm_two]
        gcongr
        exact hRow 1
      have hE : (s : ℂ)^2 * U 1 1 =
          contract Q y y - ((t : ℂ)^2 * U 0 0 + 2 * (t : ℂ) * (s : ℂ) * U 0 1) := by
        rw [hRadExpand]
        ring
      have hTotal : s^2 * ‖U 1 1‖ ≤ (1 + 18 * R^2) * δ := by
        calc
          _ = ‖(s : ℂ)^2 * U 1 1‖ := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
          _ ≤ δ + (R^2 * (6 * δ) + 2 * R * R * (6 * δ)) := by
            rw [hE]
            exact (norm_sub_le _ _).trans (add_le_add hQRad ((norm_add_le _ _).trans (add_le_add h₁ h₂)))
          _ = _ := by ring
      have hTotal' := (mul_le_mul_of_nonneg_right hSLower (norm_nonneg (U 1 1))).trans hTotal
      have hScalePos : 0 < α*w/4 := by positivity
      calc
        ‖U 1 1‖ ≤ ((1 + 18 * R^2) * δ) / (α*w/4) := (le_div_iff₀ hScalePos).mpr
          (by simpa only [mul_comm] using hTotal')
        _ = _ := by dsimp [K]; ring
    have hSmall : 6 * δ ≤ (6 + K) / w * δ :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hK).trans
        (le_div_self (by positivity) hw hw₁)) hδ
    have hU (a d : Axis) : ‖U a d‖ ≤ (6 + K) / w * δ := by
      fin_cases a <;> fin_cases d
      · exact (hRow 0).trans hSmall
      · exact (hRow 1).trans hSmall
      · exact (hRow 2).trans hSmall
      · exact (hUSym 1 0).symm ▸ (hRow 1).trans hSmall
      · exact hMiddle.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hw.le) hδ)
      · change ‖U 1 2‖ ≤ _
        rw [hMixedZero, norm_zero]
        positivity
      · exact (hUSym 2 0).symm ▸ (hRow 2).trans hSmall
      · change ‖U 2 1‖ ≤ _
        rw [hUSym 2 1, hMixedZero, norm_zero]
        positivity
      · change ‖U 2 2‖ ≤ _
        calc
          _ ≤ ‖U 0 0‖ + ‖U 1 1‖ := by rw [hDiagonal]; simpa using norm_sub_le (-U 0 0) (U 1 1)
          _ ≤ 6 * δ + K / w * δ := add_le_add (hRow 0) hMiddle
          _ ≤ 6 / w * δ + K / w * δ := add_le_add
            (mul_le_mul_of_nonneg_right (le_div_self (by norm_num : (0:ℝ) ≤ 6) hw hw₁) hδ) le_rfl
          _ = _ := by ring
    rw [entries_in_frame B Q i j]
    change ‖∑ a : Axis, ∑ d : Axis, (B a i : ℂ) * (B d j : ℂ) * U a d‖ ≤ _
    calc
      _ ≤ ∑ a : Axis, ∑ d : Axis, ((6 + K) / w * δ) := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [norm_mul, norm_mul]
        have hProd : ‖(B a i : ℂ)‖ * ‖(B d j : ℂ)‖ ≤ 1 := by
          have h := mul_le_mul (unit_coord_norm (B.orthonormal.norm_eq_one a) i)
            (unit_coord_norm (B.orthonormal.norm_eq_one d) j) (norm_nonneg _) zero_le_one
          simpa only [one_mul] using h
        exact (mul_le_mul_of_nonneg_right hProd (norm_nonneg _)).trans (by rw [one_mul]; exact hU a d)
      _ = (9 * (6 + K)) / w * δ := by
        simp
        ring
      _ ≤ C / w * δ := by
        apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right _ hw.le) hδ
        dsimp [C]
        linarith [show 0 ≤ 2/α by positivity]

end QG.Scalar.Measurements.Stations
