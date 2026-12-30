import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyPartition
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffAssembly
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowEnergy
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Banded operators with a homogeneous diagonal first commutator:
relative operator bounds at all positive integer orders. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Recognition

private theorem projection_mul_of_subset {H : Hilbert} (E : Spectrum H)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    E.P t * E.P s = E.P s := by
  rw [← E.inter t s ht hs, inter_eq_right.mpr hst]

private theorem event_commutes_cut {H : Hilbert} (E : Spectrum H)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (E.P s) (E.bounded f) := by
  change E.P s * E.bounded f = E.bounded f * E.P s
  ext v : 1
  exact wickVertexDyadic_event_multiplier E hs hf v

private theorem norm_le_of_abs_diagonal {H : Hilbert} (T : Op H)
    (hT : IsSelfAdjoint T) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : H.E, ‖⟪v,T v⟫_ℂ‖ ≤ C * ‖v‖^2) : ‖T‖ ≤ C := by
  rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
  refine ciSup_le fun v => ?_
  by_cases hv : v = 0
  · simpa [hv] using hC
  · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_div, abs_sq, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_inner_symm]; exact h v)

private theorem norm_le_of_inner_bound {H : Hilbert} {v : H.E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : H.E, ‖⟪u,v⟫_ℂ‖ ≤ C * ‖u‖) : ‖v‖ ≤ C := by
  by_cases hv : v = 0
  · simpa [hv] using hC
  · have hv' := h v
    rw [inner_self_eq_norm_sq_to_K, norm_pow] at hv'
    change ‖((‖v‖ : ℝ) : ℂ)‖^2 ≤ C * ‖v‖ at hv'
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two] at hv'
    exact le_of_mul_le_mul_right hv' (norm_pos_iff.mpr hv)

private theorem rowEnergySymbol_real (N : ℕ) : star (responseCalibrationRowEnergySymbol N) =
    responseCalibrationRowEnergySymbol N := by
  ext e
  by_cases he : e ∈ Icc 0 (N : ℝ) <;> simp [responseCalibrationRowEnergySymbol, he]

theorem responseCalibration_rowEnergy_selfAdjoint {H : Hilbert} (E : Spectrum H) (N : ℕ) :
    IsSelfAdjoint (E.bounded (responseCalibrationRowEnergySymbol N)) :=
  (boundedAdj E (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N))).trans
    (congrArg E.bounded (rowEnergySymbol_real N))

private theorem rowEnergy_upper {H : Hilbert} (E : Spectrum H) (N : ℕ)
    {b : ℝ} (hb : 0 ≤ b) {v : H.E} (hv : E.P (Icc 0 b) v = v) :
    ‖E.bounded (responseCalibrationRowEnergySymbol N) v‖ ≤ b * ‖v‖ := by
  apply wickVertexDyadic_norm_on_event E measurableSet_Icc
    (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N)) hb _ hv
  intro e he
  by_cases heN : e ∈ Icc 0 (N : ℝ)
  · simpa [responseCalibrationRowEnergySymbol, heN, Real.norm_of_nonneg he.1] using he.2
  · simpa [responseCalibrationRowEnergySymbol, heN] using hb

private theorem rowEnergy_lower {H : Hilbert} (E : Spectrum H) (N : ℕ)
    {j : ℕ} (hj : 1 ≤ j) {v : H.E}
    (hv : E.P (wickVertexDyadic_energyBin 1 1 N j) v = v) :
    (j : ℝ) * ‖v‖ ≤ ‖E.bounded (responseCalibrationRowEnergySymbol N) v‖ := by
  let g := responseCalibrationRowEnergySymbol (N : ℝ)
  let s := wickVertexDyadic_energyBin 1 1 N j
  let f (e : ℝ) : ℂ := (((max 1 e)⁻¹ : ℝ) : ℂ)
  let D := E.bounded g
  have hs := wickVertexDyadic_energyBin_measurable 1 1 N j
  have hg := responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : 0 < (j : ℝ) := zero_lt_one.trans_le hj₁
  have hf : IsBoundedBorel f := by
    refine ⟨Complex.continuous_ofReal.measurable.comp ((measurable_const.max measurable_id).inv), 1, ?_⟩
    intro e
    have he : (1 : ℝ) ≤ max 1 e := le_max_left _ _
    change ‖(((max 1 e)⁻¹ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans he))]
    exact inv_le_one_of_one_le₀ he
  have hInv : E.bounded f (D v) = v := by
    have h := wickVertexDyadic_event_inverse E hs hg hf (fun e he => ?_) v
    · rw [wickVertexDyadic_event_multiplier E hs hf, wickVertexDyadic_event_multiplier E hs hg,
        hv] at h
      exact h
    · have he' : e ∈ Icc 0 (N : ℝ) := ⟨zero_le_one.trans he.1.1, he.1.2⟩
      change (((max 1 e)⁻¹ : ℝ) : ℂ) * responseCalibrationRowEnergySymbol (N : ℝ) e = 1
      unfold responseCalibrationRowEnergySymbol
      rw [indicator_of_mem he', max_eq_right he.1.1, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (zero_lt_one.trans_le he.1.1).ne', Complex.ofReal_one]
  have hD : E.P s (D v) = D v := by
    rw [wickVertexDyadic_event_multiplier E hs hg, hv]
  have hBound := wickVertexDyadic_norm_on_event E hs hf (inv_nonneg.mpr hj₀.le) (fun e he => ?_) hD
  · rw [hInv] at hBound
    simpa only [mul_comm ‖v‖] using (le_inv_mul_iff₀ hj₀).mp hBound
  · have he' : (j : ℝ) ≤ e := by simpa only [one_mul] using he.2.1
    change ‖(((max 1 e)⁻¹ : ℝ) : ℂ)‖ ≤ (j : ℝ)⁻¹
    rw [Complex.norm_real, max_eq_right he.1.1,
      Real.norm_of_nonneg (inv_nonneg.mpr (hj₀.le.trans he'))]
    exact inv_anti₀ hj₀ he'

private theorem commutator_cut_norm {H : Hilbert} (E : Spectrum H) (N : ℕ)
    (A : Op H) (hA : IsSelfAdjoint A) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hDiag : ∀ u : H.E,
      let D := E.bounded (responseCalibrationRowEnergySymbol N)
      ‖⟪u,(D*A-A*D) u⟫_ℂ‖ ≤ C * (‖u‖ * ‖D u‖)) :
    let D := E.bounded (responseCalibrationRowEnergySymbol N)
    let R := E.P (Icc 0 b)
    ‖R * (D*A-A*D) * R‖ ≤ C * b := by
  intro D R
  let B := D*A-A*D
  let T := Complex.I • (R*B*R)
  have hD : IsSelfAdjoint D := responseCalibration_rowEnergy_selfAdjoint E N
  have hR : IsSelfAdjoint R := E.symm _ measurableSet_Icc
  have hR' : R.adjoint = R := hR.adjoint_eq
  have hB : star B = -B := by
    simp only [B, star_sub, star_mul, hD.star_eq, hA.star_eq, neg_sub]
  have hT : IsSelfAdjoint T := by
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    simp only [IsSelfAdjoint, T, star_smul, hI, star_mul, hR.star_eq, hB,
      mul_neg, neg_mul, neg_smul, smul_neg, neg_neg, mul_assoc]
  have hNorm : ‖T‖ ≤ C*b := by
    apply norm_le_of_abs_diagonal T hT (mul_nonneg hC hb)
    intro u
    have hFix : R (R u) = R u :=
      DFunLike.congr_fun (projection_mul_of_subset E measurableSet_Icc measurableSet_Icc Subset.rfl) u
    have hOp := rowEnergy_upper E N hb hFix
    have hContract := (fromSpectral E).toEvents.contract (measurableSet_Icc : MeasurableSet (Icc 0 b)) u
    change ‖⟪u, Complex.I • R (B (R u))⟫_ℂ‖ ≤ _
    rw [inner_smul_right, norm_mul, Complex.norm_I, one_mul,
      ← ContinuousLinearMap.adjoint_inner_left, hR']
    refine (hDiag (R u)).trans ?_
    calc
      _ ≤ C * (‖R u‖ * (b * ‖R u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOp (norm_nonneg _)) hC
      _ ≤ _ := by
        rw [show C * (‖R u‖ * (b * ‖R u‖)) = (C*b) * ‖R u‖^2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hContract 2) (mul_nonneg hC hb)
  simpa only [T, B, norm_smul, Complex.norm_I, one_mul] using hNorm

private theorem commutator_succ (D A : Op H) (p : ℕ) :
    D^(p+1) * A - A * D^(p+1) =
      D * (D^p*A-A*D^p) + (D*A-A*D)*D^p := by
  rw [pow_succ']
  noncomm_ring

/-- For a banded self-adjoint operator supported above energy one, a
homogeneous diagonal first-commutator bound controls all integer powers.
The bound is uniform in the integer cut. -/
theorem responseCalibration_banded_integer_relative {H : Hilbert} (E : Spectrum H) (N : ℕ)
    (A : Op H) (hA : IsSelfAdjoint A)
    (hSupport : E.P (Icc 1 (N : ℝ)) * A = A)
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ a ∈ s, ∀ b ∈ t, 1 < |b-a|) → ∀ v w : H.E, ⟪E.P t w,A (E.P s v)⟫_ℂ = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hDiag : ∀ u : H.E,
      let D := E.bounded (responseCalibrationRowEnergySymbol N)
      ‖⟪u,(D*A-A*D) u⟫_ℂ‖ ≤ C * (‖u‖ * ‖D u‖))
    (p : ℕ) (v : H.E) :
    let D := E.bounded (responseCalibrationRowEnergySymbol N)
    ‖(D^p*A-A*D^p) v‖ ≤ (9*C*4^p) * ‖(D^p) v‖ := by
  intro D
  let R := E.P (Icc 1 (N : ℝ))
  let J (j : ℕ) := wickVertexDyadic_energyBin 1 1 N j
  let P (j : ℕ) := E.P (J j)
  let edge (i j : ℕ) := i ≤ j+1 ∧ j ≤ i+1
  let B (p : ℕ) := D^p * A - A * D^p
  let M := N+1
  let S := Finset.range M
  have hJ (j : ℕ) := wickVertexDyadic_energyBin_measurable 1 1 N j
  have hD : IsSelfAdjoint D := responseCalibration_rowEnergy_selfAdjoint E N
  have hg := responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N)
  have hPD (j : ℕ) : Commute (P j) D := event_commutes_cut E (hJ j) hg
  have hRD : Commute R D := event_commutes_cut E measurableSet_Icc hg
  have hR : R.adjoint = R := (E.symm _ measurableSet_Icc).adjoint_eq
  have hSupport' : A * R = A := by
    change R * A = A at hSupport
    simpa only [star_mul, hA.star_eq, show star R = R from hR] using congrArg star hSupport
  have hRLeft (q : ℕ) : R * B q = B q := by
    dsimp [B]
    rw [mul_sub, ← mul_assoc R, (hRD.pow_right q).eq, mul_assoc, hSupport, ← mul_assoc, hSupport]
  have hRRight (q : ℕ) : B q * R = B q := by
    dsimp [B]
    rw [sub_mul, mul_assoc, hSupport', mul_assoc, ← (hRD.pow_right q).eq, ← mul_assoc, hSupport']
  have hFull (q : ℕ) (x y : H.E) : ⟪x,B q y⟫_ℂ = ⟪R x,B q (R y)⟫_ℂ := by
    calc
      _ = ⟪x, (R * B q * R) y⟫_ℂ := by rw [hRLeft, hRRight]
      _ = _ := by
        change ⟪x, R (B q (R y))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left R, hR]
  have hBessel (u : H.E) :
      ∑ j ∈ S, ‖P j u‖^2 ≤ ‖u‖^2 := by
    have h := (wickVertexDyadic_energyBin_resolution E (w := 1) (e := 1) (D := N)
      (M := M) (by norm_num) (by norm_num) (by simp [M]) u).2
    rw [show (∑ j ∈ S, ‖P j u‖^2) = ‖R u‖^2 from h]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fromSpectral E).toEvents.contract measurableSet_Icc _) 2
  have hSep {i j : ℕ} (hij : ¬edge i j) :
      ∀ a ∈ J j, ∀ b ∈ J i, 1 < |b-a| := by
    intro a ha b hb
    rcases not_and_or.mp hij with hi | hj
    · have hb' : (j : ℝ) + 2 ≤ i := by exact_mod_cast (show j+2 ≤ i by omega)
      have h : 1 < b-a := by
        have h₁ := ha.2.2
        have h₂ := hb.2.1
        simp only [one_mul] at h₁ h₂
        linarith
      exact h.trans_le (le_abs_self _)
    · have ha' : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
      have h : 1 < -(b-a) := by
        have h₁ := hb.2.2
        have h₂ := ha.2.1
        simp only [one_mul] at h₁ h₂
        linarith
      exact h.trans_le (neg_le_abs _)
  have hZero (i j : ℕ) (hij : ¬edge i j) (x y : H.E) : ⟪P i x,B p (P j y)⟫_ℂ = 0 := by
    have h₁ := hTransfer (hJ j) (hJ i) (hSep hij) y ((D^p) x)
    have h₂ := hTransfer (hJ j) (hJ i) (hSep hij) ((D^p) y) x
    change ⟪P i ((D^p) x),A (P j y)⟫_ℂ = 0 at h₁
    change ⟪P i x,A (P j ((D^p) y))⟫_ℂ = 0 at h₂
    have hPa (i : ℕ) (u : H.E) : P i ((D^p) u) = (D^p) (P i u) :=
      DFunLike.congr_fun ((hPD i).pow_right p).eq u
    rw [hPa] at h₁ h₂
    have hPow : (D^p).adjoint = D^p := (hD.pow p).adjoint_eq
    simp only [B, sub_apply, mul_apply_eq_comp, inner_sub_right]
    rw [← ContinuousLinearMap.adjoint_inner_left, hPow, h₁, h₂, sub_zero]
  have hFix (j : ℕ) (u : H.E) : P j (P j u) = P j u :=
    DFunLike.congr_fun (projection_mul_of_subset E (hJ j) (hJ j) Subset.rfl) u
  have hFixPow (q j : ℕ) (u : H.E) (hu : P j u = u) : P j ((D^q) u) = (D^q) u := by
    have h := DFunLike.congr_fun ((hPD j).pow_right q).eq u
    change P j ((D^q) u) = (D^q) (P j u) at h
    rwa [hu] at h
  have hBlock (i j : ℕ) (hij : edge i j) (hj : 1 ≤ j) (q : ℕ)
      (x y : H.E) (hx : P i x = x) (hy : P j y = y) :
      ‖⟪x,B q y⟫_ℂ‖ ≤ (3*C*4^q) * (‖x‖ * ‖(D^q) y‖) := by
    let b := 3*(j : ℝ)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hi : (i : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hij.1
    have hSi : J i ⊆ Icc 0 b := by
      intro e he
      have h := he.2.2
      simp only [one_mul] at h
      exact ⟨zero_le_one.trans he.1.1, by dsimp [b]; linarith⟩
    have hSj : J j ⊆ Icc 0 b := by
      intro e he
      have h := he.2.2
      simp only [one_mul] at h
      exact ⟨zero_le_one.trans he.1.1, by dsimp [b]; linarith⟩
    let U := E.P (Icc 0 b)
    have hU (k : ℕ) (hSub : J k ⊆ Icc 0 b) (u : H.E) (hu : P k u = u) : U u = u := by
      have h := DFunLike.congr_fun (projection_mul_of_subset E (hJ k) measurableSet_Icc hSub) u
      change U (P k u) = P k u at h
      rwa [hu] at h
    have hSingle (u w : H.E) (hu : P i u = u) (hw : P j w = w) :
        ‖⟪u,(D*A-A*D) w⟫_ℂ‖ ≤ (3*C) * (‖u‖ * ‖D w‖) := by
      have hNorm := commutator_cut_norm E N A hA hC hb hDiag
      have hEq : ⟪u,(D*A-A*D) w⟫_ℂ = ⟪u,(U*(D*A-A*D)*U) w⟫_ℂ := by
        have hUa : U.adjoint = U := (E.symm _ measurableSet_Icc).adjoint_eq
        change _ = ⟪u,U ((D*A-A*D) (U w))⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_left U, hUa, hU i hSi u hu, hU j hSj w hw]
      rw [hEq]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((U*(D*A-A*D)*U).le_of_opNorm_le hNorm w) (norm_nonneg _)) |>.trans ?_
      have hLow := rowEnergy_lower E N hj hw
      dsimp [b]
      rw [show ‖u‖ * (C*(3*(j:ℝ))*‖w‖) = (3*C*‖u‖) * ((j:ℝ)*‖w‖) by ring]
      exact (mul_le_mul_of_nonneg_left hLow (by positivity)).trans_eq (by ring)
    induction q generalizing x with
    | zero =>
      simp only [B, pow_zero, one_mul, mul_one, sub_self, zero_apply, inner_zero_right, norm_zero]
      positivity
    | succ q ih =>
      have hx' : P i (D x) = D x := by simpa only [pow_one] using hFixPow 1 i x hx
      have hy' := hFixPow q j y hy
      have hLeft := ih (D x) hx'
      have hRight := hSingle x ((D^q) y) hx hy'
      have hX := rowEnergy_upper E N hb (hU i hSi x hx)
      have hY := rowEnergy_lower E N hj hy'
      have hDN : D ((D^q) y) = (D^(q+1)) y := by rw [pow_succ', mul_apply_eq_comp]
      have hL : ‖⟪D x,B q y⟫_ℂ‖ ≤ (3 * (3*C*4^q)) * (‖x‖ * ‖(D^(q+1)) y‖) := by
        refine hLeft.trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) (by positivity)).trans ?_)
        rw [show (3*C*4^q) * (b * ‖x‖ * ‖(D^q) y‖) =
          (3*(3*C*4^q)*‖x‖) * ((j : ℝ)*‖(D^q) y‖) by dsimp [b]; ring]
        rw [hDN] at hY
        exact (mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq (by ring)
      rw [hDN] at hRight
      simp only [B, commutator_succ, add_apply, mul_apply_eq_comp, inner_add_right,
        ← ContinuousLinearMap.adjoint_inner_left D, hD.adjoint_eq]
      refine (norm_add_le _ _).trans ((add_le_add hL hRight).trans ?_)
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hp : (1 : ℝ) ≤ 4^q := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith
  have hSum (x y : H.E) : ‖⟪x,B p y⟫_ℂ‖ ≤ (9*C*4^p) * (‖x‖ * ‖(D^p) y‖) := by
    rw [hFull, ← (wickVertexDyadic_energyBin_resolution E (w := 1) (e := 1) (D := N)
        (M := M) (by norm_num) (by norm_num) (by simp [M]) x).1,
      ← (wickVertexDyadic_energyBin_resolution E (w := 1) (e := 1) (D := N)
        (M := M) (by norm_num) (by norm_num) (by simp [M]) y).1, sum_inner]
    simp_rw [map_sum, inner_sum]
    have hBin := wickVertexDyadic_bandedSum S S edge 3
      (fun i _ => by simpa only [edge, and_comm] using wickVertexDyadic_energyBin_degree S i)
      (fun j _ => by simpa only [edge] using wickVertexDyadic_energyBin_degree S j)
      (fun i j => ⟪P i x,B p (P j y)⟫_ℂ) (fun i => ‖P i x‖) (fun j => ‖(D^p) (P j y)‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (show 0 ≤ 3*C*4^p by positivity)
      (fun i _ j _ h => hZero i j h x y)
      (fun i _ j _ h => by
        by_cases hj : 1 ≤ j
        · exact hBlock i j h hj p (P i x) (P j y) (hFix i x) (hFix j y)
        · have hj0 : j = 0 := by omega
          subst j
          have hEmpty : J 0 = ∅ := by
            refine Set.eq_empty_iff_forall_notMem.mpr fun e he => ?_
            have h₁ := he.1.1
            have h₂ := he.2.2
            simp only [Nat.cast_zero, zero_add, one_mul] at h₂
            exact (not_lt_of_ge h₁) h₂
          have hP0 : P 0 y = 0 := by
            unfold P
            rw [hEmpty]
            exact (lawZero E MeasurableSet.empty y).mp (measure_empty)
          simp [hP0])
    refine hBin.trans ?_
    have hY : ∑ j ∈ S, ‖(D^p) (P j y)‖^2 ≤ ‖(D^p) y‖^2 := by
      have hEq (j : ℕ) : (D^p) (P j y) = P j ((D^p) y) :=
        DFunLike.congr_fun ((hPD j).pow_right p).eq.symm y
      simp only [hEq]
      exact hBessel ((D^p) y)
    have hx := Real.sqrt_le_sqrt (hBessel x)
    have hy := Real.sqrt_le_sqrt hY
    rw [Real.sqrt_sq (norm_nonneg _)] at hx hy
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (Real.sqrt_nonneg _) (norm_nonneg _))
      (by positivity)).trans_eq ?_
    push_cast
    ring
  apply norm_le_of_inner_bound (by positivity)
  intro u
  exact (hSum u v).trans_eq (by ring)

end QG.Scalar.Fields
