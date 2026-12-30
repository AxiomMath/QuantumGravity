import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralLiveEntropy
import QG.Scalar.BlackHoles.Records.Histories.ThermalNumericalPageProfile
import QG.Scalar.BlackHoles.Records.Memory.Schmidt

/-! Incoming spectrum prices from the actual load's rank and weight tests. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace Matrix ENNReal

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ}

variable {s : ℕ} (L : Load A i h d s ε δ)

private theorem centralLoad_schmidt_coord (v : Letters.E) (l : Fin L.old) (j : Fin L.rem) :
    ⟪ket j, schmidtSlice L.split (L.ψ v) (ket l)⟫_ℂ =
      ⟪L.split.pair (ket l) (ket j), L.ψ v⟫_ℂ := by
  unfold schmidtSlice
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem centralLoad_schmidt_weight_unit (v : Letters.E) (hv : ‖v‖ = 1)
    (l : Fin L.old) :
    ‖schmidtSlice L.split (L.ψ v) (ket l)‖ ^ 2 ≤
      Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2) := by
  let a := schmidtSlice L.split (L.ψ v) (ket l)
  by_cases ha : a = 0
  · change ‖a‖ ^ 2 ≤ _
    rw [ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact (Real.exp_pos _).le
  have ha₀ := norm_pos_iff.mpr ha
  let y := ((‖a‖ : ℂ)⁻¹) • a
  have hy : ‖y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ ha₀.ne'
  have hw := L.weight v y hv hy
  rw [schmidtSlice_read L.split (EuclideanSpace.basisFun (Fin L.old) ℂ)] at hw
  rw [Complex.re_sum] at hw
  have hev (b : (Dits L.rem).E) :
      (ev b (ScalarModel.outer y y)).re = ‖⟪y, b⟫_ℂ‖ ^ 2 := by
    simp only [ev, ScalarModel.outer, InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm b y, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [hev] at hw
  have haY : ‖⟪y, a⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 := by
    dsimp only [y]
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), RCLike.ofReal_eq_complex_ofReal,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    congr 1
    field_simp [ha₀.ne']
  calc
    ‖a‖ ^ 2 = ‖⟪y, a⟫_ℂ‖ ^ 2 := haY.symm
    _ ≤ _ := (Finset.single_le_sum (fun j _ => sq_nonneg
      ‖⟪y, schmidtSlice L.split (L.ψ v) ((EuclideanSpace.basisFun (Fin L.old) ℂ) j)⟫_ℂ‖)
      (Finset.mem_univ l)).trans hw

private theorem centralLoad_schmidt_weight (v : Letters.E) (l : Fin L.old) :
    ‖schmidtSlice L.split (L.ψ v) (ket l)‖ ^ 2 ≤
      ‖v‖ ^ 2 * Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2) := by
  by_cases hv : v = 0
  · simp [hv, schmidtSlice]
  have hp := norm_pos_iff.mpr hv
  let u := ((‖v‖ : ℂ)⁻¹) • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hp.ne'
  have hvu : v = (‖v‖ : ℂ) • u := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), one_smul]
  calc
    _ = ‖v‖ ^ 2 * ‖schmidtSlice L.split (L.ψ u) (ket l)‖ ^ 2 := by
      conv_lhs => rw [hvu]
      rw [map_smul, schmidtSlice, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), mul_pow]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (centralLoad_schmidt_weight_unit L u hu l) (sq_nonneg _)

/-- Each diagonal entry of the incoming column Gram is controlled by the
installed load's body weight test. The unused logical norm is explicit. -/
theorem centralLoad_coeff_weight (v : Letters.E) (l : Fin L.old) :
    (∑ r : Fin (D d R s), ‖L.coeff v l r 0‖ ^ 2) ≤
      ‖v‖ ^ 2 * Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2) := by
  have hpair := congrArg Complex.re (load_coeff_old_pair L v v l l 0)
  simp only [Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    ← centralLoad_schmidt_coord L v l] at hpair
  have hsum : (∑ j : Fin L.rem, ‖⟪ket j, schmidtSlice L.split (L.ψ v) (ket l)⟫_ℂ‖ ^ 2) =
      ‖schmidtSlice L.split (L.ψ v) (ket l)‖ ^ 2 :=
    (EuclideanSpace.basisFun (Fin L.rem) ℂ).sum_sq_norm_inner_right _
  rw [hpair, hsum]
  exact centralLoad_schmidt_weight L v l

/-- The actual loaded diagonal uses the installed log-rank price and the
body weight test, including the exact cost of the logical idle. -/
theorem centralLoad_spectrumBounds (Q : Plan M A i h d ε C δ)
    (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    (spectrum : Fin Q.load.old × Fin 3 → ℝ)
    (hGram : (centralInputMatrix Q v)ᴴ * centralInputMatrix Q v =
      @Matrix.diagonal _ _ (Classical.decEq _) _ (fun j => (spectrum j : ℂ))) :
    (∀ j, 0 ≤ spectrum j) ∧ (∑ j, spectrum j) = 1 ∧
      OldColumnSpectrumBounds spectrum (R ^ 2 * Canonical.BH.oldEntropy B.pair F i 120)
        (ε * R ^ 2 + Real.log 3) (ε * R ^ 2) := by
  have hs (l : Fin Q.load.old × Fin 3) :
      spectrum l = ∑ r : Fin (D d R Q.start), ‖Q.load.coeff (v l.2) l.1 r 0‖ ^ 2 := by
    have he := congrArg Complex.re (congrFun (congrFun hGram l) l).symm
    rw [@Matrix.diagonal_apply_eq _ _ (Classical.decEq _) _,
      Complex.ofReal_re, Matrix.mul_apply, Complex.re_sum] at he
    rw [he]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.conjTranspose_apply, centralInputMatrix, Matrix.of_apply]
    rw [mul_comm]
    change (Q.load.coeff (v l.2) l.1 r 0 * conj (Q.load.coeff (v l.2) l.1 r 0)).re = _
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hp : ∀ l, 0 ≤ spectrum l := fun l => (hs l).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htrace := congrArg Complex.re ((centralInputMatrix_trace Q v hv).symm.trans (congrArg Matrix.trace hGram))
  simp only [Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at htrace
  let S := Finset.univ.filter fun l => spectrum l ≠ 0
  have hS : 0 < S.card := Finset.card_pos.mpr (by
    by_contra hn
    have hzero (l : Fin Q.load.old × Fin 3) : spectrum l = 0 := by
      by_contra hne
      exact hn ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    simp only [hzero, Finset.sum_const_zero] at htrace
    exact one_ne_zero htrace)
  have hcard : S.card ≤ Q.load.old * 3 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ S
  have hold : 0 < Q.load.old := by
    by_contra! hh
    simp only [Nat.eq_zero_of_le_zero hh, zero_mul] at hcard
    exact (not_le_of_gt hS) hcard
  refine ⟨hp, htrace.symm, ?_, fun j => ?_⟩
  · calc
      _ ≤ Real.log ((Q.load.old : ℝ) * 3) :=
        Real.log_le_log (Nat.cast_pos.mpr hS) (by exact_mod_cast hcard)
      _ = Real.log Q.load.old + Real.log 3 :=
        Real.log_mul (Nat.cast_ne_zero.mpr hold.ne') (by norm_num)
      _ ≤ _ := by
        have hcost := (le_max_left (Real.log Q.load.old) (Real.log Q.load.rem)).trans Q.load.cost
        linarith only [hcost]
  · have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      (centralIdleVector v) j.2
    rw [centralIdleVector_apply, hv] at hcoord
    have hsq := pow_le_pow_left₀ (norm_nonneg (v j.2)) hcoord 2
    rw [hs]
    refine (centralLoad_coeff_weight Q.load (v j.2) j.1).trans ?_
    have hb : ‖v j.2‖ ^ 2 ≤ 1 := by simpa only [one_pow] using hsq
    calc
      _ ≤ 1 * Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by rw [one_mul]; congr 1; ring

end QG.Scalar.Records
