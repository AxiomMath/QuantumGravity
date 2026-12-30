import QG.ScalarModel.Communication
import QG.Witness.Dilation
import QG.Witness.Apparatus
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Coherent dyad reads on the whole delivered carrier, retaining the reference. -/

noncomputable section

open scoped BigOperators Classical InnerProductSpace ComplexOrder ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Witness QG.Recognition

private theorem ev_realScale {H : Hilbert} (a : ℝ) (v : H.E) (B : Op H) :
    ev ((a : ℂ) • v) B = (a ^ 2 : ℝ) * ev v B := by
  simp only [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

/-- The excess in the weighted component sum is itself a sum of squares.
This holds for every bounded joint test, independently of its tensor form. -/
theorem coherentExcess_identity {H : Hilbert} {ι : Type}
    (J : Finset ι) (u : ι → H.E) (w : ι → ℝ) (hw : ∀ j ∈ J, 0 < w j) (B : Op H) :
    let v := ∑ j ∈ J, u j
    (∑ j ∈ J, (w j : ℂ) * ev (u j) B) =
      ev v B + (∑ j ∈ J, (w j : ℂ) * ev (u j - ((w j)⁻¹ : ℝ) • v) B) +
        ((1 - ∑ j ∈ J, (w j)⁻¹ : ℝ) : ℂ) * ev v B := by
  let v : H.E := ∑ j ∈ J, u j
  have hstep (j : ι) (hj : j ∈ J) :
      (w j : ℂ) * ev (u j - ((w j)⁻¹ : ℝ) • v) B =
        (w j : ℂ) * ev (u j) B - ⟪u j, B v⟫_ℂ - ⟪v, B (u j)⟫_ℂ +
          (((w j)⁻¹ : ℝ) : ℂ) * ev v B := by
    have h : (w j : ℂ) ≠ 0 := by exact_mod_cast (hw j hj).ne'
    have hexp : ev (u j - ((w j)⁻¹ : ℝ) • v) B =
        ev (u j) B - (w j : ℂ)⁻¹ * ⟪u j, B v⟫_ℂ -
          (w j : ℂ)⁻¹ * ⟪v, B (u j)⟫_ℂ + ((w j : ℂ)⁻¹)^2 * ev v B := by
      rw [show ((w j)⁻¹ : ℝ) • v = (((w j)⁻¹ : ℝ) : ℂ) • v by
        exact Complex.coe_smul _ _ |>.symm]
      simp only [ev, map_sub, map_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_inv, map_inv₀]
      ring
    rw [hexp, Complex.ofReal_inv]
    field_simp
  change _ = ev v B + _ + _
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← sum_inner, ← inner_sum, ← map_sum, ← Finset.sum_mul,
    ← Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_one]
  change _ = ev v B + (_ - ev v B - ev v B + _) + _
  ring

/-- Domination before any read, in particular before taking a reference marginal. -/
theorem coherentVectorDomination {H : Hilbert} {ι : Type}
    (J : Finset ι) (u : ι → H.E) (w : ι → ℝ)
    (hw : ∀ j ∈ J, 0 < w j) (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1)
    {B : Op H} (hB : 0 ≤ B) :
    (ev (∑ j ∈ J, u j) B).re ≤ ∑ j ∈ J, w j * (ev (u j) B).re := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  have h := congrArg Complex.re (coherentExcess_identity J u w hw B)
  simp only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [h, add_assoc]
  apply le_add_of_nonneg_right
  apply add_nonneg
  · exact Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj).le
      (hp.re_inner_nonneg_right (u j - (w j)⁻¹ • ∑ k ∈ J, u k))
  · exact mul_nonneg (sub_nonneg.mpr hrecip) (hp.re_inner_nonneg_right (∑ j ∈ J, u j))

/-- Squared norm of all the dyad columns of one normal state. -/
def dyadMass {H : Hilbert} (ρ : State H) (P : Op H) : ℝ :=
  ∑' n, ‖P (ρ.vec n)‖ ^ 2

/-- Unnormalized normal read of the same dyad columns. -/
def dyadRead {H : Hilbert} (ρ : State H) (P B : Op H) : ℂ :=
  ∑' n, ev (P (ρ.vec n)) B

private theorem dyadSummable {H : Hilbert} (ρ : State H) (P : Op H) :
    Summable (fun n => ‖P (ρ.vec n)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (ρ.trace_one.summable.mul_left (‖P‖ ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm _) 2

private theorem dyadReadSum {H : Hilbert} (ρ : State H) (P B : Op H) :
    HasSum (fun n => ev (P (ρ.vec n)) B) (dyadRead ρ P B) :=
  (Summable.of_norm_bounded ((dyadSummable ρ P).mul_left ‖B‖)
    (fun n => diagonalBound le_rfl (P (ρ.vec n)))).hasSum

/-- The finite split can be applied columnwise to an arbitrary normal state.
A physical dyad uses the pullback along the field leg of the joint carrier. -/
theorem coherentNormalDomination {H : Hilbert} {ι : Type}
    (ρ : State H) (J : Finset ι) (P : ι → Op H) (w : ι → ℝ)
    (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j)
    (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1) {B : Op H} (hB : 0 ≤ B) :
    (ρ.read B).re ≤ ∑ j ∈ J, w j * (dyadRead ρ (P j) B).re := by
  have hcol (n : ℕ) : (∑ j ∈ J, P j (ρ.vec n)) = ρ.vec n := by
    simpa only [sum_apply, one_apply_eq_self] using
      DFunLike.congr_fun hP (ρ.vec n)
  have hsum : HasSum (fun n => ∑ j ∈ J, w j * (ev (P j (ρ.vec n)) B).re)
      (∑ j ∈ J, w j * (dyadRead ρ (P j) B).re) := by
    exact hasSum_sum fun j _ => (Complex.hasSum_re (dyadReadSum ρ (P j) B)).mul_left _
  have hread := Complex.hasSum_re (readSum ρ B)
  rw [← hsum.tsum_eq, ← hread.tsum_eq]
  apply hread.summable.tsum_le_tsum _ hsum.summable
  intro n
  change (ev (ρ.vec n) B).re ≤ _
  simpa only [hcol n] using
    coherentVectorDomination J (fun j => P j (ρ.vec n)) w hw hrecip hB

private theorem coherentVectorDomination_series {H : Hilbert} {ι : Type}
    (u : ι → H.E) (v : H.E) (w : ι → ℝ) (hu : HasSum u v) (hw : ∀ j, 0 < w j)
    (hws : Summable fun j => (w j)⁻¹) (hrecip : (∑' j, (w j)⁻¹) ≤ 1)
    {B : Op H} (hB : 0 ≤ B) (hs : Summable fun j => w j * (ev (u j) B).re) :
    (ev v B).re ≤ ∑' j, w j * (ev (u j) B).re := by
  have hc : Continuous fun x : H.E => (ev x B).re :=
    Complex.continuous_re.comp (continuous_id.inner B.continuous)
  refine le_of_tendsto_of_tendsto' (hc.continuousAt.tendsto.comp hu) hs.hasSum fun J => ?_
  exact coherentVectorDomination J u w (fun j _ => hw j)
    ((hws.sum_le_tsum J (fun j _ => inv_nonneg.mpr (hw j).le)).trans hrecip) hB

/-- Exhaust the original strong dyad resolution for positive bounded tests.
The only energy-related premise here is finiteness of the weighted mass. -/
theorem coherentNormalDomination_series {H : Hilbert} {ι : Type}
    (ρ : State H) (P : ι → Op H) (w : ι → ℝ) (hP : ∀ v, HasSum (fun j => P j v) v)
    (hw : ∀ j, 0 < w j) (hws : Summable fun j => (w j)⁻¹) (hrecip : (∑' j, (w j)⁻¹) ≤ 1)
    (hMass : Summable fun j => w j * dyadMass ρ (P j)) {B : Op H} (hB : 0 ≤ B) :
    (ρ.read B).re ≤ ∑' j, w j * (dyadRead ρ (P j) B).re := by
  let f (z : ι × ℕ) := w z.1 * (ev (P z.1 (ρ.vec z.2)) B).re
  let g (z : ι × ℕ) := w z.1 * ‖P z.1 (ρ.vec z.2)‖ ^ 2
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  have hg : Summable g := (summable_prod_of_nonneg fun z => mul_nonneg (hw z.1).le (sq_nonneg _)).mpr
    ⟨fun j => (dyadSummable ρ (P j)).mul_left (w j), by simpa only [g, tsum_mul_left, dyadMass] using hMass⟩
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le
      (fun z => mul_nonneg (hw z.1).le (hpos.re_inner_nonneg_right (P z.1 (ρ.vec z.2))))
      (fun z => ?_) (hg.mul_left ‖B‖)
    change w z.1 * (ev (P z.1 (ρ.vec z.2)) B).re ≤ ‖B‖ * (w z.1 * ‖P z.1 (ρ.vec z.2)‖ ^ 2)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (diagonalBound le_rfl _)) (hw z.1).le
  have hswap := hf.prod_symm
  have hread := Complex.hasSum_re (readSum ρ B)
  rw [← hread.tsum_eq]
  refine (hread.summable.tsum_le_tsum (fun n => ?_) hswap.prod).trans_eq ?_
  · exact coherentVectorDomination_series (fun j => P j (ρ.vec n)) (ρ.vec n) w
      (hP _) hw hws hrecip hB (hswap.prod_factor n)
  · calc
      _ = ∑' j, ∑' n, f (j,n) := hf.tsum_comm' hf.prod_factor hswap.prod_factor
      _ = _ := by
        refine tsum_congr fun j => ?_
        exact ((Complex.hasSum_re (dyadReadSum ρ (P j) B)).mul_left (w j)).tsum_eq

/-- The nonzero components are normalized by the mass of the same dyad.
An empty dyad has zero read, so its comparison state is immaterial. -/
theorem dyadRead_normalized {H : Hilbert} (ρ : State H) (P : Op H) :
    ∃ σ : State H, ∀ B, dyadRead ρ P B = (dyadMass ρ P : ℂ) * σ.read B := by
  let p := dyadMass ρ P
  have hp : 0 ≤ p := tsum_nonneg fun _ => sq_nonneg _
  rcases hp.eq_or_lt with hp | hp
  · refine ⟨ρ, fun B => ?_⟩
    have hz (n : ℕ) : P (ρ.vec n) = 0 := by
      have h := (dyadSummable ρ P).le_tsum n (fun _ _ => sq_nonneg _)
      change ‖P (ρ.vec n)‖ ^ 2 ≤ p at h
      rw [← hp] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P (ρ.vec n))])
    change dyadRead ρ P B = (p : ℂ) * ρ.read B
    rw [← hp]
    simp [dyadRead, hz, ev]
  · let a := (Real.sqrt p)⁻¹
    have ha : a ^ 2 * p = 1 := by
      rw [show a ^ 2 = (Real.sqrt p ^ 2)⁻¹ by simp only [a, inv_pow],
        Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    let σ : State H := ⟨fun n => (a : ℂ) • P (ρ.vec n), by
      have h : HasSum (fun n => a^2 * ‖P (ρ.vec n)‖^2) (a^2*p) :=
        (dyadSummable ρ P).hasSum.mul_left (a^2)
      simpa only [normScaled, ha] using h⟩
    refine ⟨σ, fun B => ?_⟩
    have he : σ.read B = ((a ^ 2 : ℝ) : ℂ) * dyadRead ρ P B := by
      change (∑' n, ev ((a : ℂ) • P (ρ.vec n)) B) = _
      simp only [ev_realScale, tsum_mul_left, dyadRead]
    change dyadRead ρ P B = (p : ℂ) * σ.read B
    rw [he, ← mul_assoc, ← Complex.ofReal_mul, mul_comm p, ha, Complex.ofReal_one, one_mul]

private theorem operation_positive {H K : Hilbert} (M : Operation H K) {B : Op K}
    (hB : 0 ≤ B) : 0 ≤ M.pull B := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [← pullAdjoint, hp.isSelfAdjoint.adjoint_eq]
  · intro v
    rw [← inner_conj_symm (M.pull B v) v]
    obtain ⟨z, _, _, h⟩ := vectorNormal M v
    rw [h, Complex.conj_tsum]
    simp only [inner_conj_symm]
    exact tsum_nonneg fun n => hp.inner_nonneg_left (z n)

/-- The same joint normal extraction reads the coherent input and all the
components it dominates. No finite dimension is imposed on the reference. -/
theorem coherentDomination_afterChannel {H K : Hilbert} {ι : Type}
    (ρ : State H) (J : Finset ι) (P : ι → Op H) (w : ι → ℝ) (M : Channel H K)
    (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j)
    (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1) {τ : State K} (hτ : Reduced M.pull ρ τ) :
    ∃ σ : ι → State H, ∃ τj : ι → State K,
      (∀ j B, dyadRead ρ (P j) B = (dyadMass ρ (P j) : ℂ) * (σ j).read B) ∧
      (∀ j, Reduced M.pull (σ j) (τj j)) ∧
      ∀ B : Op K, 0 ≤ B → (τ.read B).re ≤
        ∑ j ∈ J, (w j * dyadMass ρ (P j)) * ((τj j).read B).re := by
  choose σ hσ using fun j => dyadRead_normalized ρ (P j)
  choose τj hτj using fun j => channelState M (σ j)
  refine ⟨σ, τj, hσ, (fun j B => (hτj j B).symm), ?_⟩
  intro B hB
  rw [hτ]
  refine (coherentNormalDomination ρ J P w hP hw hrecip (operation_positive M.toOperation hB)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [hσ, hτj]
  simp [Complex.mul_re, mul_assoc]

/-- Field dyad projections lift along the original field leg and leave the
specified reference and its observation channel in place. -/
theorem coherentDomination_afterProductAction {H R L A E : Hilbert} {ι : Type}
    (X : Split H R L) (Y : Split A R E) (ρ : State L)
    (J : Finset ι) (P : ι → Op H) (w : ι → ℝ)
    (D : Channel H A) (M : Channel L E)
    (_hprod : ProductAction X Y D.pull (identityOp R) M.pull)
    (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j)
    (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1) {τ : State E} (hτ : Reduced M.pull ρ τ) :
    ∃ σ : ι → State L, ∃ τj : ι → State E,
      (∀ j B, dyadRead ρ (X.left.pull (P j)) B =
        (dyadMass ρ (X.left.pull (P j)) : ℂ) * (σ j).read B) ∧
      (∀ j, Reduced M.pull (σ j) (τj j)) ∧
      ∀ B : Op E, 0 ≤ B → (τ.read B).re ≤
        ∑ j ∈ J, (w j * dyadMass ρ (X.left.pull (P j))) * ((τj j).read B).re := by
  have hsum : ∑ j ∈ J, X.left.pull (P j) = 1 := by
    rw [← map_sum, hP, X.left.total]
  exact coherentDomination_afterChannel ρ J _ w M hsum hw hrecip hτ

/-- The squared excess summed over every column of the original normal state. -/
theorem coherentNormalExcess {H : Hilbert} {ι : Type}
    (ρ : State H) (J : Finset ι) (P : ι → Op H) (w : ι → ℝ)
    (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j) (B : Op H) :
    (∑ j ∈ J, (w j : ℂ) * dyadRead ρ (P j) B) = ρ.read B +
      (∑ j ∈ J, (w j : ℂ) * dyadRead ρ (P j - (w j)⁻¹ • 1) B) +
        ((1 - ∑ j ∈ J, (w j)⁻¹ : ℝ) : ℂ) * ρ.read B := by
  let C : ℂ := ((1 - ∑ j ∈ J, (w j)⁻¹ : ℝ) : ℂ)
  let R (j : ι) : Op H := P j - (w j)⁻¹ • 1
  have hsum (U : ι → Op H) : HasSum (fun n => ∑ j ∈ J, (w j : ℂ) * ev (U j (ρ.vec n)) B)
      (∑ j ∈ J, (w j : ℂ) * dyadRead ρ (U j) B) :=
    hasSum_sum fun j _ => (dyadReadSum ρ (U j) B).mul_left _
  refine (hsum P).unique (((readSum ρ B).add (hsum R)).add ((readSum ρ B).mul_left C)
    |>.congr_fun ?_)
  intro n
  have hcol : (∑ j ∈ J, P j (ρ.vec n)) = ρ.vec n := by
    simpa only [sum_apply, one_apply_eq_self] using DFunLike.congr_fun hP (ρ.vec n)
  have h := coherentExcess_identity J (fun j => P j (ρ.vec n)) w hw B
  simp only [hcol] at h
  simpa only [R, C, ev, sub_apply, smul_apply, one_apply_eq_self] using h

private theorem dyadRead_one {H : Hilbert} (ρ : State H) (P : Op H) :
    dyadRead ρ P 1 = (dyadMass ρ P : ℂ) := by
  rw [dyadRead, dyadMass, Complex.ofReal_tsum]
  congr 1
  funext n
  simp only [ev, one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow]

private theorem finiteNormalMixture {H : Hilbert} {ι : Type} [Fintype ι]
    (ρ : ι → State H) (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    ∃ σ : State H, ∀ B, σ.read B = ∑ j, (p j : ℂ) * (ρ j).read B := by
  let v (z : ι × ℕ) : H.E := (Real.sqrt (p z.1) : ℂ) • (ρ z.1).vec z.2
  have hv (j : ι) (n : ℕ) : ‖v (j,n)‖^2 = p j * ‖(ρ j).vec n‖^2 := by
    rw [show v (j,n) = (Real.sqrt (p j) : ℂ) • (ρ j).vec n from rfl,
      normScaled, Real.sq_sqrt (hp j)]
  have hs (j : ι) : HasSum (fun n => ‖v (j,n)‖^2) (p j) := by
    simpa only [hv, mul_one] using ((ρ j).trace_one.mul_left (p j))
  have hs' : Summable (fun z => ‖v z‖^2) :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr ⟨fun j => (hs j).summable, .of_finite⟩
  obtain ⟨u, hu, hread⟩ := countSquares (K := H) (v := v) hs'
  have hu₁ : HasSum (fun n => ‖u n‖^2) 1 := by
    rw [hs'.tsum_prod' (fun j => (hs j).summable), tsum_fintype] at hu
    simp_rw [(hs _).tsum_eq] at hu
    rwa [hsum] at hu
  refine ⟨⟨u,hu₁⟩, fun B => (hread B).tsum_eq.trans ?_⟩
  have hrow (j : ι) : HasSum (fun n => ev (v (j,n)) B) ((p j : ℂ) * (ρ j).read B) := by
    refine ((readSum (ρ j) B).mul_left (p j : ℂ)).congr_fun fun n => ?_
    rw [show v (j,n) = (Real.sqrt (p j) : ℂ) • (ρ j).vec n from rfl,
      ev_realScale, Real.sq_sqrt (hp j)]
    rfl
  have hcols : Summable (fun z => ev (v z) B) :=
    Summable.of_norm_bounded (hs'.mul_left ‖B‖) fun z => diagonalBound le_rfl (v z)
  change (∑' z, ev (v z) B) = _
  rw [hcols.tsum_prod' (fun j => (hrow j).summable), tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (hrow j).tsum_eq

private theorem finiteNormalMass {H : Hilbert} {ι : Type} [Fintype ι]
    (fallback : State H) (ρ : ι → State H) (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) :
    ∃ σ : State H, ∀ B, (∑ j, (p j : ℂ) * (ρ j).read B) = ((∑ j, p j : ℝ) : ℂ) * σ.read B := by
  let m := ∑ j, p j
  rcases (Finset.sum_nonneg fun j _ => hp j).eq_or_lt with hm | hm
  · have hz (j : ι) : p j = 0 := by
      have h := Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ j)
      exact le_antisymm (h.trans hm.symm.le) (hp j)
    exact ⟨fallback, by simp [hz]⟩
  · have hm₀ : 0 < m := hm
    let q (j : ι) : ℝ := p j / m
    have hsum : ∑ j, q j = 1 := by simp only [q, ← Finset.sum_div, ← show m = ∑ j, p j from rfl, div_self hm₀.ne']
    obtain ⟨σ, hσ⟩ := finiteNormalMixture ρ q (fun j => div_nonneg (hp j) hm₀.le) hsum
    refine ⟨σ, fun B => ?_⟩
    rw [hσ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (m : ℂ) * ((q j : ℂ) * (ρ j).read B)
    rw [← mul_assoc, ← Complex.ofReal_mul, show m * q j = p j from mul_div_cancel₀ _ hm₀.ne']

/-- The actual coherent normal state and a positive normal remainder add to
the weighted sum of normalized components, with exact excess mass. -/
theorem coherentNormalRemainder {H : Hilbert} {ι : Type}
    (ρ : State H) (J : Finset ι) (P : ι → Op H) (w : ι → ℝ)
    (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j)
    (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1) :
    let t (j : ι) := w j * dyadMass ρ (P j)
    let T := ∑ j ∈ J, t j
    1 ≤ T ∧ ∃ σ : ι → State H, ∃ ζ : State H,
      (∀ j B, dyadRead ρ (P j) B = (dyadMass ρ (P j) : ℂ) * (σ j).read B) ∧
      ∀ B, (∑ j ∈ J, (t j : ℂ) * (σ j).read B) = ρ.read B + ((T - 1 : ℝ) : ℂ) * ζ.read B := by
  let R (j : ι) : Op H := P j - (w j)⁻¹ • 1
  let c := 1 - ∑ j ∈ J, (w j)⁻¹
  let T := ∑ j ∈ J, w j * dyadMass ρ (P j)
  choose σ hσ using fun j => dyadRead_normalized ρ (P j)
  choose η hη using fun j => dyadRead_normalized ρ (R j)
  let s : Option ↥J → State H := fun i => i.elim ρ (fun j => η j)
  let r : Option ↥J → ℝ := fun i => i.elim c (fun j => w j * dyadMass ρ (R j))
  have hr (i : Option ↥J) : 0 ≤ r i := by
    cases i with
    | none => exact sub_nonneg.mpr hrecip
    | some j => exact mul_nonneg (hw j j.property).le (tsum_nonneg fun _ => sq_nonneg _)
  obtain ⟨ζ, hζ⟩ := finiteNormalMass ρ s r hr
  have hremainder (B : Op H) :
      (∑ j ∈ J, (w j : ℂ) * dyadRead ρ (P j) B) = ρ.read B +
        ((∑ i, r i : ℝ) : ℂ) * ζ.read B := by
    rw [← hζ, coherentNormalExcess ρ J P w hP hw B, Fintype.sum_option]
    have hη' (j : ι) : (w j : ℂ) * dyadRead ρ (R j) B =
        ((w j * dyadMass ρ (R j) : ℝ) : ℂ) * (η j).read B := by
      rw [hη, Complex.ofReal_mul, mul_assoc]
    change _ + (∑ j ∈ J, (w j : ℂ) * dyadRead ρ (R j) B) + (c : ℂ) * ρ.read B =
      _ + ((c : ℂ) * ρ.read B + ∑ j : ↥J, ((w j * dyadMass ρ (R j) : ℝ) : ℂ) * (η j).read B)
    have hcoe := Finset.sum_coe_sort J
      (fun j => ((w j * dyadMass ρ (R j) : ℝ) : ℂ) * (η j).read B)
    rw [hcoe]
    simp only [hη']
    ring
  have hmass : T = 1 + ∑ i, r i := by
    have h := hremainder (1 : Op H)
    simp only [dyadRead_one, readOne, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at h
    exact_mod_cast h
  change 1 ≤ T ∧ _
  refine ⟨by rw [hmass]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hr i),
    σ, ζ, hσ, fun B => ?_⟩
  have hsum : ∑ i, r i = T - 1 := by linarith only [hmass]
  rw [← hsum, ← hremainder]
  apply Finset.sum_congr rfl
  intro j _
  rw [hσ, Complex.ofReal_mul, mul_assoc]

/-- The exact coherent remainder identity survives the original extraction. -/
theorem coherentRemainder_afterChannel {H K : Hilbert} {ι : Type}
    (ρ : State H) (J : Finset ι) (P : ι → Op H) (w : ι → ℝ) (M : Channel H K)
    (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j)
    (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1) {τ : State K} (hτ : Reduced M.pull ρ τ) :
    let t (j : ι) := w j * dyadMass ρ (P j)
    let T := ∑ j ∈ J, t j
    1 ≤ T ∧ ∃ σ : ι → State H, ∃ τj : ι → State K, ∃ ζ : State K,
      (∀ j B, dyadRead ρ (P j) B = (dyadMass ρ (P j) : ℂ) * (σ j).read B) ∧
      (∀ j, Reduced M.pull (σ j) (τj j)) ∧
      ∀ B, (∑ j ∈ J, (t j : ℂ) * (τj j).read B) = τ.read B + ((T - 1 : ℝ) : ℂ) * ζ.read B := by
  obtain ⟨hT, σ, η, hσ, he⟩ := coherentNormalRemainder ρ J P w hP hw hrecip
  choose τj hτj using fun j => channelState M (σ j)
  obtain ⟨ζ, hζ⟩ := channelState M η
  refine ⟨hT, σ, τj, ζ, hσ, (fun j B => (hτj j B).symm), fun B => ?_⟩
  rw [hτ B]
  simp only [← hζ, ← hτj]
  exact he (M.pull B)

end QG.Scalar.Laboratory
