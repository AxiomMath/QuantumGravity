import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
import QG.Scalar.Scattering.LateTime.Groups.LateRadialSymbol

/-! Cartesian first jets for the laboratory weight of the scalar rows. -/

noncomputable section
open Set
open scoped ContDiff NNReal

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private TreePoint lateTreeLeg lateTree_leg_smooth lateTree_leg_norm_sub
  LateTreeBound lateTree_constant lateTree_mul lateTree_enlarge lateTree_compact_jet
  from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private LateOrdinaryRealBound lateOrdinary_ofReal_bound lateOrdinary_real_const
  lateOrdinary_real_mul lateOrdinary_real_prod lateOrdinary_inv
  from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
open private contDiffAt_minkowski from QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

/-- Weight of the laboratory Cartesian scalar row, including the fibre mass and both Jacobians. -/
def lateLabWeight (c : Constants) (ϑ : Cutoff) (w t : ℝ) (m l : ℕ)
    (z : Shell (2+m) × Shell (2+l)) : ℂ :=
  let P := total z.2
  let M := invariantMass P
  (-1/2 : ℂ) * lateRadialSymbol ϑ w (t/c.hbar) (M^2 / P.1) *
    ((M^(2*m) : ℝ) : ℂ) * (jac c z.1 : ℂ) / (jac c z.2 : ℂ)

private structure LateLabDomain {r s : ℕ} (δ : ℝ) (z : TreePoint r s) : Prop where
  conservation : total z.1 = total z.2
  future : total z.2 ∈ futureCone
  energyCeiling : (total z.2).1 ≤ 1
  massFloor : δ ≤ invariantMass (total z.2)
  legFloor : ∀ a, δ ≤ ‖lateTreeLeg a z‖

private theorem lateLab_leg_le_one {r s : ℕ} {δ : ℝ} {z : TreePoint r s}
    (hz : LateLabDomain δ z) (a : PairIndex r s) : ‖lateTreeLeg a z‖ ≤ 1 := by
  cases a with
  | inl i => exact (shell_leg_norm_le_total z.1 i).trans (hz.conservation ▸ hz.energyCeiling)
  | inr j => exact (shell_leg_norm_le_total z.2 j).trans hz.energyCeiling

private theorem lateLab_leg_bound {r s : ℕ} (a : PairIndex r s) :
    LateOrdinaryRealBound LateLabDomain (fun z : TreePoint r s => ‖lateTreeLeg a z‖) := by
  have hlip : LipschitzWith 1 (fun z : TreePoint r s => ‖lateTreeLeg a z‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact (abs_norm_sub_norm_le _ _).trans (lateTree_leg_norm_sub a x y)
  refine ⟨0, 1, zero_le_one, fun δ hδ z hz => ?_⟩
  have hn := norm_pos_iff.mp (hδ.1.trans_le (hz.legFloor a))
  rw [pow_zero, div_one]
  exact ⟨(lateTree_leg_smooth a).contDiffAt.norm ℝ hn,
    by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using lateLab_leg_le_one hz a,
    by simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hlip⟩

private theorem lateLab_total_jet {r s : ℕ} {δ : ℝ} {z : TreePoint r s} (hδ : 0 < δ)
    (hz : LateLabDomain δ z) :
    ContDiffAt ℝ 1 (fun y : TreePoint r s => total y.2) z ∧
      ‖fderiv ℝ (fun y : TreePoint r s => total y.2) z‖ ≤ (s : ℝ) := by
  have hs (a : Fin s) : ContDiffAt ℝ 1 (fun y : TreePoint r s => nullVec (y.2 a)) z := by
    have hl := (lateTree_leg_smooth (r := r) (.inr a)).contDiffAt (x := z)
    exact (hl.norm ℝ (norm_pos_iff.mp (hδ.trans_le (hz.legFloor (.inr a))))).prodMk hl
  have hlip : LipschitzWith (s : ℝ≥0) (fun y : TreePoint r s => total y.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_natCast, total, total, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a : Fin s, ‖nullVec (x.2 a) - nullVec (y.2 a)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin s, ‖x-y‖ := by
        apply Finset.sum_le_sum
        intro a _
        rw [nullVec, nullVec, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact (max_le (abs_norm_sub_norm_le _ _) le_rfl).trans
          (lateTree_leg_norm_sub (.inr a) x y)
      _ = _ := by simp [nsmul_eq_mul]
  exact ⟨ContDiffAt.sum (fun a _ => hs a),
    by simpa only [NNReal.coe_natCast] using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hlip⟩

private theorem lateLab_total_comp_bound {r s : ℕ} {f : Four → ℝ}
    (hf : ContDiff ℝ 1 f) :
    LateOrdinaryRealBound LateLabDomain (fun z : TreePoint r s => f (total z.2)) := by
  obtain ⟨A, hA, h⟩ := lateTree_compact_jet (isCompact_closedBall (0 : Four) 1)
    isOpen_univ (subset_univ _) hf.contDiffOn
  refine ⟨0, max A (A * s), le_max_of_le_left hA, fun δ hδ z hz => ?_⟩
  let P := total z.2
  have hP₀ : 0 ≤ P.1 := (norm_nonneg P.2).trans hz.future.le
  have hP : P ∈ Metric.closedBall (0 : Four) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_of_nonneg hP₀]
    exact max_le hz.energyCeiling (hz.future.le.trans hz.energyCeiling)
  obtain ⟨hval, hder⟩ := h P hP
  obtain ⟨hT, hT'⟩ := lateLab_total_jet hδ.1 hz
  have hs := hf.contDiffAt (x := P)
  rw [pow_zero, div_one]
  refine ⟨hs.fun_comp z hT, hval.trans (le_max_left _ _), ?_⟩
  change ‖fderiv ℝ (f ∘ fun y : TreePoint r s => total y.2) z‖ ≤ _
  rw [((hs.differentiableAt (by norm_num)).hasFDerivAt.comp z
    (hT.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hder hT' (norm_nonneg _) hA).trans (le_max_right _ _))

private theorem lateLab_sqrt_bound {r s : ℕ} {f : TreePoint r s → ℝ}
    (hf : LateOrdinaryRealBound LateLabDomain f)
    (hfloor : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, LateLabDomain δ z → δ ≤ Real.sqrt (f z)) :
    LateOrdinaryRealBound LateLabDomain (fun z => Real.sqrt (f z)) := by
  obtain ⟨b, C, hC, h⟩ := hf
  refine ⟨b+1, 1+C, by positivity, fun δ hδ z hz => ?_⟩
  obtain ⟨hs, hv, hd⟩ := h δ hδ z hz
  have hroot := hfloor δ hδ z hz
  have hpos : 0 < f z := Real.sqrt_pos.mp (hδ.1.trans_le hroot)
  refine ⟨hs.sqrt hpos.ne', ?_, ?_⟩
  · have hval : Real.sqrt (f z) ≤ 1 + f z := by
      nlinarith only [Real.sq_sqrt hpos.le, sq_nonneg (Real.sqrt (f z) - 1)]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), add_div]
    have hv' : f z ≤ C/δ^b := by simpa only [Real.norm_of_nonneg hpos.le] using hv
    have hOne : (1 : ℝ) ≤ 1/δ^(b+1) :=
      (le_div_iff₀ (pow_pos hδ.1 _)).mpr (by
        simpa only [one_mul] using pow_le_one₀ hδ.1.le hδ.2 (n := b+1))
    exact hval.trans (add_le_add hOne (hv'.trans (lateTree_enlarge hδ hC (Nat.le_succ b))))
  · rw [fderiv_sqrt (hs.differentiableAt (by norm_num)) hpos.ne', norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (1/δ) * (C/δ^b) := mul_le_mul
        (div_le_div_of_nonneg_left zero_le_one hδ.1 (by linarith only [hroot, hδ.1]))
        hd (norm_nonneg _) (by positivity [hδ.1])
      _ = C/δ^(b+1) := by rw [div_mul_div_comm, one_mul, pow_succ, mul_comm δ]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (pow_nonneg hδ.1.le _)

private theorem lateLab_real_pow {r s : ℕ} {f : TreePoint r s → ℝ}
    (hf : LateOrdinaryRealBound LateLabDomain f) (n : ℕ) :
    LateOrdinaryRealBound LateLabDomain (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using lateOrdinary_real_const (S := LateLabDomain) 1
  | succ n ih => simpa only [pow_succ] using lateOrdinary_real_mul ih hf

private theorem lateLab_mass_bound (r s : ℕ) :
    LateOrdinaryRealBound LateLabDomain (fun z : TreePoint r s => invariantMass (total z.2)) := by
  have hf : ContDiff ℝ 1 (fun P : Four => -minkowski P P) := by
    refine contDiff_iff_contDiffAt.mpr fun P => ?_
    have h : ContDiffAt ℝ ∞ (fun P : Four => minkowski P P) P :=
      contDiffAt_minkowski contDiffAt_id contDiffAt_id
    exact (h.neg).of_le (by simp)
  exact lateLab_sqrt_bound (lateLab_total_comp_bound hf)
    (fun _ _ _ hz => hz.massFloor)

private def lateLabArgument {r s : ℕ} (z : TreePoint r s) : ℝ :=
  (invariantMass (total z.2))^2 / (total z.2).1

private theorem lateLab_argument_bound (r s : ℕ) :
    LateOrdinaryRealBound LateLabDomain (lateLabArgument (r := r) (s := s)) := by
  have hE : LateOrdinaryRealBound LateLabDomain (fun z : TreePoint r s => (total z.2).1) :=
    lateLab_total_comp_bound contDiff_fst
  have hi := lateOrdinary_inv hE fun δ hδ z hz => by
    rw [abs_of_nonneg ((norm_nonneg _).trans hz.future.le)]
    exact hz.massFloor.trans (mass_le_lab_energy _ hz.future)
  unfold lateLabArgument
  simpa only [div_eq_mul_inv] using lateOrdinary_real_mul (lateLab_real_pow (lateLab_mass_bound r s) 2) hi

private theorem lateLab_argument_floor {r s : ℕ} {δ : ℝ} {z : TreePoint r s} (hδ : 0 < δ)
    (hz : LateLabDomain δ z) : δ^2 ≤ lateLabArgument z := by
  have hE : 0 < (total z.2).1 := (norm_nonneg _).trans_lt hz.future
  apply (le_div_iff₀ hE).mpr
  exact (mul_le_of_le_one_right (sq_nonneg δ) hz.energyCeiling).trans
    (pow_le_pow_left₀ hδ.le hz.massFloor 2)

private theorem lateLab_symbol_bound (c : Constants) (ϑ : Cutoff) (r s : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ w t : ℝ, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z : TreePoint r s,
      LateLabDomain δ z →
      let f := fun y => lateRadialSymbol ϑ w (t/c.hbar) (lateLabArgument y)
      ContDiffAt ℝ 1 f z ∧ ‖f z‖ ≤ C/δ^b ∧ ‖fderiv ℝ f z‖ ≤ C/δ^b := by
  obtain ⟨A, hA, hSymbol⟩ := lateRadialSymbol_price ϑ
  obtain ⟨b, B, hB, hArgument⟩ := lateLab_argument_bound r s
  refine ⟨2+b, max A (A*B), le_max_of_le_left hA, fun w t δ hδ z hz => ?_⟩
  obtain ⟨hs, _, hd⟩ := hArgument δ hδ z hz
  let g := lateRadialSymbol ϑ w (t/c.hbar)
  obtain ⟨hg, h, _, _⟩ := hSymbol w (t/c.hbar)
  have hp := lateLab_argument_floor hδ.1 hz
  have hx : 0 < lateLabArgument z := (pow_pos hδ.1 2).trans_le hp
  have hOuter : ‖fderiv ℝ g (lateLabArgument z)‖ ≤ A/δ^2 := by
    rw [← norm_deriv_eq_norm_fderiv]
    apply (le_div_iff₀ (pow_pos hδ.1 2)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      (by simpa only [abs_of_pos hx] using (h (lateLabArgument z)).2)
  change ContDiffAt ℝ 1 (g ∘ lateLabArgument) z ∧ ‖g (lateLabArgument z)‖ ≤ _ ∧ _
  refine ⟨hg.contDiffAt.comp z hs, (h _).1.trans ((le_div_iff₀ (pow_pos hδ.1 _)).mpr
    ((mul_le_of_le_one_right hA (pow_le_one₀ hδ.1.le hδ.2)).trans (le_max_left _ _))), ?_⟩
  change ‖fderiv ℝ (g ∘ lateLabArgument) z‖ ≤ _
  rw [((hg.differentiable (by norm_num) _).hasFDerivAt.comp z
    (hs.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
  calc
    _ ≤ (A/δ^2) * (B/δ^b) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hOuter hd (norm_nonneg _) (div_nonneg hA (sq_nonneg δ)))
    _ = A*B/δ^(2+b) := by rw [div_mul_div_comm, pow_add]
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hδ.1.le _)

private def lateLabJacConstant (c : Constants) : ℝ :=
  Real.sqrt (((2 * Real.pi)^3 * 2) / c.hbar^3)

private theorem lateLab_jac_leg_eq (c : Constants) (k : Space3) :
    Real.sqrt ((2 * Real.pi)^3 * 2 * ‖k‖ / c.hbar^3) =
      lateLabJacConstant c * Real.sqrt ‖k‖ := by
  have hK : 0 ≤ ((2 * Real.pi)^3 * 2) / c.hbar^3 := by positivity [Real.pi_pos, c.quantum]
  rw [show (2 * Real.pi)^3 * 2 * ‖k‖ / c.hbar^3 =
    (((2 * Real.pi)^3 * 2) / c.hbar^3) * ‖k‖ by ring, Real.sqrt_mul hK]
  rfl

private theorem lateLab_jac_sqrt_floor {r s : ℕ} (a : PairIndex r s) {δ : ℝ} {z : TreePoint r s}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hz : LateLabDomain δ z) :
    δ ≤ Real.sqrt ‖lateTreeLeg a z‖ := by
  apply (Real.le_sqrt hδ.1.le (norm_nonneg _)).mpr
  exact (by nlinarith only [mul_nonneg hδ.1.le (sub_nonneg.mpr hδ.2)] : δ^2 ≤ δ).trans
    (hz.legFloor a)

private theorem lateLab_jac_bound (c : Constants) (r s : ℕ) :
    LateOrdinaryRealBound LateLabDomain (fun z : TreePoint r s => jac c z.1) := by
  unfold jac
  simp only [lateLab_jac_leg_eq]
  exact lateOrdinary_real_prod Finset.univ fun a _ =>
    lateOrdinary_real_mul (lateOrdinary_real_const (lateLabJacConstant c))
      (lateLab_sqrt_bound (lateLab_leg_bound (.inl a)) fun _ hδ _ hz =>
        lateLab_jac_sqrt_floor (.inl a) hδ hz)

private theorem lateLab_jac_inv_bound (c : Constants) (r s : ℕ) :
    LateOrdinaryRealBound LateLabDomain (fun z : TreePoint r s => (jac c z.2)⁻¹) := by
  unfold jac
  have he : (fun z : TreePoint r s =>
      (∏ i, Real.sqrt ((2 * Real.pi)^3 * 2 * ‖z.2 i‖ / c.hbar^3))⁻¹) =
      fun z => ∏ i, (lateLabJacConstant c)⁻¹ * (Real.sqrt ‖z.2 i‖)⁻¹ := by
    funext z
    simp only [lateLab_jac_leg_eq, ← Finset.prod_inv_distrib, mul_inv]
  rw [he]
  exact lateOrdinary_real_prod (S := LateLabDomain (r := r) (s := s)) Finset.univ fun a _ =>
    lateOrdinary_real_mul (lateOrdinary_real_const (lateLabJacConstant c)⁻¹)
      (lateOrdinary_inv
        (lateLab_sqrt_bound (lateLab_leg_bound (.inr a)) fun _ hδ _ hz =>
          lateLab_jac_sqrt_floor (.inr a) hδ hz)
        (fun _ hδ _ hz => by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact lateLab_jac_sqrt_floor (.inr a) hδ hz))

/-- Uniform Cartesian first-jet prices on the conserving laboratory domain. -/
theorem late_lab_weight_jet (c : Constants) (ϑ : Cutoff) (m l : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) 1, ∀ (p : Shell (2+m)) (q : Shell (2+l)),
      total p = total q → total q ∈ futureCone → (total q).1 ≤ 1 →
      δ ≤ invariantMass (total q) → (∀ a, δ ≤ ‖p a‖) → (∀ a, δ ≤ ‖q a‖) →
      ∀ w t : ℝ, let f := lateLabWeight c ϑ w t m l
      ContDiffAt ℝ 1 f (p,q) ∧ ‖f (p,q)‖ ≤ C/δ^b ∧ ‖fderiv ℝ f (p,q)‖ ≤ C/δ^b := by
  let S : ℝ → TreePoint (2+m) (2+l) → Prop := LateLabDomain
  let a : ℂ := -1/2
  have hConst : LateTreeBound S (fun _ _ => a) :=
    lateTree_constant (norm_nonneg a) (fun _ _ => le_rfl)
  have hM := lateOrdinary_ofReal_bound.mpr (lateLab_real_pow (lateLab_mass_bound (2+m) (2+l)) (2*m))
  have hj := lateOrdinary_ofReal_bound.mpr (lateLab_jac_bound c (2+m) (2+l))
  have hji := lateOrdinary_ofReal_bound.mpr (lateLab_jac_inv_bound c (2+m) (2+l))
  let F (z : TreePoint (2+m) (2+l)) : ℂ :=
    a * ((invariantMass (total z.2)^(2*m) : ℝ) : ℂ) *
      (jac c z.1 : ℂ) * (((jac c z.2)⁻¹ : ℝ) : ℂ)
  have hF : LateTreeBound S (fun _ z => F z) :=
    lateTree_mul (lateTree_mul (lateTree_mul hConst hM) hj) hji
  obtain ⟨b, B, hB, hSymbol⟩ := lateLab_symbol_bound c ϑ (2+m) (2+l)
  obtain ⟨d, D, hD, hStatic⟩ := hF
  refine ⟨b+d, B*D+B*D, by positivity, fun δ hδ p q hcon hfuture hE hmass hp hq w t => ?_⟩
  let z : TreePoint (2+m) (2+l) := (p,q)
  have hz : LateLabDomain δ z := by
    refine ⟨hcon, hfuture, hE, hmass, ?_⟩
    rintro (i | j)
    · exact hp i
    · exact hq j
  let g (y : TreePoint (2+m) (2+l)) := lateRadialSymbol ϑ w (t/c.hbar) (lateLabArgument y)
  have he : lateLabWeight c ϑ w t m l = fun y => g y * F y := by
    funext y
    simp only [lateLabWeight, g, F, lateLabArgument, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  obtain ⟨hgs, hgv, hgd⟩ := hSymbol w t δ hδ z hz
  obtain ⟨hFs, hFv, hFd⟩ := hStatic δ hδ z hz
  have hgSmooth : ContDiffAt ℝ 1 g z := hgs
  change ContDiffAt ℝ 1 (lateLabWeight c ϑ w t m l) z ∧
    ‖lateLabWeight c ϑ w t m l z‖ ≤ _ ∧ ‖fderiv ℝ (lateLabWeight c ϑ w t m l) z‖ ≤ _
  rw [he]
  have hPrice : (B/δ^b) * (D/δ^d) = B*D/δ^(b+d) := by rw [div_mul_div_comm, pow_add]
  have hBδ : 0 ≤ B/δ^b := div_nonneg hB (pow_nonneg hδ.1.le _)
  refine ⟨hgSmooth.mul hFs, ?_, ?_⟩
  · rw [norm_mul, add_div]
    exact ((mul_le_mul hgv hFv (norm_nonneg _) hBδ).trans_eq hPrice).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hB hD) (pow_nonneg hδ.1.le _)))
  · rw [fderiv_fun_mul (hgSmooth.differentiableAt (by norm_num)) (hFs.differentiableAt (by norm_num)),
      add_div]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    apply add_le_add
    · exact (mul_le_mul hgv hFd (norm_nonneg _) hBδ).trans_eq hPrice
    · rw [mul_comm]
      exact (mul_le_mul hgd hFv (norm_nonneg _) hBδ).trans_eq hPrice

end QG.Scalar.Scattering
