import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptTensorCoreUpper
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWhiteGram

/-! The lower cost of the literal tensor-marked mixed kernel on the inner core. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.ReceiptTensorCoreLower

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson
open ReceiptFarTensorWickSymbol (TensorIndex markedContraction markedEntry_factor screenedFactor)
open ReceiptTensorCoreUpper (coreMask coreMarkedContraction_square)

private abbrev Coeff := TensorIndex → ℂ

private def symmetricCoeff : Submodule ℝ Coeff where
  carrier := {v | ∀ i j, v (i,j) = v (j,i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hv hw i j => by simp only [Pi.add_apply, hv i j, hw i j]
  smul_mem' := fun r v hv i j => by simp only [Pi.smul_apply, hv i j]

/-- The numerator after using the marked tensor's transversality. -/
def tensorQuadratic (v : TensorIndex → ℂ) (k : Space3) : ℂ :=
  ∑ i, ∑ j, v (i,j) * (k i * k j : ℝ)

private theorem tensorQuadratic_continuous :
    Continuous (fun p : Coeff × Space3 => tensorQuadratic p.1 p.2) := by
  have hk (i : Axis) : Continuous (fun k : Space3 => k i) := PiLp.continuous_apply 2 _ i
  unfold tensorQuadratic
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply (i,j)).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (((hk i).comp continuous_snd).mul ((hk j).comp continuous_snd)))

/-- The closed inner radial annulus. It lies strictly in the doubled core
when the marked momentum is small enough. -/
def innerAnnulus (Q : ℝ) : Set Space3 :=
  {k | 5 * Q / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 7 * Q / 4}

private theorem innerAnnulus_compact (Q : ℝ) : IsCompact (innerAnnulus Q) := by
  have hS : IsClosed (innerAnnulus Q) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : Space3) (7 * Q / 4)).of_isClosed_subset hS fun k hk =>
    mem_closedBall_zero_iff.mpr hk.2

private def innerOpen : Set Space3 := {k | 5 / 4 < ‖k‖ ∧ ‖k‖ < 7 / 4}

private theorem innerOpen_open : IsOpen innerOpen :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem innerOpen_subset : innerOpen ⊆ innerAnnulus 1 := by
  intro k hk
  simpa [innerAnnulus] using And.intro hk.1.le hk.2.le

private theorem axis_coord (i j : Axis) : axis i j = if j = i then 1 else 0 := by
  simp [axis, EuclideanSpace.single]

private theorem axis_norm_one (i : Axis) : ‖axis i‖ = 1 := by simp [axis]

private theorem axis_pair_mem (i j : Axis) (hij : i ≠ j) : axis i + axis j ∈ innerOpen := by
  have ho : ⟪axis i, axis j⟫_ℝ = 0 := by
    rw [axis, EuclideanSpace.inner_single_left]
    simp [axis_coord, hij]
  have hs : ‖axis i + axis j‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, axis_norm_one, axis_norm_one, ho]
    norm_num
  change 5 / 4 < ‖axis i + axis j‖ ∧ ‖axis i + axis j‖ < 7 / 4
  constructor <;> nlinarith [norm_nonneg (axis i + axis j)]

private theorem tensorQuadratic_eq_zero_on_core {v : Coeff}
    (hv : ∀ i j, v (i,j) = v (j,i)) (h : ∀ k ∈ innerOpen, tensorQuadratic v k = 0) :
    v = 0 := by
  have hdiag (i : Axis) : v (i,i) = 0 := by
    have hi : (3 / 2 : ℝ) • axis i ∈ innerOpen := by
      change 5 / 4 < ‖(3 / 2 : ℝ) • axis i‖ ∧ ‖(3 / 2 : ℝ) • axis i‖ < 7 / 4
      rw [norm_smul, axis_norm_one, mul_one]
      norm_num
    have he := h _ hi
    have hc (j : Axis) : ((3 / 2 : ℝ) • axis i) j = if j = i then 3 / 2 else 0 := by
      simp [PiLp.smul_apply, axis_coord, mul_ite]
    simp only [tensorQuadratic, hc] at he
    have hrow (a : Axis) :
        (∑ b, v (a,b) * (↑((if a = i then (3 / 2 : ℝ) else 0) *
          (if b = i then 3 / 2 else 0)) : ℂ)) =
          if a = i then v (i,i) * ((3 / 2 : ℂ) * (3 / 2)) else 0 := by
      by_cases ha : a = i
      · subst a
        simp only [ite_true, mul_ite, mul_zero, apply_ite Complex.ofReal, Complex.ofReal_zero,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat]
      · simp [ha]
    rw [show (∑ a, ∑ b, v (a,b) * (↑((if a = i then (3 / 2 : ℝ) else 0) *
          (if b = i then 3 / 2 else 0)) : ℂ)) = _ from Finset.sum_congr rfl (fun a _ => hrow a)] at he
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  ext a
  obtain ⟨i,j⟩ := a
  change v (i,j) = 0
  by_cases hij : i = j
  · subst j
    exact hdiag i
  have hp := h _ (axis_pair_mem i j hij)
  have hc (k : Axis) : (axis i + axis j) k = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    simp [PiLp.add_apply, axis_coord]
  have hrow (d : Axis) :
      (∑ b, v (d,b) * ((axis i + axis j) d * (axis i + axis j) b : ℝ)) =
      (v (d,i) + v (d,j)) * (↑((if d = i then (1 : ℝ) else 0) + (if d = j then 1 else 0)) : ℂ) := by
    let u := axis i + axis j
    have hm (b : Axis) : v (d,b) * (u d * u b : ℝ) = (v (d,b) * (u b : ℝ)) * (u d : ℝ) := by
      push_cast
      ring
    change (∑ b, v (d,b) * (u d * u b : ℝ)) = _
    simp_rw [hm, ← Finset.sum_mul]
    rw [show u d = _ from hc d]
    congr 1
    simp only [u, hc, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero,
      Complex.ofReal_one, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [tensorQuadratic, hrow, Complex.ofReal_add, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one, mul_add, mul_ite, mul_zero, mul_one,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdiag,
    zero_add, add_zero, hv j i] at hp
  linear_combination hp / 2

private def quadraticMass (v : Coeff) : ℝ :=
  ∫ k in innerAnnulus 1, ‖tensorQuadratic v k‖ ^ 2

private theorem quadraticMass_integrable (v : Coeff) (Q : ℝ) :
    IntegrableOn (fun k => ‖tensorQuadratic v k‖ ^ 2) (innerAnnulus Q) := by
  have hc : Continuous (fun k => ‖tensorQuadratic v k‖ ^ 2) :=
    (tensorQuadratic_continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2
  exact hc.continuousOn.integrableOn_compact (innerAnnulus_compact Q)

private theorem quadraticMass_continuous : Continuous quadraticMass :=
  continuous_parametric_integral_of_continuous (μ := volume)
    (tensorQuadratic_continuous.norm.pow 2) (innerAnnulus_compact 1)

private theorem quadraticMass_pos {v : Coeff}
    (hv : ∀ i j, v (i,j) = v (j,i)) (hne : v ≠ 0) :
    0 < quadraticMass v := by
  apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
  intro hz
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (quadraticMass_integrable v 1)).mp hz.symm
  have he : tensorQuadratic v =ᵐ[(volume : Measure Space3).restrict innerOpen] (fun _ => 0) := by
    refine ae_mono (Measure.restrict_mono innerOpen_subset le_rfl) (ha.mono fun k hk => ?_)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  have hc : Continuous (tensorQuadratic v) :=
    tensorQuadratic_continuous.comp (continuous_const.prodMk continuous_id)
  exact hne (tensorQuadratic_eq_zero_on_core hv
    (Measure.eqOn_open_of_ae_eq he innerOpen_open hc.continuousOn continuousOn_const))

private theorem quadraticMass_smul (a : ℝ) (v : Coeff) :
    quadraticMass (a • v) = a ^ 2 * quadraticMass v := by
  have he (k : Space3) : tensorQuadratic (a • v) k = (a : ℂ) * tensorQuadratic v k := by
    simp [tensorQuadratic, Complex.real_smul, Finset.mul_sum, mul_assoc]
  simp_rw [quadraticMass, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul]

/-- Uniform angular coercivity for every complex symmetric tensor. Compactness
of the finite-dimensional unit sphere supplies a strictly positive constant. -/
theorem innerAnnulus_tensor_coercive :
    ∃ A > 0, ∀ v : TensorIndex → ℂ, (∀ i j, v (i,j) = v (j,i)) →
      A * ∑ a, ‖v a‖ ^ 2 ≤ ∫ k in innerAnnulus 1, ‖tensorQuadratic v k‖ ^ 2 := by
  let S := sphere (0 : symmetricCoeff) 1
  have hS : S.Nonempty := by
    let v : symmetricCoeff := ⟨fun _ => 1, fun _ _ => rfl⟩
    refine ⟨v, ?_⟩
    change dist (fun _ : TensorIndex => (1 : ℂ)) 0 = 1
    rw [dist_zero_right, pi_norm_const]
    exact norm_one
  have hc : Continuous (fun v : symmetricCoeff => quadraticMass v.val) :=
    quadraticMass_continuous.comp continuous_subtype_val
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : symmetricCoeff) 1).exists_isMinOn hS hc.continuousOn
  have hp : 0 < quadraticMass w.val := by
    refine quadraticMass_pos w.property fun hz => ?_
    have hw' : ‖w‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using hw
    have hz' : w = 0 := Subtype.ext hz
    simp [hz'] at hw'
  let N : ℝ := Fintype.card TensorIndex
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨quadraticMass w.val / N, div_pos hp hN, ?_⟩
  intro v hv
  by_cases hz : v = 0
  · simp [hz, tensorQuadratic]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let u : symmetricCoeff := ‖v‖⁻¹ • ⟨v, hv⟩
  have hu : u ∈ S := by
    rw [show S = sphere (0 : symmetricCoeff) 1 by rfl, mem_sphere, dist_zero_right]
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  have hm : quadraticMass w.val ≤ quadraticMass u.val := hmin hu
  have hsc : quadraticMass w.val * ‖v‖ ^ 2 ≤ quadraticMass v := by
    change quadraticMass w.val ≤ quadraticMass (‖v‖⁻¹ • v) at hm
    rw [quadraticMass_smul, inv_pow] at hm
    simpa only [mul_comm (‖v‖ ^ 2)] using (le_inv_mul_iff₀ (sq_pos_of_ne_zero hn)).mp hm
  have hSum : (∑ a, ‖v a‖ ^ 2) ≤ N * ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : TensorIndex, ‖v‖ ^ 2 := Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v a) 2
      _ = _ := by simp [N]
  change _ ≤ quadraticMass v
  refine (mul_le_mul_of_nonneg_left hSum (div_nonneg hp.le hN.le)).trans ?_
  convert hsc using 1
  field_simp


open private radius scale weight_eq radial_sum_plateau radialTerm weightTerm rho_mem
  from QG.Boson.Dyadic

/-- The exact dyadic weight is one when every nonzero summand sees all
three legs beyond the logarithmic step threshold. -/
theorem weight_plateau_log (cut : ShearCut) (p : Shell 3)
    (hpos : 0 < radius p) (hstart : (2 : ℝ) ^ cut.first * radius p ≤ 1)
    (hleg : ∀ i, 4 * radius p ≤ Real.sqrt (Real.log (2 + (2 * radius p)⁻¹)) * ‖p i‖) :
    cut.weight p = 1 := by
  rw [weight_eq, ← radial_sum_plateau cut hpos hstart]
  congr 1
  funext j
  by_cases hj : radialTerm cut (radius p) j = 0
  · simp [weightTerm, hj]
  have hs : 0 < scale cut j := by unfold scale; positivity
  have hlo : (1 / 2 : ℝ) < scale cut j * radius p := (rho_mem cut hj).1
  have hscale : (2 * radius p)⁻¹ ≤ scale cut j := by
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < 2 * radius p)).mpr
    nlinarith
  have hlog : Real.sqrt (Real.log (2 + (2 * radius p)⁻¹)) ≤
      Real.sqrt (Real.log (2 + scale cut j)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (add_le_add_right hscale _))
  have hμ (i : Fin 3) :
      cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖p i‖) = 1 := by
    apply cut.step.2.2
    calc
      2 ≤ 4 * (scale cut j * radius p) := by linarith
      _ = scale cut j * (4 * radius p) := by ring
      _ ≤ scale cut j * (Real.sqrt (Real.log (2 + (2 * radius p)⁻¹)) * ‖p i‖) :=
        mul_le_mul_of_nonneg_left (hleg i) hs.le
      _ ≤ scale cut j * (Real.sqrt (Real.log (2 + scale cut j)) * ‖p i‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (norm_nonneg _)) hs.le
      _ = _ := by ring
  simp only [weightTerm, hμ, Finset.prod_const_one, mul_one]

private theorem partner_core {M Q : ℝ} (hpos : 0 < Q) (hQ : 8 * M ≤ Q) {t k : Space3}
    (ht : ‖t‖ ≤ M) (hk : k ∈ innerAnnulus Q) :
    Q < ‖-t-k‖ ∧ ‖-t-k‖ < 2 * Q := by
  have ha := norm_add_le (-t-k) t
  rw [show -t-k+t = -k by abel, norm_neg] at ha
  have hb := norm_sub_le (-t) k
  rw [norm_neg] at hb
  change 5 * Q / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 7 * Q / 4 at hk
  constructor <;> linarith [hk.1, hk.2, norm_nonneg t]

/-- Explicit length and logarithmic conditions making the literal
dyadic cutoff equal one on the inner test annulus. -/
theorem weight_eq_one_on_inner (cut : ShearCut) {L δ M Q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hQ : 0 < Q) (hM : 8 * M ≤ Q)
    (hstart : (2 : ℝ) ^ cut.first * (3 * Q / L) ≤ 1)
    (hlog : 12 * Q ≤ δ * Real.sqrt (Real.log (2 + L / (6 * Q))))
    {t k : Space3} (ht : δ ≤ ‖t‖ ∧ ‖t‖ ≤ M) (hk : k ∈ innerAnnulus Q) :
    cut.weight (fun j => L⁻¹ • (![t,k,-t-k] : Shell 3) j) = 1 := by
  let p (j : Fin 3) : Space3 := L⁻¹ • (![t,k,-t-k] : Shell 3) j
  have hpartner := partner_core hQ hM ht.2 hk
  have hk' : 5 * Q / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 7 * Q / 4 := hk
  have hP (j : Fin 3) : ‖p j‖ = L⁻¹ * ‖(![t,k,-t-k] : Shell 3) j‖ := by
    simp only [p, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  have hSq : (radius p) ^ 2 = ∑ j, ‖p j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpos : 0 < radius p := by
    unfold radius
    apply Real.sqrt_pos.mpr
    rw [Fin.sum_univ_three]
    have h0 : 0 < ‖p 0‖ := by rw [hP]; change 0 < L⁻¹ * ‖t‖; exact mul_pos (inv_pos.mpr hL) (hδ.trans_le ht.1)
    positivity
  have hR : radius p ≤ 3 * Q / L := by
    apply (sq_le_sq₀ hpos.le (by positivity)).mp
    rw [hSq, Fin.sum_univ_three, hP, hP, hP]
    change (L⁻¹ * ‖t‖)^2 + (L⁻¹ * ‖k‖)^2 + (L⁻¹ * ‖-t-k‖)^2 ≤ _
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, div_pow, div_eq_mul_inv, ← inv_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have ht' : ‖t‖ ≤ Q := by linarith [ht.2]
    have hk'' : ‖k‖ ≤ 2 * Q := by linarith [hk'.2]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht' 2,
      pow_le_pow_left₀ (norm_nonneg _) hk'' 2,
      pow_le_pow_left₀ (norm_nonneg _) hpartner.2.le 2]
  refine weight_plateau_log cut p hpos
    ((mul_le_mul_of_nonneg_left hR (by positivity)).trans hstart) ?_
  intro j
  have hδj : δ / L ≤ ‖p j‖ := by
    rw [hP, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
    fin_cases j
    · exact ht.1
    · change δ ≤ ‖k‖
      linarith [ht.1, ht.2, hk'.1]
    · change δ ≤ ‖-t-k‖
      linarith [ht.1, ht.2, hpartner.1]
  have hinv : L / (6 * Q) ≤ (2 * radius p)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * radius p)).mpr
    calc
      _ ≤ L / (6 * Q) * (2 * (3 * Q / L)) := by gcongr
      _ = 1 := by field_simp; norm_num
  have hlg : Real.sqrt (Real.log (2 + L / (6 * Q))) ≤
      Real.sqrt (Real.log (2 + (2 * radius p)⁻¹)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (add_le_add_right hinv _))
  calc
    4 * radius p ≤ 4 * (3 * Q / L) := by gcongr
    _ = (12 * Q) / L := by ring
    _ ≤ δ * Real.sqrt (Real.log (2 + L / (6 * Q))) / L :=
      div_le_div_of_nonneg_right hlog hL.le
    _ = Real.sqrt (Real.log (2 + L / (6 * Q))) * (δ / L) := by ring
    _ ≤ _ := mul_le_mul hlg hδj (by positivity) (Real.sqrt_nonneg _)


private theorem tensorQuadratic_scale (v : Coeff) (Q : ℝ) (k : Space3) :
    tensorQuadratic v (Q • k) = (Q : ℂ) ^ 2 * tensorQuadratic v k := by
  unfold tensorQuadratic
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The homogeneous numerator and the three-dimensional Jacobian give
the exact seventh power of the comoving annulus scale. -/
theorem innerAnnulus_tensor_scale (v : TensorIndex → ℂ) {Q : ℝ} (hQ : 0 < Q) :
    (∫ k in innerAnnulus Q, ‖tensorQuadratic v k‖ ^ 2) =
      Q ^ 7 * (∫ k in innerAnnulus 1, ‖tensorQuadratic v k‖ ^ 2) := by
  let G (Q : ℝ) := (innerAnnulus Q).indicator (fun k => ‖tensorQuadratic v k‖ ^ 2)
  have hAnn (k : Space3) : Q • k ∈ innerAnnulus Q ↔ k ∈ innerAnnulus 1 := by
    change (5 * Q / 4 ≤ ‖Q • k‖ ∧ ‖Q • k‖ ≤ 7 * Q / 4) ↔
      (5 * 1 / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 7 * 1 / 4)
    rw [norm_smul, Real.norm_of_nonneg hQ.le, mul_one, mul_one,
      show 5 * Q / 4 = Q * (5 / 4) by ring, show 7 * Q / 4 = Q * (7 / 4) by ring,
      mul_le_mul_iff_right₀ hQ, mul_le_mul_iff_right₀ hQ]
  have he (k : Space3) : G Q (Q • k) = Q ^ 4 * G 1 k := by
    by_cases hk : k ∈ innerAnnulus 1
    · dsimp only [G]
      rw [indicator_of_mem ((hAnn k).mpr hk), indicator_of_mem hk, tensorQuadratic_scale,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hQ.le, mul_pow]
      ring
    · have hk' : Q • k ∉ innerAnnulus Q := fun h => hk ((hAnn k).mp h)
      simp [G, hk, hk']
  have hj := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3) (G Q) Q (hR := hQ.le)
  rw [show Module.finrank ℝ Space3 = 3 by simp [Space3], smul_eq_mul] at hj
  simp_rw [he, integral_const_mul] at hj
  simp only [G, integral_indicator (innerAnnulus_compact _).isClosed.measurableSet] at hj
  change _ = Q ^ 7 * (∫ k in innerAnnulus 1, ‖tensorQuadratic v k‖ ^ 2)
  have hm := congrArg (fun r : ℝ => Q^3 * r) hj
  have hc (x : ℝ) : Q^3 * ((Q^3)⁻¹ * x) = x := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hQ.ne'), one_mul]
  rw [hc] at hm
  calc
    _ = Q ^ 3 * (Q ^ 4 * (∫ k in innerAnnulus 1, ‖tensorQuadratic v k‖ ^ 2)) := hm.symm
    _ = _ := by ring

open ReceiptFarWickSymbol (markedPlane_pair dyadicFactor)
open ReceiptWickExteriorSlice (screenedRatio)
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

/-- The smaller scalar core from the two-core comparison. -/
def scalarCore (Q : ℝ) : Set Space3 := {k | Q < ‖k‖ ∧ ‖k‖ < 2 * Q}

private theorem scalarCore_measurable (Q : ℝ) : MeasurableSet (scalarCore Q) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

private def matrixAt (f : Amp) (t : Space3) : Coeff := fun a => f t (tt a.1 a.2)

/-- The literal tensor-marked kernel restricted to the two smaller
scalar cores and the marked lower band. -/
def coreKernel (c : Constants) (cut : ShearCut) (L δ Q : ℝ) (f : Amp)
    (p : Space3 × Space3) : ℂ :=
  (coreMask δ Q (scalarCore Q) (scalarCore Q)).indicator
    (fun p => markedContraction c cut L (fun a t => matrixAt f t a) p.1 p.2) p

private theorem markedContraction_formula (c : Constants) (cut : ShearCut)
    {L : ℝ} (hL : 0 < L) (f : Amp) (k l : Space3) :
    markedContraction c cut L (fun a t => matrixAt f t a) k l =
      -((mixedNormalization c / L *
        cut.weight (fun j => L⁻¹ • (![-k-l,k,l] : Shell 3) j)) : ℝ) *
        tensorQuadratic (matrixAt f (-k-l)) k /
        (Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) * (‖k‖ + ‖l‖ + ‖-k-l‖) : ℝ) := by
  unfold markedContraction tensorQuadratic
  simp_rw [markedEntry_factor c cut hL, screenedFactor, dyadicFactor, markedPlane_pair,
    screenedRatio, Fintype.sum_prod_type]
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem normalization_pos (c : Constants) : 0 < mixedNormalization c := by
  have hκ := QG.Geometry.kappa_pos c
  have hh := c.quantum
  unfold mixedNormalization
  positivity

/-- On the interior fiber the cutoff is exactly one, and the denominator
cannot cost more than a fixed coefficient times `L² Q⁴` in the square. -/
theorem coreKernel_inner_pointwise (c : Constants) (cut : ShearCut)
    {L δ M Q : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hQ : 0 < Q) (hM : 8 * M ≤ Q)
    (hstart : (2 : ℝ) ^ cut.first * (3 * Q / L) ≤ 1)
    (hlog : 12 * Q ≤ δ * Real.sqrt (Real.log (2 + L / (6 * Q))))
    {t k : Space3} (ht : δ ≤ ‖t‖ ∧ ‖t‖ ≤ M) (hk : k ∈ innerAnnulus Q) (f : Amp) :
    ((mixedNormalization c)^2 / (100 * M * L ^ 2 * Q ^ 4)) *
      ‖tensorQuadratic (matrixAt f t) k‖ ^ 2 ≤ ‖coreKernel c cut L δ Q f (k,-t-k)‖ ^ 2 := by
  have hpartner := partner_core hQ hM ht.2 hk
  have hk' : 5 * Q / 4 ≤ ‖k‖ ∧ ‖k‖ ≤ 7 * Q / 4 := hk
  have hkCore : k ∈ scalarCore Q := by
    change Q < ‖k‖ ∧ ‖k‖ < 2 * Q
    constructor <;> linarith [hk'.1, hk'.2]
  have hmark : -k-(-t-k) = t := by abel
  have hm : (k,-t-k) ∈ coreMask δ Q (scalarCore Q) (scalarCore Q) := by
    change ((δ ≤ ‖-k-(-t-k)‖ ∧ (Q / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 3 * Q) ∧
      (Q / 2 ≤ ‖-t-k‖ ∧ ‖-t-k‖ ≤ 3 * Q)) ∧
      k ∈ scalarCore Q ∧ -t-k ∈ scalarCore Q)
    rw [hmark]
    exact ⟨⟨ht.1, ⟨by linarith [hk'.1], by linarith [hk'.2]⟩,
      ⟨by linarith [hpartner.1], by linarith [hpartner.2]⟩⟩, hkCore, hpartner⟩
  have hMpos : 0 < M := hδ.trans_le (ht.1.trans ht.2)
  have hD : 0 < Real.sqrt (‖k‖ * ‖-t-k‖ * ‖t‖) * (‖k‖ + ‖-t-k‖ + ‖t‖) := by
    have htk := hδ.trans_le ht.1
    have hkk : 0 < ‖k‖ := by linarith [hk'.1]
    have hlk : 0 < ‖-t-k‖ := hQ.trans hpartner.1
    positivity
  have hS : ‖k‖ + ‖-t-k‖ + ‖t‖ ≤ 5 * Q := by linarith [hk'.2, hpartner.2, ht.2]
  have hDen : (Real.sqrt (‖k‖ * ‖-t-k‖ * ‖t‖) * (‖k‖ + ‖-t-k‖ + ‖t‖)) ^ 2 ≤
      100 * M * Q ^ 4 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (2 * Q * (2 * Q) * M) * (5 * Q)^2 :=
        mul_le_mul (mul_le_mul (mul_le_mul (by linarith [hk'.2]) hpartner.2.le
          (norm_nonneg _) (by positivity)) ht.2 (norm_nonneg _) (by positivity))
          (pow_le_pow_left₀ (by positivity) hS 2) (by positivity) (by positivity)
      _ = _ := by ring
  unfold coreKernel
  rw [indicator_of_mem hm, markedContraction_formula c cut hL, hmark,
    weight_eq_one_on_inner cut hL hδ hQ hM hstart hlog ht hk, mul_one,
    norm_div, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (normalization_pos c).le hL.le),
    Real.norm_of_nonneg hD.le, div_pow, mul_pow]
  calc
    _ = ((mixedNormalization c / L)^2 * ‖tensorQuadratic (matrixAt f t) k‖ ^ 2) /
        (100 * M * Q ^ 4) := by field_simp
    _ ≤ _ := by
      simpa only [div_pow] using div_le_div_of_nonneg_left
        (show 0 ≤ (mixedNormalization c / L)^2 * ‖tensorQuadratic (matrixAt f t) k‖ ^ 2 by positivity)
        (sq_pos_of_pos hD) hDen


private def tensorMass (f : Amp) (t : Space3) : ℝ :=
  ∑ a : TensorIndex, ‖matrixAt f t a‖ ^ 2

private theorem tensorMass_integrable {f : Amp} (hf : Amplitude f) :
    Integrable (tensorMass f) volume := by
  exact integrable_finsetSum _ fun a _ => (hf.1 (tt a.1 a.2)).integrable_norm_pow (by norm_num)

private theorem tensorMass_norm {f : Amp} (hf : Amplitude f)
    (hSc : (fun k => f k sc) =ᵐ[volume] (fun _ => 0)) :
    (∫ t, tensorMass f t) = normAmp f ^ 2 := by
  have h0 : (∫ k, ‖f k sc‖ ^ 2) = 0 := integral_eq_zero_of_ae (hSc.mono fun k hk => by simp [hk])
  have he : (pairAmp f f).re = ∑ j : Component, ∫ k, ‖f k j‖ ^ 2 := by
    change RCLike.re (∫ k, ∑ j, conj (f k j) * f k j) = _
    rw [← integral_re (amplitude_integrable hf hf)]
    simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
    exact integral_finsetSum _ fun j _ => (hf.1 j).integrable_norm_pow (by norm_num)
  rw [normAmp, he, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  simp only [tensorMass, matrixAt, integral_finsetSum _ (fun (a : TensorIndex) _ =>
    (hf.1 (tt a.1 a.2)).integrable_norm_pow (by norm_num)), Fintype.sum_sum_type, Fintype.sum_unique]
  change (∑ a : TensorIndex, ∫ t, ‖f t (tt a.1 a.2)‖ ^ 2) =
    (∑ a : TensorIndex, ∫ t, ‖f t (Sum.inl a)‖ ^ 2) + ∫ t, ‖f t sc‖ ^ 2
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun ⟨_,_⟩ _ => rfl

/-- The literal screened mixed coefficient costs at least
`C Q³/L²` times the marked tensor norm squared in the squared Hilbert--Schmidt
norm on the two smaller scalar cores. The frequency, upper mark edge and
dyadic hypotheses are explicit. -/
theorem coreKernel_square_lower {δ M : ℝ} (hδ : 0 < δ) (hMpos : 0 < M) (c : Constants) :
    ∃ C > 0, ∀ (cut : ShearCut) {L Q : ℝ}, 0 < L → 0 < Q → 8 * M ≤ Q →
      (2 : ℝ) ^ cut.first * (3 * Q / L) ≤ 1 →
      12 * Q ≤ δ * Real.sqrt (Real.log (2 + L / (6 * Q))) →
      ∀ (f : Amp), Amplitude f →
      ((fun t => f t sc) =ᵐ[volume] (fun _ => 0)) →
      (∀ᵐ t ∂(volume : Measure Space3), ¬(δ ≤ ‖t‖ ∧ ‖t‖ ≤ M) →
        ∀ a : TensorIndex, f t (tt a.1 a.2) = 0) →
      MemLp (coreKernel c cut L δ Q f) 2 volume ∧
      C * Q ^ 3 / L ^ 2 * normAmp f ^ 2 ≤ ∫ p, ‖coreKernel c cut L δ Q f p‖ ^ 2 := by
  obtain ⟨A, hA, hAngular⟩ := innerAnnulus_tensor_coercive
  obtain ⟨B, _, hUpper⟩ := coreMarkedContraction_square hδ c
  have hN := normalization_pos c
  let C := (mixedNormalization c)^2 * A / (100 * M)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro cut L Q hL hQ hM hstart hlog f hf hSc hSupp
  let K := coreKernel c cut L δ Q f
  have hKLp : MemLp K 2 volume :=
    (hUpper cut hL hQ (scalarCore_measurable Q) (scalarCore_measurable Q) f hf).1
  refine ⟨hKLp, ?_⟩
  let T (p : Space3 × Space3) := (p.2, -p.1-p.2)
  have hT : MeasurePreserving T volume volume := plane_pair 1 2 (by decide)
  let D := (mixedNormalization c)^2 / (100 * M * L ^ 2 * Q ^ 4)
  have hD : 0 < D := by dsimp [D]; positivity
  let G (p : Space3 × Space3) :=
    (innerAnnulus Q).indicator (fun k => ‖tensorQuadratic (matrixAt f p.1) k‖ ^ 2) p.2
  have hGmeas : AEStronglyMeasurable G volume := by
    have hm (a : TensorIndex) :
        AEStronglyMeasurable (fun p : Space3 × Space3 => matrixAt f p.1 a) volume :=
      (hf.1 (tt a.1 a.2)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hP : AEStronglyMeasurable (fun p : Space3 × Space3 =>
        tensorQuadratic (matrixAt f p.1) p.2) volume := by
      unfold tensorQuadratic
      have hk (i : Axis) : Continuous (fun p : Space3 × Space3 => p.2 i) :=
        (PiLp.continuous_apply 2 _ i).comp continuous_snd
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      have hkj : Continuous (fun p : Space3 × Space3 => (↑(p.2 i * p.2 j) : ℂ)) :=
        Complex.continuous_ofReal.comp ((hk i).mul (hk j))
      exact (hm (i,j)).mul hkj.aestronglyMeasurable
    exact (hP.norm.pow 2).indicator ((innerAnnulus_compact Q).isClosed.measurableSet.preimage measurable_snd)
  have hLe : ∀ᵐ p ∂(volume : Measure (Space3 × Space3)), D * G p ≤ ‖K (T p)‖ ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hSupp] with p hp
    by_cases hk : p.2 ∈ innerAnnulus Q
    · by_cases ht : δ ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ M
      · simpa only [G, indicator_of_mem hk] using
          coreKernel_inner_pointwise c cut hL hδ hQ hM hstart hlog ht hk f
      · have hz (i j : Axis) : f p.1 (tt i j) = 0 := hp ht (i,j)
        simp [G, hk, tensorQuadratic, matrixAt, hz]
    · simp [G, hk]
  have hKsq : Integrable (fun p => ‖K (T p)‖ ^ 2) volume :=
    hT.integrable_comp_of_integrable (hKLp.integrable_norm_pow (by norm_num))
  have hGInt : Integrable (fun p => D * G p) volume := by
    refine hKsq.mono' (hGmeas.const_mul _) (hLe.mono fun p hp => ?_)
    have hn : 0 ≤ G p := indicator_nonneg (fun _ _ => sq_nonneg _) _
    simpa only [Real.norm_of_nonneg (mul_nonneg hD.le hn)] using hp
  have hG : Integrable G volume := by
    have h := hGInt.const_mul D⁻¹
    refine h.congr (Eventually.of_forall fun p => ?_)
    change D⁻¹ * (D * G p) = G p
    rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
  have hCompare := integral_mono_ae hGInt hKsq hLe
  rw [integral_const_mul, plane_integral_comp (G := fun p => ‖K p‖ ^ 2) hT (hKLp.aestronglyMeasurable.norm.pow 2)] at hCompare
  have hFubini : (∫ p, G p) = ∫ t, ∫ k in innerAnnulus Q,
      ‖tensorQuadratic (matrixAt f t) k‖ ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod G (by simpa only [Measure.volume_eq_prod] using hG)]
    simp only [G, integral_indicator (innerAnnulus_compact Q).isClosed.measurableSet]
  have hMass : (∫ t, Q ^ 7 * (A * tensorMass f t)) ≤ ∫ p, G p := by
    rw [hFubini]
    have hi : Integrable (fun t => ∫ k, G (t,k)) volume :=
      (show Integrable G ((volume : Measure Space3).prod volume) by
        simpa only [Measure.volume_eq_prod] using hG).integral_prod_left
    refine integral_mono_ae ((tensorMass_integrable hf).const_mul A |>.const_mul (Q ^ 7))
      (by simpa only [G, integral_indicator (innerAnnulus_compact Q).isClosed.measurableSet] using hi) ?_
    filter_upwards [hf.2] with t ht
    rw [innerAnnulus_tensor_scale (matrixAt f t) hQ]
    simpa only [← mul_assoc, tensorMass, quadraticMass] using
      mul_le_mul_of_nonneg_left (hAngular (matrixAt f t) ht.1) (pow_nonneg hQ.le _)
  calc
    C * Q ^ 3 / L ^ 2 * normAmp f ^ 2 =
        D * ∫ t, Q ^ 7 * (A * tensorMass f t) := by
      simp_rw [integral_const_mul, tensorMass_norm hf hSc]
      dsimp [C, D]
      field_simp
    _ ≤ D * ∫ p, G p := mul_le_mul_of_nonneg_left hMass hD.le
    _ ≤ _ := hCompare

/-- Explicit physical scales for the plateau and the lower square. -/
theorem logCore_scales (c : Constants) (cut : ShearCut) {δ ε R : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (heL : ε ≤ c.length / 6) (heδ : ε ≤ δ / 24)
    (hR : 1 < R) (hfirst : (2 : ℝ) ^ cut.first ≤ Real.sqrt R) :
    let L := length c R
    let Q := ε * Real.sqrt (Real.log R)
    0 < L ∧ 0 < Q ∧ (2 : ℝ) ^ cut.first * (3 * Q / L) ≤ 1 ∧
      12 * Q ≤ δ * Real.sqrt (Real.log (2 + L / (6 * Q))) := by
  let L := length c R
  let Q := ε * Real.sqrt (Real.log R)
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hL : 0 < L := mul_pos hRpos hc
  have hl : 0 < Real.log R := Real.log_pos hR
  have hQ : 0 < Q := mul_pos hε (Real.sqrt_pos.mpr hl)
  have hlogR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hRpos).trans (by linarith)
  have hlength : Real.sqrt R * (6 * Q) ≤ L := by
    calc
      _ = Real.sqrt R * ((6 * ε) * Real.sqrt (Real.log R)) := by dsimp [Q]; ring
      _ ≤ Real.sqrt R * (c.length * Real.sqrt R) := by gcongr; linarith
      _ = L := by
        calc
          _ = (Real.sqrt R)^2 * c.length := by ring
          _ = _ := by rw [Real.sq_sqrt hRpos.le]; rfl
  have hstart : (2 : ℝ) ^ cut.first * (3 * Q / L) ≤ 1 := by
    calc
      _ ≤ Real.sqrt R * (3 * Q / L) := by gcongr
      _ = (Real.sqrt R * (3 * Q)) / L := by ring
      _ ≤ 1 := (div_le_one hL).mpr (by linarith [mul_nonneg (Real.sqrt_nonneg R) hQ.le])
  have hratio : Real.sqrt R ≤ L / (6 * Q) := (le_div_iff₀ (by positivity)).mpr hlength
  have hLog : Real.log R / 2 ≤ Real.log (2 + L / (6 * Q)) := by
    rw [← Real.log_sqrt hRpos.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hRpos) (by linarith)
  have hLog' : 0 ≤ Real.log (2 + L / (6 * Q)) :=
    (div_nonneg hl.le (by norm_num)).trans hLog
  have hsqrt : Real.sqrt (Real.log R) ≤ 2 * Real.sqrt (Real.log (2 + L / (6 * Q))) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt hLog']
    linarith
  refine ⟨hL, hQ, hstart, ?_⟩
  calc
    12 * Q = (12 * ε) * Real.sqrt (Real.log R) := by dsimp [Q]; ring
    _ ≤ (δ / 2) * Real.sqrt (Real.log R) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ ≤ (δ / 2) * (2 * Real.sqrt (Real.log (2 + L / (6 * Q)))) := by gcongr
    _ = _ := by ring

/-- The first dyad and inner band thresholds hold eventually for each fixed
cut and each fixed positive logarithmic scale. -/
theorem logCore_thresholds_eventually (cut : ShearCut) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 1 < R ∧ (2 : ℝ) ^ cut.first ≤ Real.sqrt R ∧
      8 * M ≤ ε * Real.sqrt (Real.log R) := by
  have hQ : Tendsto (fun R : ℝ => ε * Real.sqrt (Real.log R)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop ((2 : ℝ) ^ cut.first),
    hQ.eventually_ge_atTop (8 * M)] with R hR hFirst hMass
  exact ⟨hR, hFirst, hMass⟩

/-- At the prescribed logarithmic scale the literal Cartesian square has
its physical `Q³ / R²` normalization. The fixed cut and frequency band
satisfy the remaining two threshold inequalities at large radius. -/
theorem coreKernel_square_lower_logRadius {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (c : Constants) :
    ∃ C > 0, ∀ (cut : ShearCut) {ε R : ℝ}, 0 < ε → ε ≤ c.length / 6 → ε ≤ δ / 24 →
      1 < R → (2 : ℝ) ^ cut.first ≤ Real.sqrt R →
      let Q := ε * Real.sqrt (Real.log R)
      8 * M ≤ Q → ∀ (f : Amp), Amplitude f →
      ((fun t => f t sc) =ᵐ[volume] (fun _ => 0)) →
      (∀ᵐ t ∂(volume : Measure Space3), ¬(δ ≤ ‖t‖ ∧ ‖t‖ ≤ M) →
        ∀ a : TensorIndex, f t (tt a.1 a.2) = 0) →
      let K := coreKernel c cut (length c R) δ Q f
      MemLp K 2 volume ∧ C * Q ^ 3 / R ^ 2 * normAmp f ^ 2 ≤ ∫ p, ‖K p‖ ^ 2 := by
  obtain ⟨C, hC, hlower⟩ := coreKernel_square_lower hδ hM c
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨C / c.length ^ 2, by positivity, ?_⟩
  intro cut ε R hε heL heδ hR hfirst Q hMQ f hf hSc hSupp K
  obtain ⟨hL, hQ, hstart, hlog⟩ := logCore_scales c cut hδ hε heL heδ hR hfirst
  obtain ⟨hK, hbound⟩ := hlower cut hL hQ hMQ hstart hlog f hf hSc hSupp
  refine ⟨hK, ?_⟩
  convert hbound using 1
  rw [length, mul_pow]
  ring

private theorem norm_toLp_two_sq {K : Space3 × Space3 → ℂ} (hK : MemLp K 2 volume) :
    ‖hK.toLp K‖ ^ 2 = ∫ p, ‖K p‖ ^ 2 := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hK.aestronglyMeasurable]
  have hpow (p : Space3 × Space3) : ‖K p‖ ^ (2 : ℝ) = ‖K p‖ ^ (2 : ℕ) :=
    Real.rpow_natCast _ 2
  simp only [ENNReal.toReal_ofNat, hpow, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

universe u v

/-- The adjoint of the first-copy inclusion contracts the doubled kernel.
The reached Gaussian application supplies that inclusion and the equality
of its compressed kernel, in the Cartesian chart, with the literal mixed
kernel times the fixed Wick normalization. -/
theorem firstCopy_compression_square {S : Type u} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [CompleteSpace S] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (firstCopy : S →ₗᵢ[ℝ] H)
    (cartesian : S →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure (Space3 × Space3)))
    {K : Space3 × Space3 → ℂ} (hK : MemLp K 2 volume) (J : H) (κ : ℝ)
    (hFirst : cartesian (firstCopy.toContinuousLinearMap.adjoint J) = κ • hK.toLp K) :
    κ ^ 2 * (∫ p, ‖K p‖ ^ 2) ≤ ‖J‖ ^ 2 := by
  let P := firstCopy.toContinuousLinearMap.adjoint
  have hOp : ‖P‖ ≤ 1 := by
    dsimp only [P]
    rw [LinearIsometryEquiv.norm_map]
    exact firstCopy.norm_toContinuousLinearMap_le
  have hNorm : ‖cartesian (P J)‖ ≤ ‖J‖ := by
    simpa only [cartesian.norm_map, one_mul] using P.le_of_opNorm_le hOp J
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  change cartesian (P J) = κ • hK.toLp K at hFirst
  rw [hFirst, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_toLp_two_sq hK] at hSq
  exact hSq


end QG.Scalar.Binding.ReceiptTensorCoreLower
