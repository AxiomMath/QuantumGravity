import QG.Scalar.BlackHoles.Evaporation.Observations.RecordPrice
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The dated exposure and mass in Volume V. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology InnerProductSpace ComplexOrder Convolution

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (Barrier Radius M r last Letters smoothDensity step)
open QG.ScalarModel.BH.IdleLaw (Smoother kernel finalKernel W terminalWidth mass index threshold)
open QG.Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : QG.ScalarModel.BH.Body.Calibration b} {Y : QG.ScalarModel.BH.Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ} {h : R ≥ A.first}
  {Z : Sorted N A i h} {G : Smoother}

open QG.ScalarModel.BH.Late (t₀)
open QG.ScalarModel.BH.IdleLaw (tag)

variable (P : Photo G Z) (O : HistoryRead Z) (U : QG.Canonical.BH.GeometryRead B i R)
  (J₀ : Dating Z)

private theorem datingRadius_gt_one (hR : R ≥ A.first) : 1 < R := A.floor.trans_le hR

private theorem datingStep_bounds {φ : ℝ → ℝ} {a b : ℝ} (s : step φ a b) (x : ℝ) :
    φ x ∈ Icc 0 1 := by
  have h₀ := s.2.2.2.1 (min a x) (min_le_left _ _)
  have h₁ := s.2.2.2.2 (max b x) (le_max_left _ _)
  exact ⟨h₀ ▸ s.2.2.1 (min_le_right a x), h₁ ▸ s.2.2.1 (le_max_right b x)⟩

/-- The balancing correction uses a probability density in physical time. -/
def scaledDatingJob (t : ℝ) : ℝ := J₀.job (t/R^3)/R^3

theorem scaledDatingJob_nonneg (t : ℝ) : 0 ≤ scaledDatingJob J₀ t :=
  div_nonneg (J₀.positive.2.1 _) (pow_nonneg (zero_lt_one.trans (datingRadius_gt_one h)).le _)

theorem scaledDatingJob_eq_zero {t : ℝ} (ht : t/R^3 ∉ Ioo (130 : ℝ) 145) :
    scaledDatingJob J₀ t = 0 := by
  unfold scaledDatingJob
  rw [image_eq_zero_of_notMem_tsupport (fun hm => ht (J₀.positive.2.2.2 hm)), zero_div]

theorem scaledDatingJob_integrable : Integrable (scaledDatingJob J₀) := by
  have hR : 0 < R^3 := pow_pos (zero_lt_one.trans (datingRadius_gt_one h)) _
  have hc : Continuous (scaledDatingJob J₀) :=
    ((J₀.positive.1 0).continuous.comp (continuous_id.div_const _)).div_const _
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 130*R^3) (b := 145*R^3))
  intro t ht
  have hwin : t/R^3 ∈ Ioo (130 : ℝ) 145 := by
    by_contra hc
    exact ht (scaledDatingJob_eq_zero J₀ hc)
  exact ⟨(by simpa [mul_comm] using ((lt_div_iff₀ hR).1 hwin.1).le),
    (by simpa [mul_comm] using ((div_lt_iff₀ hR).1 hwin.2).le)⟩

theorem scaledDatingJob_integral : (∫ t in Ici (t₀ R), scaledDatingJob J₀ t) = 1 := by
  have hR : 0 < R^3 := pow_pos (zero_lt_one.trans (datingRadius_gt_one h)) _
  have hfull : (∫ t, scaledDatingJob J₀ t) = 1 := by
    have he : scaledDatingJob J₀ = fun t => (R^3)⁻¹ • J₀.job ((R^3)⁻¹ * t) := by
      funext t
      simp only [scaledDatingJob, smul_eq_mul, div_eq_inv_mul]
    rw [he, integral_smul, Measure.integral_comp_inv_mul_left, abs_of_pos hR,
      J₀.positive.2.2.1, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hz (t : ℝ) (ht : t ∈ (Ici (t₀ R))ᶜ) : scaledDatingJob J₀ t = 0 := by
    apply scaledDatingJob_eq_zero J₀
    intro hwin
    have ht' : t < 120 * R^3 := lt_of_not_ge ht
    have hlo := (lt_div_iff₀ hR).1 hwin.1
    linarith
  have he := integral_union_eq_left_of_forall (s := Ici (t₀ R)) (μ := volume)
    measurableSet_Ici.compl hz
  rw [union_compl_self, Measure.restrict_univ, hfull] at he
  exact he.symm

/-- The two smooth cutoffs preserve positivity of the old measured
density, before convolution and before the signed balance correction. -/
theorem oldPower_nonneg (t : ℝ) : 0 ≤ oldPower O J₀ G t := by
  have hR : 0 < R := zero_lt_one.trans (datingRadius_gt_one h)
  have hkernel (v : ℝ) : 0 ≤ kernel G R v :=
    div_nonneg (G.time.2.1 _) (Real.rpow_nonneg hR.le _)
  unfold oldPower
  apply integral_nonneg fun u => ?_
  apply mul_nonneg (mul_nonneg (hkernel _) (datingStep_bounds J₀.ramps _).1)
  exact Finset.sum_nonneg fun s _ =>
    setIntegral_nonneg (J₀.typical s).1 fun a _ =>
      mul_nonneg (O.positive _ _ _ _) (sub_nonneg.mpr (datingStep_bounds J₀.ramps _).2)

/-- The finite count effects give nonnegative weights under the actual
sorted output channel. -/
theorem freqWeight_nonneg (v : Letters.E) (s : Live B) (l : Fin (P.counts s).n) :
    0 ≤ freqWeight P v s l := by
  let Q := (P.counts s).take l
  have hQ := (P.counts s).measure.1 l
  have hproj : IsStarProjection Q := ⟨hQ.2, hQ.1⟩
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hproj.nonneg
  have hm : MatrixPositive (fun _ _ : Fin 1 => Q) := by
    intro u
    simpa only [Fin.sum_univ_one] using hpos.inner_nonneg_right (u 0)
  have he := (Z.leg s true).cp 1 (fun _ _ => Q) hm (fun _ => Z.branch s v)
  simp only [Fin.sum_univ_one] at he
  exact (Complex.nonneg_iff.mp he).1

/-- Every assigned new-leg debit is nonnegative once the departed clock
price has been shown nonnegative on its recovered support. -/
theorem newPower_nonneg
    (clockNonneg : ∀ s ∈ Z.settings, ∀ a < (T.atKey s).noSlots, 0 ≤ O.clock s a (ket 0))
    (t : ℝ) : 0 ≤ newPower P O J₀ t := by
  have hR : 0 < R := zero_lt_one.trans (datingRadius_gt_one h)
  have hkernel (v : ℝ) : 0 ≤ kernel G R v :=
    div_nonneg (G.time.2.1 _) (Real.rpow_nonneg hR.le _)
  have hfinal (v : ℝ) : 0 ≤ finalKernel G R v :=
    div_nonneg (G.last.2.1 _) (div_nonneg (pow_nonneg hR.le _) (sq_nonneg _))
  unfold newPower signal
  apply add_nonneg
  · refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (freqWeight_nonneg P _ _ _) (Finset.sum_nonneg fun a _ => ?_)
    apply add_nonneg
    · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (liveSpacing_nonneg s)) ?_
      split <;> first | exact hkernel _ | exact hfinal _
    · refine mul_nonneg ?_ (hfinal _)
      split
      · exact (T.atKey s).d.allowed.2.2.2.2.2.2.2.2.1.le
      · exact le_rfl
  · exact Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun a ha =>
      mul_nonneg (clockNonneg s hs a (Finset.mem_range.mp ha)) (hfinal _)

/-- An opening at least one short-kernel width later contributes no new power
at the given date. -/
theorem newPower_eq_zero_of_opening_margin {t : ℝ}
    (hdate : ∀ s ∈ Z.settings, ∀ a < (T.atKey s).noSlots, t + W R ≤ openingDate Z s a) :
    newPower P O J₀ t = 0 := by
  have hR := zero_lt_one.trans (datingRadius_gt_one h)
  have hw : 0 < W R := Real.rpow_pos_of_pos hR _
  have ht : 0 < terminalWidth R := div_pos (pow_pos hR _)
    (sq_pos_of_pos (Real.log_pos (datingRadius_gt_one h)))
  have hk (s : Live B) (hs : s ∈ Z.settings) (a : ℕ) (ha : a < (T.atKey s).noSlots) :
      kernel G R (t-openingDate Z s a) = 0 := by
    have hle : (t-openingDate Z s a)/W R ≤ -1 :=
      (div_le_iff₀ hw).mpr (by linarith [hdate s hs a ha])
    have hz := image_eq_zero_of_notMem_tsupport (fun hm => (not_lt.mpr hle) (G.time.2.2.2 hm).1)
    simp only [kernel, hz, zero_div]
  have hf (s : Live B) (hs : s ∈ Z.settings) (a : ℕ) (ha : a < (T.atKey s).noSlots) :
      finalKernel G R (t-openingDate Z s a) = 0 := by
    have hle : (t-openingDate Z s a)/terminalWidth R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hdate s hs a ha]) ht.le
    have hz := image_eq_zero_of_notMem_tsupport (fun hm => (not_lt.mpr hle) (G.last.2.2.2 hm).1)
    simp only [finalKernel, hz, zero_div]
  unfold newPower signal
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun l _ => ?_)
    (Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun a ha => ?_)).trans (zero_add _)
  · apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [hk s hs a ha', hf s hs a ha', ite_self, mul_zero, add_zero]
  · rw [hf s hs a (Finset.mem_range.mp ha), mul_zero]

/-- The old bridge is nonnegative, including the interval before the
smooth step has switched to the measured old power. -/
theorem joining_nonneg (hret : deriv U.ret (t₀ R) ≤ 0) (t : ℝ) :
    0 ≤ joining O U J₀ G t := by
  let β := J₀.join ((t-t₀ R)/R^2)
  have hβ := datingStep_bounds J₀.bridge ((t-t₀ R)/R^2)
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hβ.2) hret)
    (mul_nonneg hβ.1 (oldPower_nonneg (G := G) O J₀ t))

/-- Throughout the correction window the bridge already uses only the
measured old power. -/
theorem joining_eq_oldPower_on_job {t : ℝ} (ht : t/R^3 ∈ Ioo (130 : ℝ) 145) :
    joining O U J₀ G t = oldPower O J₀ G t := by
  have h1 : 1 < R := datingRadius_gt_one h
  have hR : 0 < R := zero_lt_one.trans h1
  have hdate : 130 * R^3 < t := (lt_div_iff₀ (pow_pos hR _)).mp ht.1
  have hscale : (2/3:ℝ)*R^2 ≤ 10*R^3 := by
    have hm := mul_le_mul_of_nonneg_right h1.le (sq_nonneg R)
    nlinarith only [hm, sq_nonneg R]
  have hstep := J₀.bridge.2.2.2.2 ((t-t₀ R)/R^2)
    ((le_div_iff₀ (sq_pos_of_pos hR)).mpr (by
      change (2/3:ℝ)*R^2 ≤ t - 120*R^3
      linarith))
  simp only [joining, hstep, sub_self, zero_mul, one_mul, zero_add]

/-- On the measured bulk, the old power absorbs the signed correction.
Outside the correction window the prescribed job vanishes. -/
theorem newPower_le_supplied (hret : deriv U.ret (t₀ R) ≤ 0)
    (hbulk : ∀ t : ℝ, t/R^3 ∈ Ioo (130 : ℝ) 145 →
      |difference P O U J₀| * scaledDatingJob J₀ t ≤ oldPower O J₀ G t) (t : ℝ) :
    newPower P O J₀ t ≤ supplied P O U J₀ t := by
  have he : supplied P O U J₀ t =
      joining O U J₀ G t + difference P O U J₀ * scaledDatingJob J₀ t + newPower P O J₀ t := by
    unfold supplied scaledDatingJob
    rw [mul_div_assoc]
  rw [he]
  by_cases ht : t/R^3 ∈ Ioo (130 : ℝ) 145
  · rw [joining_eq_oldPower_on_job O U J₀ ht]
    have hneg := mul_le_mul_of_nonneg_right (neg_abs_le (difference P O U J₀))
      (scaledDatingJob_nonneg J₀ t)
    linarith [hbulk t ht]
  · rw [scaledDatingJob_eq_zero J₀ ht, mul_zero, add_zero]
    exact le_add_of_nonneg_left (joining_nonneg O U J₀ hret t)

/-- A floor on the measured bulk absorbs the signed correction under
the finite-scale comparison obtained from the job bound and the balance
defect. The constants may depend on the chosen stage. -/
theorem newPower_le_supplied_of_bulk_floor {D₀ Jcap low : ℝ}
    (hret : deriv U.ret (t₀ R) ≤ 0)
    (hdefect : |difference P O U J₀| ≤ D₀/R)
    (hjob : ∀ u, J₀.job u ≤ Jcap)
    (hfloor : ∀ t : ℝ, t/R^3 ∈ Ioo (130 : ℝ) 145 → low/R^2 ≤ oldPower O J₀ G t)
    (hbudget : D₀*Jcap ≤ low*R^2) :
    ∀ t : ℝ, newPower P O J₀ t ≤ supplied P O U J₀ t := by
  have hR : 0 < R := zero_lt_one.trans (datingRadius_gt_one h)
  apply newPower_le_supplied P O U J₀ hret
  intro t ht
  have hD : 0 ≤ D₀/R := (abs_nonneg _).trans hdefect
  have hj : scaledDatingJob J₀ t ≤ Jcap/R^3 :=
    div_le_div_of_nonneg_right (hjob _) (pow_nonneg hR.le _)
  calc
    _ ≤ (D₀/R)*(Jcap/R^3) :=
      mul_le_mul hdefect hj (scaledDatingJob_nonneg J₀ t) hD
    _ ≤ low/R^2 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity : 0 < R * R^3) (sq_pos_of_pos hR)]
      nlinarith [mul_le_mul_of_nonneg_right hbudget (sq_nonneg R)]
    _ ≤ oldPower O J₀ G t := hfloor t ht

private theorem scaledKernel_contDiff {p : ℝ → ℝ} {a b : ℝ}
    (hp : smoothDensity p a b) (width date : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t => p ((t-date)/width)/width) :=
  ((hp.1 n).comp ((contDiff_id.sub contDiff_const).div_const width)).div_const width

private theorem scaledKernel_compact {p : ℝ → ℝ} {a b : ℝ}
    (hp : smoothDensity p a b) (width date : ℝ) :
    HasCompactSupport (fun t => p ((t-date)/width)/width) := by
  by_cases hw : width = 0
  · simp only [hw, div_zero]
    exact HasCompactSupport.zero (α := ℝ) (β := ℝ)
  have hs : HasCompactSupport p :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hp.2.2.2.trans Ioo_subset_Icc_self)
  have hs' := hs.comp_homeomorph
    ((Homeomorph.addRight (-date)).trans (Homeomorph.mulRight₀ width⁻¹ (inv_ne_zero hw)))
  change HasCompactSupport (fun t => p ((t + -date) * width⁻¹)) at hs'
  simp_rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hs'.mul_right (f' := fun _ => width⁻¹)

private theorem scaledKernel_integrable {p : ℝ → ℝ} {a b : ℝ}
    (hp : smoothDensity p a b) (width date : ℝ) :
    Integrable (fun t => p ((t-date)/width)/width) :=
  (scaledKernel_contDiff hp width date 0).continuous.integrable_of_hasCompactSupport
    (scaledKernel_compact hp width date)

private def clippedAge (s : Live B) (u a : ℝ) : ℝ :=
  1 - J₀.rising (((u-a)/M (tag s.val)-last (tag s.val))/r s.val.1-1)

private def clippedOldFlux (u : ℝ) : ℝ :=
  J₀.rising ((u-t₀ R)/R^2+2) *
    ∑ s ∈ Z.settings, ∫ a in J₀.ages s, O.density s (ket 0) a u * clippedAge J₀ s u a

private theorem clippedOldFlux_integrable : Integrable (clippedOldFlux O J₀) := by
  have hr : Continuous J₀.rising := (J₀.ramps.2.1 0).continuous
  have hm (s : Live B) (hs : s ∈ Z.settings) :
      Integrable (fun u => ∫ a in J₀.ages s, O.density s (ket 0) a u * clippedAge J₀ s u a) := by
    let μ := (volume.restrict (J₀.ages s)).prod (volume : Measure ℝ)
    have hd : Integrable (Function.uncurry (O.density s (ket 0))) μ := by
      refine (O.regular s hs (ket 0)).1.mono_measure ?_
      exact Measure.prod_mono (Measure.restrict_le_self) le_rfl
    have hc : Continuous (fun p : ℝ × ℝ => clippedAge J₀ s p.2 p.1) := by
      unfold clippedAge
      fun_prop
    refine Integrable.integral_prod_right (f := fun p : ℝ × ℝ =>
      O.density s (ket 0) p.1 p.2 * clippedAge J₀ s p.2 p.1) ?_
    refine hd.mono (hd.aestronglyMeasurable.mul hc.aestronglyMeasurable) (ae_of_all μ fun p => ?_)
    have hb := datingStep_bounds J₀.ramps (((p.2-p.1)/M (tag s.val)-last (tag s.val))/r s.val.1-1)
    have hd₀ := O.positive s (ket 0) p.1 p.2
    change ‖O.density s (ket 0) p.1 p.2 * (1 - _)‖ ≤ ‖O.density s (ket 0) p.1 p.2‖
    rw [Real.norm_of_nonneg (mul_nonneg hd₀ (sub_nonneg.mpr hb.2)), Real.norm_of_nonneg hd₀]
    exact mul_le_of_le_one_right hd₀ (by linarith [hb.1])
  have hsum := integrable_finsetSum Z.settings hm
  have hc : Continuous (fun u : ℝ => J₀.rising ((u-t₀ R)/R^2+2)) := by fun_prop
  refine hsum.mono (hc.aestronglyMeasurable.mul hsum.aestronglyMeasurable) (ae_of_all _ fun u => ?_)
  have hb := datingStep_bounds J₀.ramps ((u-t₀ R)/R^2+2)
  simp only [clippedOldFlux, norm_mul, Real.norm_of_nonneg hb.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hb.2

private theorem oldPower_eq_convolution :
    oldPower O J₀ G = clippedOldFlux O J₀ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kernel G R := by
  funext t
  simp only [oldPower, convolution_def, ContinuousLinearMap.mul_apply', clippedOldFlux, clippedAge]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by ring

theorem oldPower_integrable : Integrable (oldPower O J₀ G) := by
  rw [oldPower_eq_convolution]
  apply (clippedOldFlux_integrable O J₀).integrable_convolution
  change Integrable (fun t => G.b (t / W R) / W R)
  simpa only [sub_zero] using scaledKernel_integrable G.time (W R) 0

theorem oldPower_contDiff (n : ℕ) : ContDiff ℝ n (oldPower O J₀ G) := by
  rw [oldPower_eq_convolution]
  have hc : HasCompactSupport (kernel G R) := by
    change HasCompactSupport (fun t => G.b (t / W R) / W R)
    simpa only [sub_zero] using scaledKernel_compact G.time (W R) 0
  exact hc.contDiff_convolution_right (n := n) _ (clippedOldFlux_integrable O J₀).locallyIntegrable
    (by
      change ContDiff ℝ n (fun t => G.b (t / W R) / W R)
      simpa only [sub_zero] using scaledKernel_contDiff G.time (W R) 0 n)

theorem newPower_integrable : Integrable (newPower P O J₀) := by
  unfold newPower signal
  have hk (date : ℝ) : Integrable (fun t => kernel G R (t-date)) :=
    scaledKernel_integrable G.time (W R) date
  have hf (date : ℝ) : Integrable (fun t => finalKernel G R (t-date)) :=
    scaledKernel_integrable G.last (terminalWidth R) date
  apply Integrable.add
  · refine integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun l _ => ?_
    refine Integrable.const_mul (integrable_finsetSum _ fun a _ => ?_) _
    apply Integrable.add
    · by_cases ha : ordinaryStep J₀ s ((P.counts s).result l) a
      · simp only [ite_eq_left ha]
        exact (hk (openingDate Z s a)).const_mul _
      · simp only [ite_eq_right ha]
        exact (hf (openingDate Z s a)).const_mul _
    · exact (hf (openingDate Z s a)).const_mul _
  · exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun a _ =>
      (hf (openingDate Z s a)).const_mul _

theorem newPower_contDiff (n : ℕ) : ContDiff ℝ n (newPower P O J₀) := by
  unfold newPower signal
  have hk (date : ℝ) : ContDiff ℝ n (fun t => kernel G R (t-date)) :=
    scaledKernel_contDiff G.time (W R) date n
  have hf (date : ℝ) : ContDiff ℝ n (fun t => finalKernel G R (t-date)) :=
    scaledKernel_contDiff G.last (terminalWidth R) date n
  apply ContDiff.add
  · refine ContDiff.sum fun s _ => ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.sum fun a _ => ?_)
    apply ContDiff.add
    · by_cases ha : ordinaryStep J₀ s ((P.counts s).result l) a
      · simp only [ite_eq_left ha]
        exact contDiff_const.mul (hk (openingDate Z s a))
      · simp only [ite_eq_right ha]
        exact contDiff_const.mul (hf (openingDate Z s a))
    · exact contDiff_const.mul (hf (openingDate Z s a))
  · exact ContDiff.sum fun s _ => ContDiff.sum fun a _ =>
      contDiff_const.mul (hf (openingDate Z s a))

theorem supplied_contDiff (n : ℕ) : ContDiff ℝ n (supplied P O U J₀) := by
  have hb : ContDiff ℝ n (fun t : ℝ => J₀.join ((t-t₀ R)/R^2)) :=
    (J₀.bridge.2.1 n).comp ((contDiff_id.sub contDiff_const).div_const _)
  have hj : ContDiff ℝ n (fun t : ℝ => J₀.job (t/R^3)) :=
    (J₀.positive.1 n).comp (contDiff_id.div_const _)
  unfold supplied joining
  exact (((hb.sub contDiff_const).mul contDiff_const).add (hb.mul (oldPower_contDiff O J₀ n))).add
    ((contDiff_const.mul hj).div_const _) |>.add (newPower_contDiff P O J₀ n)

theorem joining_integrableOn : IntegrableOn (joining O U J₀ G) (Ici (t₀ R)) := by
  let β : ℝ → ℝ := fun t => J₀.join ((t-t₀ R)/R^2)
  have hb : Continuous β :=
    (J₀.bridge.2.1 0).continuous.comp ((continuous_id.sub continuous_const).div_const _)
  let endDate := t₀ R+(2/3:ℝ)*R^2
  have hleft : IntegrableOn (fun t => (β t-1)*deriv U.ret (t₀ R)) (Icc (t₀ R) endDate) :=
    ((hb.sub continuous_const).mul_const _).integrableOn_Icc
  have hright : IntegrableOn (fun t => (β t-1)*deriv U.ret (t₀ R)) (Ici endDate) := by
    refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ici
    have hR : 0 < R^2 := sq_pos_of_pos (zero_lt_one.trans (datingRadius_gt_one h))
    have hs := J₀.bridge.2.2.2.2 ((t-t₀ R)/R^2) ((le_div_iff₀ hR).mpr (by
      change t₀ R+(2/3:ℝ)*R^2 ≤ t at ht
      linarith))
    simp only [β, hs, sub_self, zero_mul]
  have htrans : IntegrableOn (fun t => (β t-1)*deriv U.ret (t₀ R)) (Ici (t₀ R)) :=
    (hleft.union hright).mono_set fun t ht =>
      if ha : t ≤ endDate then Or.inl ⟨ht, ha⟩ else Or.inr (le_of_not_ge ha)
  have hi := oldPower_integrable (G := G) O J₀
  have hbulk : Integrable (fun t => β t * oldPower O J₀ G t) := by
    refine hi.mono (hb.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    have hb' := datingStep_bounds J₀.bridge ((t-t₀ R)/R^2)
    rw [norm_mul, Real.norm_of_nonneg hb'.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb'.2
  exact htrans.add hbulk.integrableOn

/-- The normalized correction makes the two mass readings agree at the join. -/
theorem balanceMass_eq_ret : balanceMass P O U J₀ (t₀ R) = U.ret (t₀ R) := by
  have hu : IntegrableOn (fun t => joining O U J₀ G t + newPower P O J₀ t) (Ici (t₀ R)) :=
    (joining_integrableOn O U J₀).add (newPower_integrable P O J₀).integrableOn
  rw [balanceMass, ite_eq_right (lt_irrefl _)]
  have he : supplied P O U J₀ =
      fun t => (joining O U J₀ G t + newPower P O J₀ t) +
        difference P O U J₀ * scaledDatingJob J₀ t := by
    funext t
    unfold supplied scaledDatingJob
    rw [mul_div_assoc]
    ring
  rw [he, integral_add hu ((scaledDatingJob_integrable J₀).integrableOn.const_mul _),
    integral_const_mul, scaledDatingJob_integral, mul_one, difference]
  ring

theorem supplied_integrableOn : IntegrableOn (supplied P O U J₀) (Ici (t₀ R)) := by
  have hu : IntegrableOn (fun t => joining O U J₀ G t + newPower P O J₀ t) (Ici (t₀ R)) :=
    (joining_integrableOn O U J₀).add (newPower_integrable P O J₀).integrableOn
  convert hu.add ((scaledDatingJob_integrable J₀).integrableOn.const_mul (difference P O U J₀)) using 1
  funext t
  change supplied P O U J₀ t = (joining O U J₀ G t + newPower P O J₀ t) +
    difference P O U J₀ * scaledDatingJob J₀ t
  unfold supplied scaledDatingJob
  rw [mul_div_assoc]
  ring

theorem balanceMass_nonneg (hp : ∀ t ≥ t₀ R, 0 ≤ supplied P O U J₀ t)
    {t : ℝ} (ht : t₀ R ≤ t) : 0 ≤ balanceMass P O U J₀ t := by
  rw [balanceMass, ite_eq_right (not_lt.mpr ht)]
  exact setIntegral_nonneg measurableSet_Ici fun u hu => hp u (ht.trans hu)

/-- The tail is nonincreasing on the late half-line whenever its
prescribed signed exposure has been proved nonnegative there. -/
theorem balanceMass_antitone (hp : ∀ t ≥ t₀ R, 0 ≤ supplied P O U J₀ t) :
    AntitoneOn (balanceMass P O U J₀) (Ici (t₀ R)) := by
  intro a ha b hb hab
  rw [balanceMass, balanceMass, ite_eq_right (not_lt.mpr hb), ite_eq_right (not_lt.mpr ha)]
  exact setIntegral_mono_set ((supplied_integrableOn P O U J₀).mono_set (Ici_subset_Ici.mpr ha))
    (ae_restrict_of_forall_mem measurableSet_Ici (fun t ht => hp t (ha.trans ht)))
    (Ici_subset_Ici.mpr hab).eventuallySubset

theorem balanceMass_eq_zero_of_cutoff {t : ℝ} (ht : t₀ R ≤ t)
    (cutoff : ∀ u ≥ t, supplied P O U J₀ u = 0) : balanceMass P O U J₀ t = 0 := by
  rw [balanceMass, ite_eq_right (not_lt.mpr ht)]
  rw [setIntegral_congr_fun measurableSet_Ici (fun u hu => cutoff u hu), integral_zero]


/-- The supplied power at the join has the matched initial slope plus
any new-leg power on that date. -/
theorem supplied_at_join :
    supplied P O U J₀ (t₀ R) = -deriv U.ret (t₀ R) + newPower P O J₀ (t₀ R) := by
  have hr : R^3 ≠ 0 := pow_ne_zero _ (ne_of_gt (zero_lt_one.trans (datingRadius_gt_one h)))
  have hβ : J₀.join 0 = 0 := J₀.bridge.2.2.2.1 0 (by norm_num)
  have hjob : J₀.job (t₀ R/R^3) = 0 := by
    have he : t₀ R/R^3 = 120 := by
      change (120*R^3)/R^3 = 120
      exact mul_div_cancel_right₀ 120 hr
    rw [he]
    apply image_eq_zero_of_notMem_tsupport fun hm => ?_
    have hl := (J₀.positive.2.2.2 hm).1
    norm_num at hl
  simp [supplied, joining, hβ, hjob]

private theorem integralTail_hasDerivAt {p : ℝ → ℝ} {start : ℝ}
    (hc : Continuous p) (hi : IntegrableOn p (Ici start)) (t : ℝ) :
    HasDerivAt (fun u => ∫ v in Ici u, p v) (-p t) t := by
  have hi' (u : ℝ) : IntegrableOn p (Ioi u) := by
    by_cases hu : start ≤ u
    · exact hi.mono_set fun v hv => hu.trans (le_of_lt hv)
    · refine (IntegrableOn.union (hc.intervalIntegrable u start).1 hi).mono_set fun v hv => ?_
      by_cases hv' : v ≤ start
      · exact Or.inl ⟨hv, hv'⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge hv'))
  have he : (fun u => ∫ v in Ici u, p v) =
      fun u => (∫ v in Ioi t, p v) - ∫ v in t..u, p v := by
    funext u
    rw [integral_Ici_eq_integral_Ioi, ← intervalIntegral.integral_Ioi_sub_Ioi' (hi' t) (hi' u)]
    ring
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

theorem balanceMass_hasDerivAt_after_join {t : ℝ} (ht : t₀ R < t) :
    HasDerivAt (balanceMass P O U J₀) (-supplied P O U J₀ t) t := by
  apply (integralTail_hasDerivAt (supplied_contDiff P O U J₀ 0).continuous
    (supplied_integrableOn P O U J₀) t).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact ite_eq_right (not_lt.mpr (le_of_lt hu))

theorem balanceMass_hasDerivAt_join
    (hret : DifferentiableAt ℝ U.ret (t₀ R)) (hn : newPower P O J₀ (t₀ R) = 0) :
    HasDerivAt (balanceMass P O U J₀) (deriv U.ret (t₀ R)) (t₀ R) := by
  have hl : HasDerivWithinAt (balanceMass P O U J₀) (deriv U.ret (t₀ R)) (Iic (t₀ R)) (t₀ R) := by
    refine hret.hasDerivAt.hasDerivWithinAt.congr (fun u hu' => ?_) (balanceMass_eq_ret P O U J₀)
    rcases lt_or_eq_of_le (mem_Iic.mp hu') with ha | ha
    · exact ite_eq_left ha
    · rw [ha, balanceMass_eq_ret P O U J₀]
  have hs : -supplied P O U J₀ (t₀ R) = deriv U.ret (t₀ R) := by
    rw [supplied_at_join, hn, add_zero, neg_neg]
  have hr : HasDerivWithinAt (balanceMass P O U J₀) (deriv U.ret (t₀ R)) (Ici (t₀ R)) (t₀ R) := by
    rw [← hs]
    have hd := integralTail_hasDerivAt (supplied_contDiff P O U J₀ 0).continuous
      (supplied_integrableOn P O U J₀) (t₀ R)
    refine hd.hasDerivWithinAt.congr (fun u hu' => ?_) ?_
    · exact ite_eq_right (not_lt.mpr hu')
    · exact ite_eq_right (lt_irrefl _)
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr

theorem balanceMass_hasDerivAt
    (hret : DifferentiableAt ℝ U.ret (t₀ R)) (hn : newPower P O J₀ (t₀ R) = 0)
    {t : ℝ} (ht : t₀ R ≤ t) :
    HasDerivAt (balanceMass P O U J₀) (-supplied P O U J₀ t) t := by
  rcases lt_or_eq_of_le ht with ha | ha
  · exact balanceMass_hasDerivAt_after_join P O U J₀ ha
  · subst t
    rw [supplied_at_join, hn, add_zero, neg_neg]
    exact balanceMass_hasDerivAt_join P O U J₀ hret hn

/-- The first derivatives glue when the old geometry is locally `C¹`
and the new measured exposure vanishes on the join date. -/
theorem balanceMass_contDiffAt_join
    (hret : ContDiffAt ℝ 1 U.ret (t₀ R)) (hn : newPower P O J₀ (t₀ R) = 0) :
    ContDiffAt ℝ 1 (balanceMass P O U J₀) (t₀ R) := by
  obtain ⟨d, u, hu, hd, hret⟩ := contDiffAt_one_iff.mp hret
  let next : ℝ → ℝ →L[ℝ] ℝ := fun t =>
    ContinuousLinearMap.toSpanSingleton ℝ (-supplied P O U J₀ t)
  have hc : Continuous next :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := ℝ)).continuous.comp
      (supplied_contDiff P O U J₀ 0).continuous.neg
  have ht₀ := hret (t₀ R) (mem_of_mem_nhds hu)
  have hj : HasDerivAt (balanceMass P O U J₀) (deriv U.ret (t₀ R)) (t₀ R) :=
    balanceMass_hasDerivAt_join P O U J₀ ht₀.differentiableAt hn
  have hs : -supplied P O U J₀ (t₀ R) = deriv U.ret (t₀ R) := by
    rw [supplied_at_join, hn, add_zero, neg_neg]
  have hmatch : d (t₀ R) = next (t₀ R) := by
    simpa only [next, hs] using ht₀.unique ht₀.differentiableAt.hasDerivAt.hasFDerivAt
  refine contDiffAt_one_iff.mpr ⟨(Iio (t₀ R)).piecewise d next, u, hu, ?_, ?_⟩
  · refine ContinuousOn.piecewise (fun t ht => ?_) (hd.mono inter_subset_left) hc.continuousOn
    have he : t = t₀ R := by simpa only [frontier_Iio, mem_singleton_iff] using ht.2
    exact he ▸ hmatch
  · intro t ht
    change HasFDerivAt (balanceMass P O U J₀) (if t < t₀ R then d t else next t) t
    rcases lt_trichotomy t (t₀ R) with hlt | he | hgt
    · rw [ite_eq_left hlt]
      apply (hret t ht).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with v hv
      exact ite_eq_left hv
    · subst t
      rw [ite_eq_right (lt_irrefl _)]
      simpa only [next, hs] using hj.hasFDerivAt
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      exact (balanceMass_hasDerivAt_after_join P O U J₀ hgt).hasFDerivAt

end QG.Scalar.Evaporation
