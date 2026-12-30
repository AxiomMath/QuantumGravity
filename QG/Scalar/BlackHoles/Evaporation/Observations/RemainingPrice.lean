import QG.Scalar.BlackHoles.Evaporation.Observations.CoupledPower

/-! Support of the measured terminal count price and normalization of its
slot smoothing, on the actual terminal records. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Smoother W kernel index threshold measures spacing length₂ reserve)
open QG.Canonical.BH.IdleLaw
open QG.Recognition (freq freqMeas)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {Z : Sorted N A i h}

private theorem countKernel_nonneg (G : Smoother) (hR : 0 < R) (date u : ℝ) :
    0 ≤ kernel G R (u - date) :=
  div_nonneg (G.time.2.1 _) (Real.rpow_pos_of_pos hR _).le

private theorem countKernel_integrable (G : Smoother) (hR : 0 < R) (date : ℝ) :
    Integrable (fun u => kernel G R (u - date)) := by
  have hw : 0 < W R := Real.rpow_pos_of_pos hR _
  have hc : Continuous (fun u => kernel G R (u - date)) :=
    ((G.time.1 0).continuous.comp ((continuous_id.sub continuous_const).div_const _)).div_const _
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := date - W R) (b := date + W R))
  intro u hu
  have ht : (u - date) / W R ∈ Ioo (-1 : ℝ) 1 := by
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport (fun hm => hnot (G.time.2.2.2 hm))
    exact hu (by simp [kernel, hz])
  exact ⟨by linarith [(lt_div_iff₀ hw).mp ht.1], by linarith [(div_lt_iff₀ hw).mp ht.2]⟩

private theorem countKernel_integral (G : Smoother) (hR : 0 < R) (date : ℝ) :
    (∫ u, kernel G R (u - date)) = 1 := by
  have hw : 0 < W R := Real.rpow_pos_of_pos hR _
  simp only [kernel, sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun a : ℝ => G.b (a / W R) / W R) (-date),
    integral_div, Measure.integral_comp_div, G.time.2.2.1,
    abs_of_pos hw, smul_eq_mul, mul_one, div_self hw.ne']

theorem contribution_all_eq_slotDebit (G : Smoother) (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (a : ℕ) (u : ℝ) :
    contribution G Z s r none a u = QG.ScalarModel.BH.IdleLaw.mass s.val (index (r.emitted a)) *
      kernel G R (u - openingDate Z s a) := by
  have hmeasures (l : QG.ScalarModel.BH.IdleLaw.Bin) :
      measures none l.1 (R * QG.ScalarModel.BH.IdleLaw.mass s.val l.2) := True.intro
  simp only [contribution, Finsupp.sum, ite_eq_left (hmeasures _)]
  simp only [index, QG.ScalarModel.BH.IdleLaw.mass, Finsupp.sum, Nat.cast_sum, Nat.cast_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem gridStep_nonneg (s : Live B) (r : Record (s := s) (T.atKey s)) (a : ℕ) :
    0 ≤ gridStep s (T.atKey s) r a := by
  have hm : 0 ≤ QG.ScalarModel.BH.IdleLaw.mass s.val (index (r.emitted a)) :=
    mul_nonneg (Nat.cast_nonneg _) (liveSpacing_nonneg s)
  have hp := (T.atKey s).d.allowed.2.2.2.2.2.2.2.2.1.le
  exact add_nonneg hm (by split_ifs; exacts [hp, le_rfl])

/-- The smoothed price is the sum of the unpaid fractions of the actual
slot debits. The partner debit appears in its unique crossing slot. -/
theorem remaining_eq_unpaid (G : Smoother) (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (t : ℝ) :
    remaining Z G s r t = ∑ a ∈ Finset.range (T.atKey s).noSlots,
      gridStep s (T.atKey s) r a * (1 - ∫ u in Iic t, kernel G R (u - openingDate Z s a)) := by
  have hR := zero_lt_one.trans (A.floor.trans_le h)
  have hfun (u : ℝ) :
      (∑ a ∈ Finset.range (T.atKey s).noSlots,
        if threshold s.val < QG.ScalarModel.BH.IdleLaw.mass s.val (r.m a) ∧
          QG.ScalarModel.BH.IdleLaw.mass s.val (r.m (a + 1)) ≤ threshold s.val
          then (T.atKey s).d.partner * kernel G R (u - openingDate Z s a) else 0) +
        watthour G Z s r none u = ∑ a ∈ Finset.range (T.atKey s).noSlots,
          gridStep s (T.atKey s) r a * kernel G R (u - openingDate Z s a) := by
    simp only [watthour, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [contribution_all_eq_slotDebit]
    simp only [gridStep]
    split_ifs <;> ring
  unfold remaining
  simp only [add_comm (watthour G Z s r none _), hfun]
  rw [integral_finsetSum _ (fun a _ => ((countKernel_integrable G hR _).const_mul _).integrableOn)]
  simp only [integral_const_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [← gridEnergy_eq_entryPrice T s r]
  rfl

theorem remaining_mem_entryPrice (G : Smoother) (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (t : ℝ) :
    remaining Z G s r t ∈ Icc 0 (entryPrice s T) := by
  have hR := zero_lt_one.trans (A.floor.trans_le h)
  have hK (a : ℕ) : (∫ u in Iic t, kernel G R (u - openingDate Z s a)) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨setIntegral_nonneg measurableSet_Iic (fun u _ => countKernel_nonneg G hR _ u), ?_⟩
    rw [← countKernel_integral G hR (openingDate Z s a)]
    exact setIntegral_le_integral (countKernel_integrable G hR _) (.of_forall (countKernel_nonneg G hR _))
  rw [remaining_eq_unpaid, ← gridEnergy_eq_entryPrice T s r]
  refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (gridStep_nonneg s r a)
    (sub_nonneg.mpr (hK a).2)), Finset.sum_le_sum fun a _ => ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (sub_le_self (1 : ℝ) (hK a).1) (gridStep_nonneg s r a)

theorem remaining_antitone (G : Smoother) (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) : Antitone (remaining Z G s r) := by
  have hR := zero_lt_one.trans (A.floor.trans_le h)
  intro t u htu
  rw [remaining_eq_unpaid, remaining_eq_unpaid]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (gridStep_nonneg s r a)
  apply sub_le_sub_left
  exact setIntegral_mono_set (countKernel_integrable G hR _).integrableOn
    (.of_forall (countKernel_nonneg G hR _)) (Filter.Eventually.of_forall (Iic_subset_Iic.mpr htu))

variable {G : Smoother}

theorem terminalCountLaw_eq_dirac_sum (P : Photo G Z) (v : Letters.E) (t : ℝ) :
    terminalCountLaw P v t =
      ENNReal.ofReal (1 - ∑ j : PhotoIndex P, freqWeight P v j.1 j.2) • Measure.dirac 0 +
        ∑ j : PhotoIndex P, ENNReal.ofReal (freqWeight P v j.1 j.2) •
          Measure.dirac (remaining Z G j.1 ((P.counts j.1).result j.2) t) := by
  rw [terminalCountLaw, countLevelLaw, Measure.map_add _ _ measurable_snd,
    Measure.map_finset_sum' measurable_snd.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_dirac' (measurable_snd : Measurable (Prod.snd : Plane → ℝ)) (0, 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hm : Measurable (fun a : ℝ => (a, remaining Z G j.1 ((P.counts j.1).result j.2) t)) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd hm, Measure.map_dirac' (measurable_snd.comp hm) 0]
  rfl

theorem terminalCountLaw_supported (P : Photo G Z) (v : Letters.E) (t K : ℝ)
    (hK : 0 ≤ K) (hentry : ∀ s ∈ Z.settings, entryPrice s T ≤ K) :
    ∀ᵐ a ∂terminalCountLaw P v t, a ∈ Icc 0 K := by
  rw [ae_iff, terminalCountLaw_eq_dirac_sum, Measure.add_apply, Measure.finsetSum_apply]
  have hδ {a : ℝ} (ha : a ∈ Icc 0 K) : Measure.dirac a {u | u ∉ Icc 0 K} = 0 := by
    have hm : MeasurableSet {u | u ∉ Icc (0 : ℝ) K} := measurableSet_Icc.compl
    rw [Measure.dirac_apply' _ hm]
    simp [ha.1, ha.2]
  have hterm (j : PhotoIndex P) : remaining Z G j.1 ((P.counts j.1).result j.2) t ∈ Icc 0 K :=
    let hj := remaining_mem_entryPrice G Z j.1 ((P.counts j.1).result j.2) t
    ⟨hj.1, hj.2.trans (hentry j.1 j.1.property)⟩
  have hzero : Measure.dirac (0 : ℝ) {u | u ∉ Icc 0 K} = 0 := hδ ⟨le_rfl, hK⟩
  simp only [Measure.smul_apply, smul_eq_mul, hzero, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun j _ => by rw [hδ (hterm j), mul_zero]

theorem terminalCountLaw_mean (P : Photo G Z) (v : Letters.E) (t : ℝ) :
    (∫ a, a ∂terminalCountLaw P v t) = signal P v (fun s r => remaining Z G s r t) := by
  rw [terminalCountLaw_eq_dirac_sum]
  have hterm (j : PhotoIndex P) : Integrable (fun a : ℝ => a)
      (ENNReal.ofReal (freqWeight P v j.1 j.2) •
        Measure.dirac (remaining Z G j.1 ((P.counts j.1).result j.2) t)) :=
    (integrable_dirac (f := fun a : ℝ => a) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((integrable_dirac (f := fun a : ℝ => a) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_finsetSum_measure).2 (fun j _ => hterm j)),
    integral_finsetSum_measure (fun j _ => hterm j), signal_sum_photoIndex]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, mul_zero, zero_add,
    ENNReal.toReal_ofReal (freqWeight_nonneg P v _ _)]

/-- The active-key range and nearest opening level bound the actual entry
price independently of the terminal record. -/
theorem entryPrice_le_cap (Z : Sorted N A i h) (hR : 100 ≤ R) {s : Live B}
    (hs : s ∈ Z.settings) : entryPrice s T ≤ R ^ 5 := by
  have hact := Z.active s hs
  have hsmall : R / 4 ≤ r s.val.1 := hact.2.1.1
  have hlarge : r s.val.1 ≤ 4 * R := hact.2.1.2
  have hmass : 10 ≤ s.val.2.1 := by linarith [hact.1.2.1.1]
  have hmass' : s.val.2.1 ≤ (2.1 : ℝ) * r s.val.1 := hact.1.2.1.2
  have hlog : 1 ≤ Real.log s.val.2.1 := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < s.val.2.1)).2
    linarith [Real.exp_one_lt_d9]
  have hlen : 1 ≤ length₂ s.val := by
    simpa only [one_pow, length₂] using pow_le_pow_left₀ zero_le_one hlog 2
  have hden : 10 ≤ s.val.2.1 * length₂ s.val := by
    simpa using mul_le_mul hmass hlen (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have hspace : 0 < spacing s.val := div_pos (by positivity) (by linarith)
  have hspace' : spacing s.val ≤ 1 := by
    apply (div_le_one (by linarith : 0 < s.val.2.1 * length₂ s.val)).2
    linarith [Real.pi_lt_four]
  let s₀ := s.val.2.1 - stopped B s.val - (T.atKey s).d.partner - reserve s.val
  have hentry : (T.atKey s).initial = Driven.nearest (s₀ / spacing s.val) :=
    (T.atKey s).starting
  have hnum : 0 ≤ s₀ := by
    by_contra! hs₀
    have hzero : (T.atKey s).initial = 0 := by
      rw [hentry, Driven.nearest, Nat.ceil_eq_zero.mpr]
      linarith [div_neg_of_neg_of_pos hs₀ hspace]
    have hhi := opening_initialHigh s (T.atKey s)
    rw [hzero] at hhi
    simp only [QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul] at hhi
    have hlo : 0 ≤ threshold s.val := by unfold threshold r; positivity
    linarith
  have hnear : ((T.atKey s).initial : ℝ) ≤ s₀ / spacing s.val + 1 / 2 := by
    rw [hentry, Driven.nearest]
    have hi := Nat.ceil_lt_add_one_of_gt_neg_one
      (show -1 < s₀ / spacing s.val - 1 / 2 by linarith [div_nonneg hnum hspace.le])
    linarith
  have hprod := mul_le_mul_of_nonneg_right hnear hspace.le
  rw [add_mul, div_mul_cancel₀ _ hspace.ne'] at hprod
  have hreserve : 0 ≤ reserve s.val := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hcost := hact.1.2.2.2.1.1
  have hbound : entryPrice s T ≤ 9 * R := by
    unfold entryPrice QG.ScalarModel.BH.IdleLaw.mass
    dsimp [s₀] at hprod
    linarith
  have hpow : (9 : ℝ) ≤ R ^ 4 :=
    (by norm_num : (9 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hR 4)
  have hr : 0 ≤ R := by linarith
  calc
    entryPrice s T ≤ 9 * R := hbound
    _ ≤ R ^ 4 * R := mul_le_mul_of_nonneg_right hpow hr
    _ = R ^ 5 := by ring

theorem terminalCountLaw_supported_cap (P : Photo G Z) (hR : 100 ≤ R) (v : Letters.E) (t : ℝ) :
    ∀ᵐ a ∂terminalCountLaw P v t, a ∈ Icc 0 (R ^ 5) :=
  terminalCountLaw_supported P v t (R ^ 5) (pow_nonneg (by linarith) _)
    (fun _ hs => entryPrice_le_cap Z hR hs)

/-- The mean of the actual spectral reading is the diagonal level
observable on the same physical column. -/
theorem actualLevelLaw_mean (E : Balance N R) (v : Letters.E) (t : ℝ) :
    (∫ a, a ∂actualLevelLaw E A i h v t) =
      (ev (E.V (ordinary x (actualAt A i h t v))) E.level).re := by
  let u := E.V (ordinary x (actualAt A i h t v))
  let S := occupiedLevelSpectrum E
  let := S.finite u
  have hint : Integrable freq (S.law u) := by
    apply (integrable_const (R ^ 5 : ℝ)).mono' freqMeas.aestronglyMeasurable
    filter_upwards [actualLevelLaw_supported (A := A) (i := i) (h := h) E v t] with a ha
    simpa [freq, abs_of_nonneg ha.1] using ha.2
  have hg : Graph S.operator u (E.level u) := by
    rw [show S.operator = everywhere E.level from occupiedLevelSpectrum_operator E]
    exact ⟨trivial, rfl⟩
  change (∫ a, a ∂S.law u) = Complex.re ⟪u, E.level u⟫_ℂ
  calc
    _ = Complex.re (∫ a, freq a ∂S.law u) := by simpa only [freq, RCLike.re_eq_complex_re,
      Complex.ofReal_re] using (integral_re hint)
    _ = _ := congrArg Complex.re (QG.Recognition.graphDiag S freqMeas hg).symm

private theorem abs_integral_le_of_square {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ)
    (hgg : Integrable (fun x => g x ^ 2) μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcost : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ≤ ENNReal.ofReal (δ ^ 2)) :
    |∫ x, g x ∂μ| ≤ δ := by
  let m := ∫ x, g x ∂μ
  have he : (fun x => (g x - m) ^ 2) = fun x => g x ^ 2 - (2*m) * g x + m^2 := by
    funext x
    ring
  have hvar : (∫ x, (g x - m)^2 ∂μ) = (∫ x, g x^2 ∂μ) - m^2 := by
    rw [he, integral_add (f := fun x => g x ^ 2 - (2*m) * g x)
      (g := fun _ => m ^ 2) (hgg.sub (hg.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => g x ^ 2) (g := fun x => (2*m)*g x) hgg (hg.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ x, g x ^ 2 ∂μ) - (2*m)*m + m^2 = _
    ring
  have hnonneg : 0 ≤ ∫ x, (g x - m)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h₂ : (∫ x, g x ^ 2 ∂μ) ≤ δ ^ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgg (.of_forall fun x => sq_nonneg (g x))] at hcost
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg δ)).mp hcost
  rw [hvar] at hnonneg
  change |m| ≤ δ
  apply (sq_le_sq₀ (abs_nonneg m) hδ).mp
  rw [sq_abs]
  linarith

/-- A square-cost comparison controls the mean of the actual level and
photo prices at the same radius, date, smoother and input. -/
theorem levelPrice_mean_of_joint (P : Photo G Z) (E : Balance N R) (v : Letters.E)
    (t δ : ℝ) (hR : 100 ≤ R) (hδ : 0 ≤ δ)
    (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hfst : μ.map Prod.fst = actualLevelLaw E A i h v t)
    (hsnd : μ.map Prod.snd = terminalCountLaw P v t)
    (hcost : (∫⁻ u, ENNReal.ofReal ((u.1 - u.2) ^ 2) ∂μ) ≤ ENNReal.ofReal (δ ^ 2)) :
    |(ev (E.V (ordinary x (actualAt A i h t v))) E.level).re -
      signal P v (fun s r => remaining Z G s r t)| ≤ δ := by
  have h₁ : ∀ᵐ u ∂μ, u.1 ∈ Icc 0 (R ^ 5) := ae_of_ae_map measurable_fst.aemeasurable
    (hfst.symm ▸ actualLevelLaw_supported (A := A) (i := i) (h := h) E v t)
  have h₂ : ∀ᵐ u ∂μ, u.2 ∈ Icc 0 (R ^ 5) := ae_of_ae_map measurable_snd.aemeasurable
    (hsnd.symm ▸ terminalCountLaw_supported_cap P hR v t)
  have hi₁ : Integrable (Prod.fst : Plane → ℝ) μ := by
    apply (integrable_const (R ^ 5 : ℝ)).mono' measurable_fst.aestronglyMeasurable
    filter_upwards [h₁] with u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2
  have hi₂ : Integrable (Prod.snd : Plane → ℝ) μ := by
    apply (integrable_const (R ^ 5 : ℝ)).mono' measurable_snd.aestronglyMeasurable
    filter_upwards [h₂] with u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2
  have hsq : Integrable (fun u : Plane => (u.1 - u.2)^2) μ := by
    apply (integrable_const ((R ^ 5 : ℝ)^2)).mono'
      ((measurable_fst.sub measurable_snd).pow_const _).aestronglyMeasurable
    filter_upwards [h₁, h₂] with u hu hv
    have hab : |u.1 - u.2| ≤ R ^ 5 := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    change ‖(u.1 - u.2) ^ 2‖ ≤ (R ^ 5) ^ 2
    simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hg : Integrable (fun u : Plane => u.1 - u.2) μ := hi₁.sub hi₂
  have hm := abs_integral_le_of_square hg hsq hδ hcost
  have hmap₁ : (∫ a : ℝ, a ∂μ.map Prod.fst) = ∫ u : Plane, u.1 ∂μ :=
    integral_map measurable_fst.aemeasurable (f := fun a : ℝ => a) measurable_id.aestronglyMeasurable
  have hmap₂ : (∫ a : ℝ, a ∂μ.map Prod.snd) = ∫ u : Plane, u.2 ∂μ :=
    integral_map measurable_snd.aemeasurable (f := fun a : ℝ => a) measurable_id.aestronglyMeasurable
  rw [integral_sub hi₁ hi₂, ← hmap₁, ← hmap₂, hfst, hsnd,
    actualLevelLaw_mean, terminalCountLaw_mean] at hm
  exact hm

/-- The single successful comparison supplies both count–level clauses
of `watts` once its mass loss and square cost fit the displayed budget. -/
theorem coupled_and_mean_of_goodPriceLaw (P : Photo G Z) (E : Balance N R) (v : Letters.E)
    (t δ : ℝ) (hR : 100 ≤ R) (hδ : 0 ≤ δ) (hv : ‖v‖ = 1) (good : Measure Plane)
    (hfst : good.map Prod.fst ≤ actualLevelLaw E A i h v t)
    (hsnd : good.map Prod.snd ≤ terminalCountLaw P v t)
    (hcost : (∫⁻ u, ENNReal.ofReal ((u.1 - u.2)^2) ∂good) +
      ENNReal.ofReal ((R ^ 5)^2) * (1 - good univ) ≤ ENNReal.ofReal (δ ^ 2)) :
    |(ev (E.V (ordinary x (actualAt A i h t v))) E.level).re -
      signal P v (fun s r => remaining Z G s r t)| ≤ δ ∧ coupled P E v t δ := by
  let := actualLevelLaw_probability (A := A) (i := i) (h := h) E v t hv
  let := terminalCountLaw_probability P v t hv.le
  obtain ⟨μ, hμ, h₁, h₂, _, hc⟩ := completePriceCoupling _ _ good (R ^ 5) hfst hsnd
    (actualLevelLaw_supported (A := A) (i := i) (h := h) E v t)
    (terminalCountLaw_supported_cap P hR v t)
  let := hμ
  refine ⟨levelPrice_mean_of_joint P E v t δ hR hδ μ h₁ h₂ (hc.trans hcost), ?_⟩
  refine ⟨occupiedLevelSpectrum E, μ, occupiedLevelSpectrum_operator E, hμ, h₁, ?_, hc.trans hcost⟩
  intro S hS
  rw [h₂]
  exact terminalCountLaw_event P v t hv.le S hS

end QG.Scalar.Evaporation
