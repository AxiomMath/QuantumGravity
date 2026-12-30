import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalModePotentials
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCauchySymbolBounds

/-! Mixed-coordinate derivative budgets on the actual outgoing scalar
pre-Cotton leg. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.TerminalActualShearIntegratedJets

open TerminalActualShearSymbol TerminalActualShearJets TerminalActualShearRatioJets
open TerminalActualShearCutJets TerminalContractedPhase TerminalModePotentials
open TerminalContractedPotentials TerminalContractedShell TerminalContractedShellMembership
open TerminalOuterSymbolBudget TerminalCottonInverse TerminalCauchySymbolBounds
open TerminalRadialWindow (Taper)
open QG.Boson.TensorTests (screenCoordinate)
open private symbolCoefficient from QG.Boson.Symbol
open private radius from QG.Boson.Dyadic
open QG.ScalarModel.BH (angularFiber)
open private translatedDirection translatedDirection_apply translatedDirection_norm from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearJets
open private scalarRotation translatedTriple_apply translatedTriple_smooth translatedWeight_joint_smoothAt from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private retainedFactor_contDiffAt angularFiber_contDiffAt distanceSpectrum_contDiff from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalModePotentials
open private slotWeight_contDiffAt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
open private directionalJet_eq_fderiv directionalJet_affine directionalJet_congr from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget
open private directionalJet_mul_le norm_leg_le_radius positive_jet_of_const from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

set_option maxHeartbeats 1100000

/-- The actual first surviving scalar potential spectrum. The spectator
spin is fixed, while its Cartesian momentum will be integrated. -/
def scalarOutgoingSpectrum {c : Constants} (A : Shear c) (T : Taper) (s : Set ℝ)
    (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool) (j : Component)
    (q : Plane) : ℂ :=
  inverseWhiteFactor c.hbar sc q.1 * outgoingModeRepresentative A T s H m a imaginary (sc, j) q

private theorem screenFirst_sc (F : SpinPair → Plane → ℂ) (q : Plane) (j : Component) :
    screenFirst F (sc, j) q = F (sc, j) q := by
  unfold screenFirst
  have he (b : Component) : F (b, j) q * screenCoordinate b q.1 sc =
      if b = sc then F (sc, j) q else 0 := by
    rcases b with ⟨x,y⟩ | b
    · simp [screenCoordinate, sc]
    · cases b
      simp [screenCoordinate, sc]
  simp_rw [he]
  simp

/-- The scalar projection and the inverse Cotton on this slot are exact.
The remaining inverse multiplier is the physical scalar white weight. -/
theorem scalarOutgoingSpectrum_eq_preCotton {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool)
    (j : Component) (q : Plane) :
    scalarOutgoingSpectrum A T s H m a imaginary j q =
      preCottonSpectrum c.hbar
        (column (screenFirst (outgoingModeRepresentative A T s H m a imaginary)) q.2 j) q.1 sc := by
  simp only [scalarOutgoingSpectrum, preCottonSpectrum, inverseCotton_sc, column, screenFirst_sc]

private def outgoingCutWindow (t : ℝ) : Set Plane :=
  {q | t ≤ ‖q.1 + q.2‖ ∧ ∀ l, ‖translatedTriple (q.1 + q.2, q.2) l‖ ∈
    Icc (t / (2 * Real.sqrt (Real.log (2 + 2 / t)))) 2}

private theorem outgoingCutWindow_closed (t : ℝ) : IsClosed (outgoingCutWindow t) := by
  have hQ : Continuous (fun q : Plane => translatedTriple (q.1 + q.2, q.2)) :=
    translatedTriple_smooth.continuous.comp
      ((continuous_fst.add continuous_snd).prodMk continuous_snd)
  have he : {q : Plane | ∀ l, ‖translatedTriple (q.1 + q.2, q.2) l‖ ∈
        Icc (t / (2 * Real.sqrt (Real.log (2 + 2 / t)))) 2} =
      ⋂ l, {q : Plane | ‖translatedTriple (q.1 + q.2, q.2) l‖ ∈
        Icc (t / (2 * Real.sqrt (Real.log (2 + 2 / t)))) 2} := by ext q; simp
  have hL : IsClosed {q : Plane | ∀ l, ‖translatedTriple (q.1 + q.2, q.2) l‖ ∈
      Icc (t / (2 * Real.sqrt (Real.log (2 + 2 / t)))) 2} := by
    rw [he]
    exact isClosed_iInter fun l => isClosed_Icc.preimage (((continuous_apply l).comp hQ).norm)
  exact (isClosed_le continuous_const (continuous_fst.add continuous_snd).norm).inter hL

private theorem outgoingMode_mem_window {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) {t : ℝ} (ht : 0 < t)
    (hT : tsupport T.χ ⊆ Ici t) (s : Set ℝ) (H : Harmonics) (m : ModeIndex)
    (a : ℝ → ℂ) (imaginary : Bool) (i : SpinPair) {q : Plane}
    (hq : outgoingModeRepresentative A T s H m a imaginary i q ≠ 0) :
    q ∈ outgoingCutWindow t := by
  refine ⟨?_, fun l => ?_⟩
  · have hχ : T.χ ‖q.1 + q.2‖ ≠ 0 := fun hz => hq (by
      rw [outgoingModeRepresentative, contractedModeSymbol]
      simp only [retainedFactor, norm_neg, hz, Complex.ofReal_zero, mul_zero, zero_div,
        ite_self, Finset.sum_const_zero, map_zero, zero_mul])
    exact hT (subset_tsupport _ (Function.mem_support.mpr hχ))
  · exact outgoingModeRepresentative_support_band A T s H m a imaginary (symbolCoefficient c)
      hK ht hT i q.2 l (subset_tsupport _ (Function.mem_support.mpr hq))

private theorem outgoingCutWindow_floor_pos {t : ℝ} (ht : 0 < t) :
    0 < t / (2 * Real.sqrt (Real.log (2 + 2 / t))) := by
  have hlog : 0 < Real.log (2 + 2 / t) :=
    Real.log_pos (by linarith [div_pos (show (0 : ℝ) < 2 by norm_num) ht])
  positivity

private theorem outgoingCutWindow_bounds {t : ℝ} {q : Plane} (hq : q ∈ outgoingCutWindow t) :
    ‖q.1‖ ∈ Icc (t / (2 * Real.sqrt (Real.log (2 + 2 / t)))) 2 ∧ ‖q.2‖ ≤ 2 ∧
      ‖q.1 + q.2‖ ∈ Icc t 2 := by
  have h1 := hq.2 1
  have h2 := (hq.2 2).2
  have h0 := (hq.2 0).2
  simp only [translatedTriple_apply, Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right,
    norm_neg, Matrix.cons_val_two] at h1 h2 h0
  exact ⟨h1, h2, hq.1, h0⟩

private theorem actualContractedMode_joint_contDiffAt {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) (i : SpinPair) {q : Plane}
    (hk : q.1 ≠ 0) (hLeg : ∀ j, translatedTriple q j ≠ 0) :
    ContDiffAt ℝ ∞ (contractedModeSymbol A T H m i) q := by
  have hNeg : ContDiffAt ℝ ∞ (fun q : Plane => -q.1) q := contDiffAt_fst.neg
  have hTerm (b : Spins 3) : ContDiffAt ℝ ∞ (fun q : Plane =>
      if (b 1, b 2) = i then actualSymbol c A.cut (translatedTriple q) b *
        retainedFactor T H m (-q.1) (b 0) else 0) q := by
    by_cases h : (b 1, b 2) = i
    · simp only [h, ite_true]
      exact ((actualSymbol_contDiffAt c A.cut b hLeg).comp q
        translatedTriple_smooth.contDiffAt).mul
        (ContDiffAt.comp (g := fun l => retainedFactor T H m l (b 0)) q
          (retainedFactor_contDiffAt T hT H m (b 0) (neg_ne_zero.mpr hk)) hNeg)
    · simpa only [h, ite_false] using (contDiffAt_const (c := (0 : ℂ)))
  change ContDiffAt ℝ ∞ (fun l : Plane => conj (∑ b : Spins 3,
    if (b 1, b 2) = i then A.K (translatedTriple l) b * retainedFactor T H m (-l.1) (b 0)
    else 0)) q
  simp_rw [hK]
  exact RCLike.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp q
    (ContDiffAt.sum fun b _ => hTerm b)

private theorem scalarOutgoingSpectrum_smooth {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    {s : Set ℝ} (hs : MeasurableSet s) {D : ℝ} (hsD : s ⊆ closedBall (0 : ℝ) D)
    (H : Harmonics) (m : ModeIndex) {a : ℝ → ℂ} (ha : IntegrableOn a s)
    (imaginary : Bool) (j : Component) :
    ContDiff ℝ ∞ (scalarOutgoingSpectrum A T s H m a imaginary j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ outgoingCutWindow t
  · obtain ⟨h1, _, h0⟩ := outgoingCutWindow_bounds hq
    have hq₁ := norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le h1.1)
    have hRet := norm_pos_iff.mp (ht.trans_le h0.1)
    have hLeg : ∀ l, translatedTriple (q.1 + q.2, q.2) l ≠ 0 := fun l =>
      norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hq.2 l).1)
    have hAdd : ContDiffAt ℝ ∞ (fun l : Plane => l.1 + l.2) q := contDiffAt_fst.add contDiffAt_snd
    have hPair : ContDiffAt ℝ ∞ (fun l : Plane => (l.1 + l.2, l.2)) q :=
      hAdd.prodMk contDiffAt_snd
    have hNorm : ContDiffAt ℝ ∞ (fun l : Plane => ‖l.1 + l.2‖) q :=
      (contDiffAt_norm ℝ hRet).comp q hAdd
    have hD (b : Bool) : ContDiffAt ℝ ∞
        (fun l : Plane => distanceSpectrum s m imaginary b a ‖l.1 + l.2‖) q :=
      (distanceSpectrum_contDiff hs hsD m imaginary b ha).contDiffAt.comp q hNorm
    have hCon : ContDiffAt ℝ ∞
        (fun l : Plane => contractedModeSymbol A T H m (sc, j) (l.1 + l.2, l.2)) q :=
      ContDiffAt.comp (g := contractedModeSymbol A T H m (sc,j))
        (f := fun l : Plane => (l.1 + l.2, l.2)) q
        (actualContractedMode_joint_contDiffAt hK T hT H m (sc,j) hRet hLeg) hPair
    have hWhite : ContDiffAt ℝ ∞ (fun l : Plane => inverseWhiteFactor c.hbar sc l.1) q := by
      simp only [inverseWhiteFactor]
      exact (slotWeight_contDiffAt c.quantum true hq₁).comp q contDiffAt_fst
    exact hWhite.mul (hCon.mul ((hD false).add (hD true)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(outgoingCutWindow_closed t).isOpen_compl.mem_nhds hq] with l hl
    have h0 : outgoingModeRepresentative A T s H m a imaginary (sc, j) l = 0 :=
      not_ne_iff.mp (fun h => hl (outgoingMode_mem_window hK T ht hBand s H m a imaginary (sc,j) h))
    simp [scalarOutgoingSpectrum, h0]

private theorem firstJet_continuous {F : Plane → ℂ} (hF : ContDiff ℝ ∞ F)
    (u : Space3) (n : ℕ) :
    Continuous (fun q : Plane => directionalJet u n (fun k => F (k, q.2)) q.1) := by
  let L : Space3 →L[ℝ] Plane := (ContinuousLinearMap.id ℝ _).prod 0
  have hL (p k : Space3) : (0, p) + L k = (k, p) := by
    change (0 + k, p + 0) = (k, p)
    simp
  have he (q : Plane) : directionalJet u n (fun k => F (k, q.2)) q.1 =
      iteratedFDeriv ℝ n F q (fun _ => L u) := by
    have hAt : ContDiffAt ℝ ∞ F ((0,q.2) + L q.1) := hF.contDiffAt
    have he' := directionalJet_affine L (0,q.2) u q.1 n hAt
    simp_rw [hL] at he'
    exact he'.trans (directionalJet_eq_fderiv _ _ _ hF.contDiffAt)
  simp_rw [he]
  exact continuous_iff_continuousAt.mpr fun _ =>
    (hF.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).continuousAt.eval continuousAt_const

/-- The squared spectator L² norm of the first-coordinate L¹ jet,
with the two original Cartesian Lebesgue measures. -/
def mixedSpectatorJetSq (F : Plane → ℂ) (u : Space3) (n : ℕ) : ℝ :=
  ∫ p : Space3, (∫ k : Space3, ‖directionalJet u n (fun l => F (l,p)) k‖) ^ 2

private theorem mixedSpectatorJetSq_le {F : Plane → ℂ} (hF : ContDiff ℝ ∞ F)
    (u : Space3) (n : ℕ) {M : ℝ}
    (hZero : ∀ k p, ‖k‖ > 2 ∨ ‖p‖ > 2 → directionalJet u n (fun l => F (l,p)) k = 0)
    (hB : ∀ k p, ‖directionalJet u n (fun l => F (l,p)) k‖ ≤ M) :
    (∀ p : Space3, Integrable (fun k => ‖directionalJet u n (fun l => F (l,p)) k‖)) ∧
    Integrable (fun p : Space3 => (∫ k : Space3, ‖directionalJet u n (fun l => F (l,p)) k‖) ^ 2) ∧
    mixedSpectatorJetSq F u n ≤
      M ^ 2 * volume.real (closedBall (0 : Space3) 2) ^ 3 := by
  let S := closedBall (0 : Space3) 2
  let G := fun q : Plane => ‖directionalJet u n (fun l => F (l,q.2)) q.1‖
  let J := fun p : Space3 => ∫ k : Space3, G (k,p)
  have hG : Continuous G := (firstJet_continuous hF u n).norm
  have hS : MeasurableSet S := measurableSet_closedBall
  have hSfin : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hI (p : Space3) : Integrable (fun k => G (k,p)) := by
    refine ((integrable_indicator_iff hS).mpr (integrableOn_const hSfin :
      IntegrableOn (fun _ : Space3 => M) S)).mono'
        (f := fun k : Space3 => G (k,p)) ?_ ?_
    · have hCont : Continuous (fun k : Space3 => G (k,p)) :=
        hG.comp ((continuous_id : Continuous (id : Space3 → Space3)).prodMk continuous_const)
      exact hCont.aestronglyMeasurable
    · apply ae_of_all
      intro k
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hk : k ∈ S
      · simpa only [indicator_of_mem hk] using hB k p
      · have hk' : 2 < ‖k‖ := by simpa [S, mem_closedBall, dist_zero_right] using hk
        simp only [hZero k p (.inl hk'), norm_zero, indicator_of_notMem hk, le_refl]
  have hJ (p : Space3) : J p ≤ S.indicator (fun _ => M * volume.real S) p := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      have hInd : Integrable (S.indicator (fun _ : Space3 => M)) :=
        (integrable_indicator_iff hS).mpr (integrableOn_const hSfin)
      refine (integral_mono (hI p) hInd ?_).trans_eq ?_
      · intro k
        by_cases hk : k ∈ S
        · simpa only [indicator_of_mem hk] using hB k p
        · have hk' : 2 < ‖k‖ := by simpa [S, mem_closedBall, dist_zero_right] using hk
          simp only [G, hZero k p (.inl hk'), norm_zero, indicator_of_notMem hk, le_refl]
      · rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
    · have hp' : 2 < ‖p‖ := by simpa [S, mem_closedBall, dist_zero_right] using hp
      have he (k : Space3) : G (k,p) = 0 := by simp only [G, hZero k p (.inr hp'), norm_zero]
      simp only [J, he, integral_zero, indicator_of_notMem hp, le_refl]
  have hJsq (p : Space3) : J p ^ 2 ≤ S.indicator (fun _ => (M * volume.real S) ^ 2) p := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      exact pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _)
        (by simpa only [indicator_of_mem hp] using hJ p) _
    · rw [indicator_of_notMem hp]
      have h := (hJ p).trans_eq (indicator_of_notMem hp _)
      rw [le_antisymm h (integral_nonneg fun _ => norm_nonneg _), zero_pow (by norm_num)]
  have hMJ : Measurable J :=
    (hG.measurable.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hInd : Integrable (S.indicator (fun _ : Space3 => (M * volume.real S) ^ 2)) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hSfin)
  have hJInt : Integrable (fun p => J p ^ 2) := hInd.mono'
    (hMJ.pow_const _).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hJsq p)
  refine ⟨hI, hJInt, (integral_mono hJInt hInd hJsq).trans_eq ?_⟩
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
  change volume.real S * (M * volume.real S) ^ 2 = _
  ring

private theorem jet_add_const {f : Space3 → ℂ} (u k p : Space3) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f (k + p)) :
    directionalJet u n (fun l => f (l + p)) k = directionalJet u n f (k + p) := by
  simpa only [ContinuousLinearMap.id_apply, add_comm p] using
    directionalJet_affine (ContinuousLinearMap.id ℝ Space3) p u k n
      (f := f) (by simpa only [ContinuousLinearMap.id_apply, add_comm p] using hf)

private theorem jet_neg_add_const {f : Space3 → ℂ} (u k p : Space3) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f (-(k + p))) :
    directionalJet u n (fun l => f (-(l + p))) k = directionalJet (-u) n f (-(k + p)) := by
  simpa only [neg_apply, ContinuousLinearMap.id_apply, neg_add, add_comm (-p)]
    using directionalJet_affine (-(ContinuousLinearMap.id ℝ Space3)) (-p) u k n
      (f := f) (by simpa only [neg_apply, ContinuousLinearMap.id_apply,
        neg_add, add_comm (-p)] using hf)

private theorem jet_sum {ι : Type*} (I : Finset ι) {f : ι → Space3 → ℂ}
    (u k : Space3) (n : ℕ) (hf : ∀ i ∈ I, ContDiffAt ℝ ∞ (f i) k) :
    directionalJet u n (fun l => ∑ i ∈ I, f i l) k =
      ∑ i ∈ I, directionalJet u n (f i) k := by
  rw [directionalJet_eq_fderiv u k n (ContDiffAt.sum hf),
    iteratedFDeriv_fun_sum_apply (fun i hi => (hf i hi).of_le (by simp)), sum_apply]
  exact Finset.sum_congr rfl fun i hi => (directionalJet_eq_fderiv u k n (hf i hi)).symm

private theorem jet_conj {f : Space3 → ℂ} (u k : Space3) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f k) :
    directionalJet u n (fun l => conj (f l)) k = conj (directionalJet u n f k) := by
  let L : ℂ →L[ℝ] ℂ := RCLike.conjCLE.toContinuousLinearMap
  have hLf : ContDiffAt ℝ ∞ (L ∘ f) k := L.contDiff.contDiffAt.comp k hf
  change directionalJet u n (L ∘ f) k = L (directionalJet u n f k)
  rw [directionalJet_eq_fderiv u k n hLf, directionalJet_eq_fderiv u k n hf,
    L.iteratedFDeriv_comp_left hf (by simp)]
  rfl

private theorem bandProfile_jet_le {F : Space3 → ℂ} {t : ℝ} (ht : 0 < t)
    (hF : ∀ x ≠ 0, ContDiffAt ℝ ∞ F x) (n : ℕ) :
    ∃ B ≥ 0, ∀ x u : Space3, ‖x‖ ∈ Icc t 2 → ‖u‖ = 1 →
      ‖directionalJet u n F x‖ ≤ B := by
  let s := closedBall (0 : Space3) 2 ∩ {x | t ≤ ‖x‖}
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hne (x : Space3) (hx : x ∈ s) : x ≠ 0 := norm_pos_iff.mp (ht.trans_le hx.2)
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ n F)
    (fun x hx => ((hF _ (hne x hx)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  refine ⟨max 0 B, le_max_left _ _, fun x u hx hu => ?_⟩
  have hxs : x ∈ s := ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.2, hx.1⟩
  rw [directionalJet_eq_fderiv u x n (hF x (hne x hxs))]
  exact ((iteratedFDeriv ℝ n F x).le_opNorm (fun _ => u)).trans (by
    simp only [hu, Finset.prod_const_one, mul_one]
    exact (hB x hxs).trans (le_max_right _ _))

/-- The actual cutoff bound and the sealed ratio bound give a common jet
budget on the retained band before differentiating the mode. -/
private theorem actualRaw_jet_le_on_window (c : Constants) (cut : ShearCut)
    {t : ℝ} (ht : 0 < t) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ k p u : Space3, (k,p) ∈ outgoingCutWindow t →
      ‖u‖ = 1 → ∀ (b : Spins 3) (n : ℕ),
      ‖directionalJet u n (fun l => actualSymbol c cut (translatedTriple (l+p,p)) b) k‖ ≤ B n := by
  obtain ⟨C, hC, hCut⟩ := translated_cutWeight_jet_le cut
  choose D hD hRatio using fun n => uncutWhiteSymbol_ratio_jet_le c (M := 2) (by norm_num) n
  let S := 2 / t
  let L := S * Real.sqrt (Real.log (2 + S))
  let δ := min 1 (t / (2 * Real.sqrt (Real.log (2 + 2 / t))))
  have hδ : 0 < δ := lt_min zero_lt_one (outgoingCutWindow_floor_pos ht)
  have hS : 0 < S := div_pos (by norm_num) ht
  have hL : 0 ≤ L := mul_nonneg hS.le (Real.sqrt_nonneg _)
  let BC := fun n => 2 * C n * L ^ n
  let BD := fun n => D n * δ⁻¹ ^ (n + 2)
  have hBC (n) : 0 ≤ BC n := mul_nonneg (mul_nonneg (by norm_num) (hC n)) (pow_nonneg hL _)
  have hBD (n) : 0 ≤ BD n := mul_nonneg (hD n) (pow_nonneg (inv_nonneg.mpr hδ.le) _)
  refine ⟨leibnizConstant BC BD, leibnizConstant_nonneg hBC hBD, fun k p u hk hu b n => ?_⟩
  let q : Plane := (k+p,p)
  have hLeg (l : Fin 3) : δ ≤ ‖translatedTriple q l‖ ∧ ‖translatedTriple q l‖ ≤ 2 :=
    ⟨(min_le_right _ _).trans (hk.2 l).1, (hk.2 l).2⟩
  have hLeg₀ (l : Fin 3) : translatedTriple q l ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hLeg l).1)
  have hRad : t ≤ radius (translatedTriple q) := by
    have h := norm_leg_le_radius (translatedTriple q) 0
    exact hk.1.trans (by simpa only [q, translatedTriple_apply, Matrix.cons_val_zero, norm_neg] using h)
  have hR := ht.trans_le hRad
  have hRet : k+p ≠ 0 := norm_pos_iff.mp (ht.trans_le hk.1)
  let G := fun l : Space3 => (cut.weight (translatedTriple (l,p)) : ℂ)
  let U := fun l : Space3 => uncutWhiteSymbol c (translatedTriple (l,p)) b
  have hGt : ContDiffAt ℝ ∞ G (k+p) :=
    (translatedWeight_joint_smoothAt cut q hRet).comp (k+p) (contDiffAt_id.prodMk contDiffAt_const)
  have hUt : ContDiffAt ℝ ∞ U (k+p) := by
    have hc : ContDiffAt ℝ ∞ (fun l : Space3 => translatedTriple (l,p)) (k+p) :=
      translatedTriple_smooth.contDiffAt.comp (k+p) (contDiffAt_id.prodMk contDiffAt_const)
    exact ContDiffAt.comp (g := fun x => uncutWhiteSymbol c x b) (k+p)
      (uncutWhiteSymbol_contDiffAt c b hLeg₀) hc
  have hG (j : ℕ) : ‖directionalJet u j G (k+p)‖ ≤ BC j * (1 : ℝ) ^ j := by
    rw [one_pow, mul_one]
    have hSr : 2 / radius (translatedTriple q) ≤ S :=
      div_le_div_of_nonneg_left (by norm_num) ht hRad
    have hSr₀ : 0 < 2 / radius (translatedTriple q) := div_pos (by norm_num) hR
    have hLog : Real.sqrt (Real.log (2 + 2 / radius (translatedTriple q))) ≤
        Real.sqrt (Real.log (2 + S)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
    have hSc := mul_le_mul hSr hLog (Real.sqrt_nonneg _) hS.le
    have hb := hCut (k+p) p u j hR
    simp only [hu, mul_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hSr₀.le (Real.sqrt_nonneg _)) hSc _) (mul_nonneg (by norm_num) (hC j)))
  have hU (j : ℕ) : ‖directionalJet u j U (k+p)‖ ≤ BD j * (1 : ℝ) ^ j := by
    rw [translated_uncutWhiteSymbol_jet c b (k+p) p u hLeg₀ j,
      ← funext (translatedDirection_apply u)]
    have h := hRatio j δ hδ (min_le_left _ _) 1 zero_lt_one (translatedTriple q)
      (fun l => by simpa only [mul_one] using hLeg l) (translatedDirection u) b
    simpa only [BD, Real.one_rpow, translatedDirection_norm, hu, one_pow, mul_one] using h
  simp_rw [actualSymbol_eq_cut_smul, Complex.real_smul]
  have he (l : Space3) : (cut.weight (translatedTriple (l+p,p)) : ℂ) *
      uncutWhiteSymbol c (translatedTriple (l+p,p)) b = G (l+p) * U (l+p) := rfl
  simp_rw [he]
  rw [jet_add_const u k p n (hGt.mul hUt)]
  simpa only [one_pow, mul_one] using directionalJet_mul_le u (k+p) n hGt hUt
    zero_le_one hBC hG hU

/-- The uncut angular density carries exactly one inverse power of the
retained radius. The smooth taper is the separate radial factor. -/
private def retainedAngularDensity (H : Harmonics) (m : ModeIndex) (b : Component)
    (k : Space3) : ℂ :=
  scalarRotation b * (angularFiber H m (‖k‖⁻¹ • k) b : ℂ) /
    (‖k‖ : ℂ) / Real.sqrt (2 * Real.pi)

private theorem retainedAngularDensity_smoothAt (H : Harmonics) (m : ModeIndex) (b : Component)
    {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (retainedAngularDensity H m b) k := by
  have hN : ContDiffAt ℝ ∞ (fun l : Space3 => ‖l‖) k := contDiffAt_norm ℝ hk
  have hN₀ := norm_ne_zero_iff.mpr hk
  have hDir : ContDiffAt ℝ ∞ (fun l : Space3 => ‖l‖⁻¹ • l) k := (hN.inv hN₀).smul contDiffAt_id
  have hAng : ContDiffAt ℝ ∞ (fun l : Space3 => angularFiber H m (‖l‖⁻¹ • l) b) k :=
    ContDiffAt.comp (f := fun l : Space3 => ‖l‖⁻¹ • l) k
      (angularFiber_contDiffAt H m b (smul_ne_zero (inv_ne_zero hN₀) hk)) hDir
  have hA : ContDiffAt ℝ ∞ (fun l : Space3 => (angularFiber H m (‖l‖⁻¹ • l) b : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k hAng
  have hNc : ContDiffAt ℝ ∞ (fun l : Space3 => (‖l‖ : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k hN
  have hRot : ContDiffAt ℝ ∞ (fun _ : Space3 => scalarRotation b) k := contDiffAt_const
  unfold retainedAngularDensity
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    ((hRot.mul hA).mul (hNc.inv (Complex.ofReal_ne_zero.mpr hN₀))).div_const
      (Real.sqrt (2 * Real.pi) : ℂ)

private theorem retainedAngularDensity_homogeneous (H : Harmonics) (m : ModeIndex) (b : Component) :
    Homogeneous (-1) (retainedAngularDensity H m b) := by
  intro r hr k hk
  have hN : ‖r • k‖ = r * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hDir : ‖r • k‖⁻¹ • (r • k) = ‖k‖⁻¹ • k := by
    rw [hN, smul_smul, show (r * ‖k‖)⁻¹ * r = ‖k‖⁻¹ by
      field_simp [hr.ne', norm_ne_zero_iff.mpr hk]]
  unfold retainedAngularDensity
  rw [hDir]
  simp only [hN, Complex.ofReal_mul, Complex.real_smul,
    Real.rpow_neg_one]
  have hs : (0 : ℂ) ≠ ↑(Real.sqrt (2 * Real.pi)) := by
    exact (Complex.ofReal_ne_zero.mpr (by positivity)).symm
  rw [Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk),
    hs.symm]

private theorem retainedFactor_jet_le_on_band (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ (x u : Space3) (b : Component) (n : ℕ),
      ‖x‖ ∈ Icc t 2 → ‖u‖ = 1 → ‖directionalJet u n (fun l => retainedFactor T H m l b) x‖ ≤ B n := by
  choose C hC hAng using fun (b : Component) (n : ℕ) =>
    homogeneous_jet_le (-1) (fun _ h => retainedAngularDensity_smoothAt H m b h)
      (retainedAngularDensity_homogeneous H m b) n
  choose D hD hTaper using fun n => bandProfile_jet_le ht
    (F := fun x => (T.χ ‖x‖ : ℂ)) (fun x hx =>
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (hT.contDiffAt.comp x (contDiffAt_norm ℝ hx))) n
  let E := fun n => (∑ b, C b n) * t⁻¹ ^ (n + 1)
  have hE (n) : 0 ≤ E n := mul_nonneg (Finset.sum_nonneg fun b _ => hC b n)
    (pow_nonneg (inv_nonneg.mpr ht.le) _)
  refine ⟨leibnizConstant E D, leibnizConstant_nonneg hE hD, fun x u b n hx hu => ?_⟩
  have hx₀ := norm_pos_iff.mp (ht.trans_le hx.1)
  have hRadAt : ContDiffAt ℝ ∞ (fun x => (T.χ ‖x‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hT.contDiffAt.comp x (contDiffAt_norm ℝ hx₀))
  have hAng' (j : ℕ) :
      ‖directionalJet u j (retainedAngularDensity H m b) x‖ ≤ E j * (1 : ℝ) ^ j := by
    rw [one_pow, mul_one]
    have hb := hAng b j u x hu hx₀
    rw [show -1 - (j : ℝ) = -((j + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← inv_pow] at hb
    exact hb.trans (mul_le_mul
      (Finset.single_le_sum (fun l _ => hC l j) (Finset.mem_univ b))
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
        ((inv_le_inv₀ (norm_pos_iff.mpr hx₀) ht).mpr hx.1) _)
      (by positivity) (Finset.sum_nonneg fun l _ => hC l j))
  have he (x : Space3) : retainedFactor T H m x b =
      retainedAngularDensity H m b x * (T.χ ‖x‖ : ℂ) := by
    simp only [retainedFactor, retainedAngularDensity, div_eq_mul_inv]
    ring
  simp_rw [he]
  simpa only [one_pow, mul_one] using directionalJet_mul_le u x n
    (retainedAngularDensity_smoothAt H m b hx₀) hRadAt zero_le_one hE
    (fun j => by simpa only [one_pow, mul_one] using hAng' j)
    (fun j => by simpa only [one_pow, mul_one] using hTaper j x u hx hu)

private theorem actualMode_jet_le_on_window {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ k p u : Space3, (k,p) ∈ outgoingCutWindow t →
      ‖u‖ = 1 → ∀ i n,
      ‖directionalJet u n (fun l => contractedModeSymbol A T H m i (l+p,p)) k‖ ≤ B n := by
  obtain ⟨R, hR, hRaw⟩ := actualRaw_jet_le_on_window c A.cut ht
  obtain ⟨D, hD, hRet⟩ := retainedFactor_jet_le_on_band T hT H m ht
  let B := fun n => ∑ _ : Spins 3, leibnizConstant R D n
  have hB (n : ℕ) := Finset.sum_nonneg (s := (Finset.univ : Finset (Spins 3)))
    fun _ _ => leibnizConstant_nonneg hR hD n
  refine ⟨B, hB, fun k p u hk hu i n => ?_⟩
  have hLeg (l : Fin 3) : translatedTriple (k+p,p) l ≠ 0 :=
    norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hk.2 l).1)
  have hBand := (outgoingCutWindow_bounds hk).2.2
  have hRet₀ : -(k+p) ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (ht.trans_le hBand.1))
  let Raw := fun (b : Spins 3) (l : Space3) => A.K (translatedTriple (l+p,p)) b
  let Ret := fun (b : Spins 3) (l : Space3) => retainedFactor T H m (-(l+p)) (b 0)
  have hRawAt (b : Spins 3) : ContDiffAt ℝ ∞ (Raw b) k := by
    simp only [Raw, hK]
    have hT : ContDiffAt ℝ ∞ (fun l : Space3 => translatedTriple (l+p,p)) k :=
      translatedTriple_smooth.contDiffAt.comp k
        ((contDiffAt_id.add contDiffAt_const).prodMk contDiffAt_const)
    exact ContDiffAt.comp (g := fun x => actualSymbol c A.cut x b) k
      (actualSymbol_contDiffAt c A.cut b hLeg) hT
  have hRetBase (b : Spins 3) : ContDiffAt ℝ ∞ (fun l => retainedFactor T H m l (b 0)) (-(k+p)) :=
    retainedFactor_contDiffAt T hT H m (b 0) hRet₀
  have hRetAt (b : Spins 3) : ContDiffAt ℝ ∞ (Ret b) k :=
    (hRetBase b).comp k (contDiffAt_id.add contDiffAt_const).neg
  let f := fun (b : Spins 3) (l : Space3) => if (b 1, b 2) = i then Raw b l * Ret b l else 0
  have hf (b : Spins 3) : ContDiffAt ℝ ∞ (f b) k := by
    by_cases hb : (b 1,b 2) = i
    · simpa only [f, hb, ite_true] using (hRawAt b).mul (hRetAt b)
    · simpa only [f, hb, ite_false] using (contDiffAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (n := ∞) (x := k))
  have hj (b : Spins 3) : ‖directionalJet u n (f b) k‖ ≤ leibnizConstant R D n := by
    by_cases hb : (b 1,b 2) = i
    · simp only [f, hb, ite_true]
      simpa only [one_pow, mul_one] using directionalJet_mul_le u k n
        (hRawAt b) (hRetAt b) zero_le_one hR
        (fun l => by simpa only [Raw, hK, one_pow, mul_one] using hRaw k p u hk hu b l)
        (fun l => by
          rw [one_pow, mul_one, show directionalJet u l (Ret b) k =
            directionalJet (-u) l (fun x => retainedFactor T H m x (b 0)) (-(k+p)) from
              jet_neg_add_const u k p l (hRetBase b)]
          exact hRet _ _ _ _ (by simpa only [norm_neg] using hBand) (by simpa only [norm_neg] using hu))
    · have hz : directionalJet u n (fun _ : Space3 => (0 : ℂ)) k = 0 := by
        cases n with
        | zero => rfl
        | succ n => exact positive_jet_of_const u k n.succ_ne_zero 0
      simp only [f, hb, ite_false, hz, norm_zero]
      exact leibnizConstant_nonneg hR hD n
  change ‖directionalJet u n (fun l => conj (∑ b, f b l)) k‖ ≤ B n
  rw [jet_conj u k n (ContDiffAt.sum fun b _ => hf b),
    Complex.norm_conj, jet_sum Finset.univ u k n (fun b _ => hf b)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hj b)

private theorem scalarJet_zero_off_window {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) {t : ℝ} (ht : 0 < t)
    (hBand : tsupport T.χ ⊆ Ici t) (s : Set ℝ) (H : Harmonics) (m : ModeIndex)
    (a : ℝ → ℂ) (imaginary : Bool) (j : Component) (u k p : Space3) (n : ℕ)
    (hk : (k,p) ∉ outgoingCutWindow t) :
    directionalJet u n (fun l => scalarOutgoingSpectrum A T s H m a imaginary j (l,p)) k = 0 := by
  have hClosed : IsClosed ((fun l : Space3 => (l,p)) ⁻¹' outgoingCutWindow t) :=
    (outgoingCutWindow_closed t).preimage (continuous_id.prodMk continuous_const)
  have hSupp : tsupport (fun l => scalarOutgoingSpectrum A T s H m a imaginary j (l,p)) ⊆
      (fun l : Space3 => (l,p)) ⁻¹' outgoingCutWindow t := by
    apply closure_minimal _ hClosed
    intro l hl
    have hNe : outgoingModeRepresentative A T s H m a imaginary (sc,j) (l,p) ≠ 0 :=
      fun h => Function.mem_support.mp hl (by simp [scalarOutgoingSpectrum, h])
    exact outgoingMode_mem_window hK T ht hBand s H m a imaginary (sc,j) hNe
  exact Function.notMem_support.mp
    (fun h => hk (hSupp (directionalJet_support u n _ (subset_tsupport _ h))))

private theorem jet_bound_of_unit {f : Space3 → ℂ} {k : Space3} (hf : ContDiffAt ℝ ∞ f k)
    (n : ℕ) (u : Space3) {B : ℝ} (hB : ∀ v : Space3, ‖v‖ = 1 → ‖directionalJet v n f k‖ ≤ B) :
    ‖directionalJet u n f k‖ ≤ B * ‖u‖ ^ n := by
  let v := if u = 0 then axis (0 : Axis) else ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    by_cases hu : u = 0
    · simp [v, hu, axis, PiLp.norm_single]
    · simp [v, hu, norm_smul]
  have huv : ‖u‖ • v = u := by
    by_cases hu : u = 0
    · simp [hu]
    · simp [v, hu, smul_smul]
  have he :
      directionalJet u n f k = (‖u‖ ^ n) • directionalJet v n f k := by
    rw [directionalJet_eq_fderiv u k n hf, directionalJet_eq_fderiv v k n hf]
    conv_lhs => rw [← huv]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ n f k).map_smul_univ (fun _ => ‖u‖) (fun _ => v)
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB v hv) (pow_nonneg (norm_nonneg _) _)

/-- A budget for the literal two signed distance spectra after composition
with the retained Cartesian radius. It is needed only on the positive
retained band and for unit directions. -/
def OutgoingDistanceJetBudget (s : Set ℝ) (m : ModeIndex) (a : ℝ → ℂ)
    (imaginary : Bool) (t : ℝ) (E : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ E n) ∧ ∀ n (x u : Space3), ‖x‖ ∈ Icc t 2 → ‖u‖ = 1 →
    ‖directionalJet u n (fun l => distanceSpectrum s m imaginary false a ‖l‖ +
      distanceSpectrum s m imaginary true a ‖l‖) x‖ ≤ E n

/-- Compactly supported integrable distance data always supply a finite
budget. This existence result places no scale estimate on the budget. -/
theorem outgoingDistanceJetBudget_exists {s : Set ℝ} (hs : MeasurableSet s)
    {D : ℝ} (hsD : s ⊆ closedBall (0 : ℝ) D) {a : ℝ → ℂ} (ha : IntegrableOn a s)
    (m : ModeIndex) (imaginary : Bool) {t : ℝ} (ht : 0 < t) :
    ∃ E, OutgoingDistanceJetBudget s m a imaginary t E := by
  have hF (x : Space3) (hx : x ≠ 0) : ContDiffAt ℝ ∞
      (fun l => distanceSpectrum s m imaginary false a ‖l‖ +
        distanceSpectrum s m imaginary true a ‖l‖) x :=
    ((distanceSpectrum_contDiff hs hsD m imaginary false ha).contDiffAt.comp x (contDiffAt_norm ℝ hx)).add
      ((distanceSpectrum_contDiff hs hsD m imaginary true ha).contDiffAt.comp x (contDiffAt_norm ℝ hx))
  choose E hE hBound using fun n => bandProfile_jet_le ht hF n
  exact ⟨E, hE, hBound⟩

/-- The literal first surviving scalar leg has an L¹ Cartesian jet on
each spectator fibre and a squared L² spectator budget. The coefficient
B is uniform in the distance data, the spectator spin and the jet
direction. Its suppliers are the physical cut, the uncut symbol, the
retained angular mode and taper, and the scalar white multiplier on
the positive surviving band. E supplies only the literal distance jets. -/
theorem scalarOutgoingSpectrum_mixedSpectatorJetSq_le
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut)
    (T : Taper) (hT : ContDiff ℝ ∞ T.χ) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {D : ℝ}, s ⊆ closedBall (0 : ℝ) D →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s → ∀ (imaginary : Bool) (E : ℕ → ℝ),
      OutgoingDistanceJetBudget s m a imaginary t E → ∀ (j : Component) (u : Space3) (n : ℕ),
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      (∀ p : Space3, Integrable (fun k => ‖directionalJet u n (fun l => F (l,p)) k‖)) ∧
      Integrable (fun p : Space3 => (∫ k : Space3, ‖directionalJet u n (fun l => F (l,p)) k‖) ^ 2) ∧
      mixedSpectatorJetSq F u n ≤
        (leibnizConstant B E n * ‖u‖ ^ n) ^ 2 * volume.real (closedBall (0 : Space3) 2) ^ 3 := by
  obtain ⟨M, hM, hMode⟩ := actualMode_jet_le_on_window hK T hT H m ht
  have hWhiteAt (x : Space3) (hx : x ≠ 0) :
      ContDiffAt ℝ ∞ (inverseWhiteFactor c.hbar sc) x := by
    change ContDiffAt ℝ ∞ (fun l => (slotWeight c.hbar true l : ℂ)) x
    exact slotWeight_contDiffAt c.quantum true hx
  choose W hW hWhite using fun n => bandProfile_jet_le (outgoingCutWindow_floor_pos ht) hWhiteAt n
  refine ⟨leibnizConstant W M, leibnizConstant_nonneg hW hM, ?_⟩
  intro s hs D hsD a ha imaginary E hE j u n
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  have hF : ContDiff ℝ ∞ F := scalarOutgoingSpectrum_smooth hK T hT ht hBand hs hsD H m ha imaginary j
  have hZero (k p : Space3) (hk : (k,p) ∉ outgoingCutWindow t) :
      directionalJet u n (fun l => F (l,p)) k = 0 :=
    scalarJet_zero_off_window hK T ht hBand s H m a imaginary j u k p n hk
  apply mixedSpectatorJetSq_le hF u n
  · intro k p hk
    apply hZero k p
    intro hwin
    obtain ⟨h1, h2, _⟩ := outgoingCutWindow_bounds hwin
    exact hk.elim (not_lt_of_ge h1.2) (not_lt_of_ge h2)
  · intro k p
    by_cases hk : (k,p) ∈ outgoingCutWindow t
    · have hSlice : ContDiff ℝ ∞ (fun l : Space3 => F (l,p)) :=
        hF.comp (contDiff_id.prodMk contDiff_const)
      apply jet_bound_of_unit hSlice.contDiffAt
      intro v hv
      obtain ⟨h1, _, h0⟩ := outgoingCutWindow_bounds hk
      have h1₀ := norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le h1.1)
      have h0₀ := norm_pos_iff.mp (ht.trans_le h0.1)
      have hLeg (l : Fin 3) : translatedTriple (k+p,p) l ≠ 0 :=
        norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hk.2 l).1)
      let U := inverseWhiteFactor c.hbar sc
      let G := fun l : Space3 => contractedModeSymbol A T H m (sc,j) (l+p,p)
      let V := fun x : Space3 => distanceSpectrum s m imaginary false a ‖x‖ +
        distanceSpectrum s m imaginary true a ‖x‖
      have hG : ContDiffAt ℝ ∞ G k :=
        ContDiffAt.comp (g := contractedModeSymbol A T H m (sc,j)) k
          (actualContractedMode_joint_contDiffAt hK T hT H m (sc,j) h0₀ hLeg)
          ((contDiffAt_id.add contDiffAt_const).prodMk contDiffAt_const)
      have hV : ContDiffAt ℝ ∞ V (k+p) :=
        ((distanceSpectrum_contDiff hs hsD m imaginary false ha).contDiffAt.comp (k+p)
          (contDiffAt_norm ℝ h0₀)).add
          ((distanceSpectrum_contDiff hs hsD m imaginary true ha).contDiffAt.comp (k+p)
            (contDiffAt_norm ℝ h0₀))
      have hUG (i : ℕ) : ‖directionalJet v i (fun l => U l * G l) k‖ ≤ leibnizConstant W M i := by
        simpa only [one_pow, mul_one] using directionalJet_mul_le v k i (hWhiteAt k h1₀) hG
          zero_le_one hW (fun l => by simpa only [one_pow, mul_one] using hWhite l k v h1 hv)
          (fun l => by simpa only [one_pow, mul_one] using hMode k p v hk hv (sc,j) l)
      have hTranslated : ContDiffAt ℝ ∞ (fun l : Space3 => V (l+p)) k :=
        hV.comp k (contDiffAt_id.add contDiffAt_const)
      have he : (fun l : Space3 => F (l,p)) = fun l => (U l * G l) * V (l+p) := by
        funext l
        exact (mul_assoc (U l) (G l) (V (l+p))).symm
      rw [he]
      simpa only [one_pow, mul_one] using directionalJet_mul_le v k n
        ((hWhiteAt k h1₀).mul hG) hTranslated zero_le_one (leibnizConstant_nonneg hW hM)
        (fun l => by simpa only [one_pow, mul_one] using hUG l)
        (fun l => by
          rw [one_pow, mul_one, jet_add_const v k p l hV]
          exact hE.2 l (k+p) v h0 hv)
    · rw [hZero k p hk, norm_zero]
      exact mul_nonneg (leibnizConstant_nonneg (leibnizConstant_nonneg hW hM) hE.1 _)
        (pow_nonneg (norm_nonneg _) _)

end QG.Scalar.Evaporation.TerminalActualShearIntegratedJets
