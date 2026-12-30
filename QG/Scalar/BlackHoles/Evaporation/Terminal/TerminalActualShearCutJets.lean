import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets

/-! Directional jets of the literal radial and leg cutoffs. -/

noncomputable section

open Filter Set
open scoped Classical ContDiff Topology
open QG.ScalarModel QG.Boson

namespace QG.Scalar.Evaporation.TerminalActualShearCutJets

open TerminalActualShearJets TerminalActualShearRatioJets TerminalContractedPhase
open TerminalOuterSymbolBudget
open private scale radius weightTerm weight_eq radialTerm rho_mem mu_bounds from QG.Boson.Dyadic
open private radius_sq_smooth radius_smoothAt cut_smooth translatedTriple_apply
  translatedTriple_smooth weightTerm_smoothAt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private directionalJet_congr directionalJet_affine directionalJet_eq_fderiv
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget
open private translatedDirection translatedDirection_apply translatedDirection_norm
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearJets
open private log_two_add_scale_ge_one from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets

set_option maxHeartbeats 850000

private def apertureScale (cut : ShearCut) (i : ℕ) : ℝ :=
  scale cut i * Real.sqrt (Real.log (2 + scale cut i))

private theorem scale_ge_one (cut : ShearCut) (i : ℕ) : 1 ≤ scale cut i := by
  unfold scale
  exact one_le_pow₀ (by norm_num)

private theorem scale_pos (cut : ShearCut) (i : ℕ) : 0 < scale cut i :=
  zero_lt_one.trans_le (scale_ge_one cut i)

private theorem apertureScale_ge_scale (cut : ShearCut) (i : ℕ) :
    scale cut i ≤ apertureScale cut i := by
  have h := log_two_add_scale_ge_one (scale_ge_one cut i)
  have hS : 1 ≤ Real.sqrt (Real.log (2 + scale cut i)) :=
    (Real.le_sqrt zero_le_one (zero_le_one.trans h)).mpr (by simpa using h)
  exact le_mul_of_one_le_right (scale_pos cut i).le hS

private theorem radius_continuous : Continuous radius :=
  Real.continuous_sqrt.comp radius_sq_smooth.continuous

private theorem norm_leg_le_radius (k : Shell 3) (j : Fin 3) : ‖k j‖ ≤ radius k := by
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg ‖k i‖)).mpr
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖k i‖) (Finset.mem_univ j)

private theorem norm_shell_le_radius (k : Shell 3) : ‖k‖ ≤ radius k :=
  (pi_norm_le_iff_of_nonempty k).mpr (norm_leg_le_radius k)

private theorem radius_smul_of_nonneg (s : ℝ) (hs : 0 ≤ s) (k : Shell 3) :
    radius (s • k) = s * radius k := by
  simp only [radius, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

/-- A closed support window for the literal physical dyadic term and
all its derivatives. The radial factor retains the actual topological
support of the bump. Each leg may meet the lower aperture boundary. -/
def weightTermWindow (cut : ShearCut) (i : ℕ) : Set (Shell 3) :=
  {k | scale cut i * radius k ∈ tsupport cut.rho ∧ ∀ j, 1 ≤ apertureScale cut i * ‖k j‖}

private theorem weightTermWindow_closed (cut : ShearCut) (i : ℕ) :
    IsClosed (weightTermWindow cut i) := by
  have hρ : IsClosed {k : Shell 3 | scale cut i * radius k ∈ tsupport cut.rho} :=
    (isClosed_closure : IsClosed (tsupport cut.rho)).preimage (continuous_const.mul radius_continuous)
  have hμ : IsClosed {k : Shell 3 | ∀ j, 1 ≤ apertureScale cut i * ‖k j‖} := by
    have he : {k : Shell 3 | ∀ j, 1 ≤ apertureScale cut i * ‖k j‖} =
        ⋂ j, {k : Shell 3 | 1 ≤ apertureScale cut i * ‖k j‖} := by ext k; simp
    rw [he]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (continuous_const.mul (continuous_apply j).norm)
  exact hρ.inter hμ

private theorem mem_weightTermWindow_of_ne_zero {cut : ShearCut} {i : ℕ} {k : Shell 3}
    (h : weightTerm cut k i ≠ 0) : k ∈ weightTermWindow cut i := by
  refine ⟨subset_tsupport _ (Function.mem_support.mpr ?_), fun j => ?_⟩
  · intro hz
    exact h (by simp [weightTerm, radialTerm, hz])
  · exact (dyadicWeightTerm_frequency h j).1.le

private theorem weightTerm_eventuallyEq_zero {cut : ShearCut} {i : ℕ} {k : Shell 3}
    (hk : k ∉ weightTermWindow cut i) :
    (fun l => (weightTerm cut l i : ℂ)) =ᶠ[𝓝 k] fun _ => 0 := by
  filter_upwards [(weightTermWindow_closed cut i).isOpen_compl.mem_nhds hk] with l hl
  have hzero : weightTerm cut l i = 0 :=
    not_ne_iff.mp (fun h => hl (mem_weightTermWindow_of_ne_zero h))
  rw [hzero, Complex.ofReal_zero]

/-- A nonzero jet of any order remains in the closed cut window. -/
theorem weightTerm_jet_mem_window {cut : ShearCut} {i n : ℕ} {k u : Shell 3}
    (h : directionalJet u n (fun l => (weightTerm cut l i : ℂ)) k ≠ 0) :
    k ∈ weightTermWindow cut i := by
  by_contra hk
  apply h
  rw [directionalJet_congr u n (weightTerm_eventuallyEq_zero hk)]
  have he := directionalJet_support u n (fun _ : Shell 3 => (0 : ℂ))
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have hh : k ∈ tsupport (0 : Shell 3 → ℂ) := he hm
  simp at hh

/-- The topological support of each term jet lies in the same window. -/
theorem weightTerm_jet_tsupport_subset (cut : ShearCut) (i n : ℕ) (u : Shell 3) :
    tsupport (directionalJet u n (fun k => (weightTerm cut k i : ℂ))) ⊆ weightTermWindow cut i :=
  closure_minimal (fun _ h => weightTerm_jet_mem_window (Function.mem_support.mp h))
    (weightTermWindow_closed cut i)

section Pointwise

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem positive_jet_of_const (u x : E) {n : ℕ} (hn : n ≠ 0) (a : ℂ) :
    directionalJet u n (fun _ => a) x = 0 := by
  rw [directionalJet_eq_fderiv u x n contDiffAt_const, iteratedFDeriv_const_of_ne hn]
  rfl

private theorem profile_jet_le [ProperSpace E] {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (b : ℂ) (hTail : ∀ x : E, 2 < ‖x‖ → f x = b) (n : ℕ) :
    ∃ D ≥ 0, ∀ x u : E, ‖directionalJet u n f x‖ ≤ D * ‖u‖ ^ n := by
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).continuousOn
  refine ⟨max ‖b‖ D, (norm_nonneg b).trans (le_max_left _ _), fun x u => ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · have hx' : x ∈ Metric.closedBall (0 : E) 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    rw [directionalJet_eq_fderiv u x n hf.contDiffAt]
    exact ((iteratedFDeriv ℝ n f x).le_opNorm (fun _ => u)).trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right ((hD x hx').trans (le_max_right _ _)) (by positivity))
  · have hNear : f =ᶠ[𝓝 x] (fun _ => b) := by
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt (lt_of_not_ge hx)]
        with y hy
      exact hTail y hy
    rw [directionalJet_congr u n hNear]
    by_cases hn : n = 0
    · subst n
      simpa only [directionalJet, id_eq, pow_zero, mul_one] using le_max_left ‖b‖ D
    · rw [positive_jet_of_const u x hn b, norm_zero]
      positivity

private theorem linear_profile_jet_le {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (L : G →L[ℝ] E) (u x : G) (n : ℕ) {D r : ℝ} (hD : 0 ≤ D)
    (hB : ∀ y v : E, ‖directionalJet v n f y‖ ≤ D * ‖v‖ ^ n) (hL : ‖L u‖ ≤ r) :
    ‖directionalJet u n (fun l => f (L l)) x‖ ≤ D * r ^ n := by
  have he := directionalJet_affine L (0 : E) u x n (f := f)
    (by simpa only [zero_add] using hf.contDiffAt (x := L x))
  simp only [zero_add] at he
  rw [he]
  exact (hB (L x) (L u)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL _) hD)

private theorem directionalJet_mul_le (u x : E) (n : ℕ) {f g : E → ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) {r : ℝ} (hr : 0 ≤ r)
    {B D : ℕ → ℝ} (hB₀ : ∀ j, 0 ≤ B j)
    (hB : ∀ j, ‖directionalJet u j f x‖ ≤ B j * r ^ j)
    (hD : ∀ j, ‖directionalJet u j g x‖ ≤ D j * r ^ j) :
    ‖directionalJet u n (fun l => f l * g l) x‖ ≤ leibnizConstant B D n * r ^ n := by
  rw [directionalJet_mul u x n hf hg, leibnizConstant, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (n.choose j : ℝ) * (B j * r ^ j) * (D (n - j) * r ^ (n - j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)) (hD (n - j))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB₀ j) (pow_nonneg hr _)))
    _ = _ := by
      rw [show r ^ n = r ^ j * r ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hjn]]
      ring

end Pointwise

private def radialProfile (cut : ShearCut) (k : Shell 3) : ℂ := cut.rho (radius k)
private def apertureProfile (cut : ShearCut) (p : Space3) : ℂ := cut.mu ‖p‖

private theorem radialProfile_zero {cut : ShearCut} {k : Shell 3}
    (hk : radius k ≤ 1 / 2 ∨ 2 ≤ radius k) : radialProfile cut k = 0 := by
  have h : cut.rho (radius k) = 0 := by
    by_contra hn
    have hmem := rho_mem cut hn
    exact hk.elim (fun h => (not_lt_of_ge h) hmem.1) (fun h => (not_lt_of_ge h) hmem.2)
  simp only [radialProfile, h, Complex.ofReal_zero]

private theorem radialProfile_smooth (cut : ShearCut) : ContDiff ℝ ∞ (radialProfile cut) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : 0 < radius k
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((cut_smooth cut).1.contDiffAt.comp k (radius_smoothAt hk))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hl : radius k < 1 / 2 := (le_of_not_gt hk).trans_lt (by norm_num)
    filter_upwards [radius_continuous.continuousAt.eventually_lt continuousAt_const hl] with l h
    exact radialProfile_zero (.inl h.le)

private theorem apertureProfile_smooth (cut : ShearCut) : ContDiff ℝ ∞ (apertureProfile cut) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hl : ‖k‖ < 1 := by simp [hk]
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hl] with l h
    simp only [apertureProfile, cut.step.2.1 _ h.le, Complex.ofReal_zero]
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((cut_smooth cut).2.contDiffAt.comp k (contDiffAt_norm ℝ hk))

private theorem radialFactor_jet_le (cut : ShearCut) (n : ℕ) :
    ∃ D ≥ 0, ∀ (i : ℕ) (k u : Shell 3),
      ‖directionalJet u n (fun l => (radialTerm cut (radius l) i : ℂ)) k‖ ≤
        D * (scale cut i * ‖u‖) ^ n := by
  obtain ⟨D, hD, hB⟩ := profile_jet_le (radialProfile_smooth cut) 0
    (fun k hk => radialProfile_zero (.inr (hk.le.trans (norm_shell_le_radius k)))) n
  refine ⟨D, hD, fun i k u => ?_⟩
  let L : Shell 3 →L[ℝ] Shell 3 := scale cut i • ContinuousLinearMap.id ℝ _
  have hL (v : Shell 3) : L v = scale cut i • v := rfl
  have he (v : Shell 3) : radialProfile cut (L v) = (radialTerm cut (radius v) i : ℂ) := by
    rw [hL, radialProfile, radialTerm, radius_smul_of_nonneg _ (scale_pos cut i).le]
  rw [← funext he]
  apply linear_profile_jet_le (radialProfile_smooth cut) L u k n hD hB
  rw [hL, norm_smul, Real.norm_of_nonneg (scale_pos cut i).le]

private theorem apertureFactor_jet_le (cut : ShearCut) (n : ℕ) :
    ∃ D ≥ 0, ∀ (A : ℝ), 0 ≤ A → ∀ (j : Fin 3) (k u : Shell 3),
      ‖directionalJet u n (fun l => (cut.mu (A * ‖l j‖) : ℂ)) k‖ ≤ D * (A * ‖u‖) ^ n := by
  obtain ⟨D, hD, hB⟩ := profile_jet_le (apertureProfile_smooth cut) 1
    (fun k hk => by simp only [apertureProfile, cut.step.2.2 _ hk.le, Complex.ofReal_one]) n
  refine ⟨D, hD, fun A hA j k u => ?_⟩
  let L : Shell 3 →L[ℝ] Space3 := A • ContinuousLinearMap.proj j
  have hL (v : Shell 3) : L v = A • v j := rfl
  have he (v : Shell 3) : apertureProfile cut (L v) = (cut.mu (A * ‖v j‖) : ℂ) := by
    rw [apertureProfile, hL, norm_smul, Real.norm_of_nonneg hA]
  rw [← funext he]
  apply linear_profile_jet_le (apertureProfile_smooth cut) L u k n hD hB
  rw [hL, norm_smul, Real.norm_of_nonneg hA]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hA

/-- Positive-order legs only differentiate through the physical step
transition. This records the two plateau boundaries in its argument. -/
theorem apertureFactor_jet_transition (cut : ShearCut) (A : ℝ) (j : Fin 3) (u k : Shell 3)
    {n : ℕ} (hn : n ≠ 0)
    (h : directionalJet u n (fun l => (cut.mu (A * ‖l j‖) : ℂ)) k ≠ 0) :
    A * ‖k j‖ ∈ Icc (1 : ℝ) 2 := by
  have hCont : Continuous (fun l : Shell 3 => A * ‖l j‖) :=
    continuous_const.mul (continuous_apply j).norm
  constructor
  · by_contra hLow
    have hLocal : (fun l : Shell 3 => (cut.mu (A * ‖l j‖) : ℂ)) =ᶠ[𝓝 k] fun _ => 0 := by
      filter_upwards [hCont.continuousAt.eventually_lt continuousAt_const (lt_of_not_ge hLow)]
        with l hl
      simp only [cut.step.2.1 _ hl.le, Complex.ofReal_zero]
    exact h ((directionalJet_congr u n hLocal).trans (positive_jet_of_const u k hn 0))
  · by_contra hHigh
    have hLocal : (fun l : Shell 3 => (cut.mu (A * ‖l j‖) : ℂ)) =ᶠ[𝓝 k] fun _ => 1 := by
      filter_upwards [continuousAt_const.eventually_lt hCont.continuousAt (lt_of_not_ge hHigh)]
        with l hl
      simp only [cut.step.2.2 _ hl.le, Complex.ofReal_one]
    exact h ((directionalJet_congr u n hLocal).trans (positive_jet_of_const u k hn 1))

/-- Closing the nonzero set of a positive-order aperture jet keeps it
inside the closed transition interval. -/
theorem apertureFactor_jet_tsupport_subset (cut : ShearCut) (A : ℝ) (j : Fin 3) (u : Shell 3)
    {n : ℕ} (hn : n ≠ 0) :
    tsupport (directionalJet u n (fun l => (cut.mu (A * ‖l j‖) : ℂ))) ⊆
      (fun l : Shell 3 => A * ‖l j‖) ⁻¹' Icc (1 : ℝ) 2 :=
  closure_minimal (fun k h => apertureFactor_jet_transition cut A j u k hn (Function.mem_support.mp h))
    (isClosed_Icc.preimage (continuous_const.mul (continuous_apply j).norm))

/-- Each fixed-order jet of a literal physical term has the expected
dyadic scale with the logarithmic leg aperture. The constants are
independent of the dyadic index and the four momenta and direction. -/
theorem weightTerm_jet_le (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n i : ℕ) (k u : Shell 3),
      ‖directionalJet u n (fun l => (weightTerm cut l i : ℂ)) k‖ ≤
        C n * (apertureScale cut i * ‖u‖) ^ n := by
  choose R hR hRad using radialFactor_jet_le cut
  choose M hM hMu using apertureFactor_jet_le cut
  let M₂ := leibnizConstant M M
  let M₃ := leibnizConstant M₂ M
  have hM₂ : ∀ n, 0 ≤ M₂ n := leibnizConstant_nonneg hM hM
  have hM₃ : ∀ n, 0 ≤ M₃ n := leibnizConstant_nonneg hM₂ hM
  refine ⟨leibnizConstant R M₃, leibnizConstant_nonneg hR hM₃, fun n i k u => ?_⟩
  let A := apertureScale cut i
  let B := A * ‖u‖
  let f := fun l : Shell 3 => (radialTerm cut (radius l) i : ℂ)
  let g := fun (j : Fin 3) (l : Shell 3) => (cut.mu (A * ‖l j‖) : ℂ)
  have hA : 0 ≤ A := (scale_pos cut i).le.trans (apertureScale_ge_scale cut i)
  have hB : 0 ≤ B := mul_nonneg hA (norm_nonneg u)
  have hf (j : ℕ) : ‖directionalJet u j f k‖ ≤ R j * B ^ j :=
    (hRad j i k u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (scale_pos cut i).le (norm_nonneg u))
      (mul_le_mul_of_nonneg_right (apertureScale_ge_scale cut i) (norm_nonneg _)) _) (hR j))
  have hg (j : Fin 3) (m : ℕ) : ‖directionalJet u m (g j) k‖ ≤ M m * B ^ m := hMu m A hA j k u
  have hfs : ContDiffAt ℝ ∞ f k := by
    have hLin : ContDiffAt ℝ ∞ (fun l : Shell 3 => scale cut i • l) k := by fun_prop
    have h := (radialProfile_smooth cut).contDiffAt.comp k hLin
    simpa only [Function.comp_def, radialProfile, radius_smul_of_nonneg _ (scale_pos cut i).le, radialTerm, f] using h
  have hgs (j : Fin 3) : ContDiffAt ℝ ∞ (g j) k := by
    have hLin : ContDiffAt ℝ ∞ (fun l : Shell 3 => A • l j) k := by fun_prop
    have h := (apertureProfile_smooth cut).contDiffAt.comp k hLin
    simpa only [Function.comp_def, apertureProfile, norm_smul, Real.norm_of_nonneg hA, g] using h
  have hg₂ (m : ℕ) : ‖directionalJet u m (fun l => g 0 l * g 1 l) k‖ ≤ M₂ m * B ^ m :=
    directionalJet_mul_le u k m (hgs 0) (hgs 1) hB hM (hg 0) (hg 1)
  have hg₃ (m : ℕ) : ‖directionalJet u m (fun l => (g 0 l * g 1 l) * g 2 l) k‖ ≤ M₃ m * B ^ m :=
    directionalJet_mul_le u k m ((hgs 0).mul (hgs 1)) (hgs 2) hB hM₂ hg₂ (hg 2)
  have he (l : Shell 3) : (weightTerm cut l i : ℂ) = f l * ((g 0 l * g 1 l) * g 2 l) := by
    simp only [weightTerm, Complex.ofReal_mul, Fin.prod_univ_three, f, g, A, apertureScale, mul_assoc]
  simp_rw [he]
  exact directionalJet_mul_le u k n hfs (((hgs 0).mul (hgs 1)).mul (hgs 2)) hB hR hf hg₃

private theorem weightTerm_contDiff (cut : ShearCut) (i : ℕ) :
    ContDiff ℝ ∞ (fun k : Shell 3 => (weightTerm cut k i : ℂ)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k ∈ weightTermWindow cut i
  · have hPos : 0 < scale cut i * radius k := (by norm_num : (0 : ℝ) < 1 / 2).trans
      (cut.support hk.1).1
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      (weightTerm_smoothAt cut i (pos_of_mul_pos_right hPos (scale_pos cut i).le))
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (weightTerm_eventuallyEq_zero hk)

private theorem translated_jet_eq_shell {f : Shell 3 → ℂ} (u k p : Space3) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f (translatedTriple (k, p))) :
    directionalJet u n (fun l => f (translatedTriple (l, p))) k =
      directionalJet (translatedDirection u) n f (translatedTriple (k, p)) := by
  let y : Shell 3 := ![0, -p, p]
  have hL (l : Space3) : y + translatedDirection l = translatedTriple (l, p) := by
    funext j
    simp only [Pi.add_apply, translatedTriple_apply, translatedDirection_apply]
    fin_cases j <;> simp [y, sub_eq_add_neg, add_comm]
  have hAt : ContDiffAt ℝ ∞ f (y + translatedDirection k) := by rwa [hL]
  simpa only [hL] using directionalJet_affine translatedDirection y u k n hAt

/-- The aperture jet bound on the literal translated momentum slice. -/
theorem translated_weightTerm_jet_le (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n i : ℕ) (k p u : Space3),
      ‖directionalJet u n (fun l => (weightTerm cut (translatedTriple (l, p)) i : ℂ)) k‖ ≤
        C n * (apertureScale cut i * ‖u‖) ^ n := by
  obtain ⟨C, hC, hBound⟩ := weightTerm_jet_le cut
  refine ⟨C, hC, fun n i k p u => ?_⟩
  rw [translated_jet_eq_shell u k p n (weightTerm_contDiff cut i).contDiffAt]
  simpa only [translatedDirection_norm] using
    hBound n i (translatedTriple (k, p)) (translatedDirection u)

private theorem eventually_cutWeight_eq_partialSum (cut : ShearCut) {k : Shell 3}
    (hk : 0 < radius k) :
    ∃ N : ℕ, ((fun l => (cut.weight l : ℂ)) =ᶠ[𝓝 k]
      fun l => ∑ i ∈ Finset.range N, (weightTerm cut l i : ℂ)) ∧
      ∀ i, N ≤ i → k ∉ weightTermWindow cut i := by
  let t := radius k / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htk : t < radius k := by dsimp [t]; linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / t) (show (1 : ℝ) < 2 by norm_num)
  have hOff (i : ℕ) (hi : N ≤ i) (l : Shell 3) (hl : t < radius l) :
      l ∉ weightTermWindow cut i := by
    intro hm
    have hLarge : 2 / t < scale cut i := hN.trans_le
      (pow_le_pow_right₀ (by norm_num) (show N ≤ i + cut.first by omega))
    have hUpper := (cut.support hm.1).2
    exact (not_lt_of_ge (((div_lt_iff₀ ht).mp hLarge).le.trans
      (mul_le_mul_of_nonneg_left hl.le (scale_pos cut i).le))) hUpper
  refine ⟨N, ?_, fun i hi => hOff i hi k htk⟩
  filter_upwards [continuousAt_const.eventually_lt radius_continuous.continuousAt htk] with l hl
  have he : cut.weight l = ∑ i ∈ Finset.range N, weightTerm cut l i := by
    rw [weight_eq, tsum_eq_sum (s := Finset.range N)]
    intro i hi
    exact not_ne_iff.mp fun h => hOff i (Nat.le_of_not_gt fun hlt =>
      hi (Finset.mem_range.mpr hlt)) l hl (mem_weightTermWindow_of_ne_zero h)
  simpa only [Complex.ofReal_sum] using congrArg Complex.ofReal he

private theorem cut_window_card_le_two (cut : ShearCut) (k : Shell 3) (hk : 0 < radius k)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, k ∈ weightTermWindow cut i) : J.card ≤ 2 := by
  by_cases h : J.Nonempty
  · let m := J.min' h
    have hm : m ∈ J := J.min'_mem h
    have hSub : J ⊆ {m, m + 1} := by
      intro i hi
      have hmi : m ≤ i := J.min'_le i hi
      have him : i ≤ m + 1 := by
        by_contra! hbad
        have hScale : 4 * scale cut m ≤ scale cut i := by
          calc
            4 * scale cut m = (2 : ℝ) ^ ((m + 2) + cut.first) := by
              unfold scale
              rw [show m + 2 + cut.first = m + cut.first + 2 by omega, pow_add (2 : ℝ) (m + cut.first) 2]
              norm_num [mul_comm]
            _ ≤ scale cut i := pow_le_pow_right₀ (by norm_num) (by omega)
        have hMul := mul_le_mul_of_nonneg_right hScale hk.le
        have hLow := (cut.support (hJ m hm).1).1
        have hHigh := (cut.support (hJ i hi).1).2
        nlinarith only [hMul, hLow, hHigh]
      have he : i = m ∨ i = m + 1 := by omega
      simpa only [Finset.mem_insert, Finset.mem_singleton] using he
    exact (Finset.card_le_card hSub).trans (by
      simpa only [Finset.card_singleton] using Finset.card_insert_le m {m + 1})
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- All first-momentum jets of the installed physical cutoff use one
common set of at most two dyadic indices at each nonzero triple. The
indices are exactly those in the closed term windows at that triple. -/
theorem translated_cutWeight_jet_eq_bounded_sum (cut : ShearCut) (k p : Space3)
    (hk : 0 < radius (translatedTriple (k, p))) :
    ∃ J : Finset ℕ, J.card ≤ 2 ∧
      (∀ i, i ∈ J ↔ translatedTriple (k, p) ∈ weightTermWindow cut i) ∧
      ∀ (u : Space3) (n : ℕ),
        directionalJet u n (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) k =
          ∑ i ∈ J, directionalJet u n (fun l => (weightTerm cut (translatedTriple (l, p)) i : ℂ)) k := by
  obtain ⟨N, hLocal, hOff⟩ := eventually_cutWeight_eq_partialSum cut hk
  let J := (Finset.range N).filter fun i => translatedTriple (k, p) ∈ weightTermWindow cut i
  have hMem (i : ℕ) : i ∈ J ↔ translatedTriple (k, p) ∈ weightTermWindow cut i := by
    simp only [J, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    exact lt_of_not_ge (fun h => hOff i h hi)
  refine ⟨J, cut_window_card_le_two cut _ hk J (fun i hi => (hMem i).mp hi), hMem, ?_⟩
  intro u n
  let F := fun i (l : Space3) => (weightTerm cut (translatedTriple (l, p)) i : ℂ)
  have hQ : ContDiff ℝ ∞ (fun l : Space3 => translatedTriple (l, p)) :=
    translatedTriple_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hF (i : ℕ) : ContDiffAt ℝ ∞ (F i) k :=
    ((weightTerm_contDiff cut i).comp hQ).contDiffAt
  have hNear : (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) =ᶠ[𝓝 k]
      fun l => ∑ i ∈ Finset.range N, F i l := hLocal.comp_tendsto hQ.continuous.continuousAt.tendsto
  calc
    _ = ∑ i ∈ Finset.range N, directionalJet u n (F i) k := by
      have hs : ContDiffAt ℝ ∞ (fun l => ∑ i ∈ Finset.range N, F i l) k :=
        ContDiffAt.sum fun i _ => hF i
      rw [directionalJet_congr u n hNear, directionalJet_eq_fderiv u k n hs,
        iteratedFDeriv_fun_sum_apply (fun i _ => (hF i).of_le (by simp)),
        sum_apply]
      exact Finset.sum_congr rfl fun i _ => (directionalJet_eq_fderiv u k n (hF i)).symm
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have h0 : F i =ᶠ[𝓝 k] fun _ => 0 :=
        (weightTerm_eventuallyEq_zero (fun h => hi ((hMem i).mpr h))).comp_tendsto
          hQ.continuous.continuousAt.tendsto
      rw [directionalJet_congr u n h0]
      cases n with
      | zero => rfl
      | succ n => exact positive_jet_of_const u k (Nat.succ_ne_zero n) 0

/-- The total physical cutoff inherits the two-term bound at the
physical radius. Only the logarithmic aperture multiplies the inverse
radius in the differentiation scale. -/
theorem translated_cutWeight_jet_le (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (k p u : Space3) (n : ℕ),
      0 < radius (translatedTriple (k, p)) →
      ‖directionalJet u n (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) k‖ ≤
        2 * C n * ((2 / radius (translatedTriple (k, p))) *
          Real.sqrt (Real.log (2 + 2 / radius (translatedTriple (k, p)))) * ‖u‖) ^ n := by
  obtain ⟨C, hC, hBound⟩ := translated_weightTerm_jet_le cut
  refine ⟨C, hC, fun k p u n hk => ?_⟩
  obtain ⟨J, hCard, hMem, hEq⟩ := translated_cutWeight_jet_eq_bounded_sum cut k p hk
  let S := 2 / radius (translatedTriple (k, p))
  have hS : 0 < S := div_pos (by norm_num) hk
  let A := S * Real.sqrt (Real.log (2 + S))
  have hA : 0 ≤ A := mul_nonneg hS.le (Real.sqrt_nonneg _)
  have hScale (i) (hi : i ∈ J) : apertureScale cut i ≤ A := by
    have hCut := (cut.support ((hMem i).mp hi).1).2
    have hSi : scale cut i ≤ S := ((lt_div_iff₀ hk).mpr hCut).le
    have hLog : Real.sqrt (Real.log (2 + scale cut i)) ≤ Real.sqrt (Real.log (2 + S)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith [scale_pos cut i]) (by linarith))
    exact mul_le_mul hSi hLog (Real.sqrt_nonneg _) hS.le
  rw [hEq u n]
  calc
    _ ≤ ∑ _ ∈ J, C n * (A * ‖u‖) ^ n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      exact (hBound n i k p u).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg ((scale_pos cut i).le.trans (apertureScale_ge_scale cut i))
          (norm_nonneg _)) (mul_le_mul_of_nonneg_right (hScale i hi) (norm_nonneg _)) _) (hC n))
    _ = (J.card : ℝ) * (C n * (A * ‖u‖) ^ n) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (C n * (A * ‖u‖) ^ n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
        (mul_nonneg (hC n) (pow_nonneg (mul_nonneg hA (norm_nonneg u)) _))
    _ = _ := by change 2 * (C n * (A * ‖u‖) ^ n) = 2 * C n * (A * ‖u‖) ^ n; ring

private theorem termWindow_leg_bounds {cut : ShearCut} {i : ℕ} {k : Shell 3}
    (hk : k ∈ weightTermWindow cut i) :
    ∀ j, (Real.sqrt (Real.log (2 + scale cut i)))⁻¹ * (scale cut i)⁻¹ ≤ ‖k j‖ ∧
      ‖k j‖ ≤ 2 * (scale cut i)⁻¹ := by
  let S := scale cut i
  let T := Real.sqrt (Real.log (2 + S))
  have hS : 0 < S := scale_pos cut i
  have hT : 0 < T := Real.sqrt_pos.mpr (zero_lt_one.trans_le
    (log_two_add_scale_ge_one (scale_ge_one cut i)))
  intro j
  constructor
  · change T⁻¹ * S⁻¹ ≤ ‖k j‖
    rw [show T⁻¹ * S⁻¹ = 1 / (S * T) by field_simp [hS.ne', hT.ne']]
    apply (div_le_iff₀ (mul_pos hS hT)).mpr
    rw [mul_comm]
    exact hk.2 j
  · rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hS).mpr
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_left (norm_leg_le_radius k j) hS.le).trans_lt
      (cut.support hk.1).2).le

/-- A literal dyadic term times the uncut shear has the differentiated
frequency degree and an explicit logarithmic loss. The ratio estimate
is used on the closed term window, where all legs are still nonzero. -/
theorem translated_weightTerm_uncutWhiteSymbol_jet_le (c : Constants) (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n i : ℕ) (k p u : Space3) (a : Spins 3),
      ‖directionalJet u n (fun l =>
        (weightTerm cut (translatedTriple (l, p)) i : ℂ) *
          uncutWhiteSymbol c (translatedTriple (l, p)) a) k‖ ≤
        C n * (scale cut i) ^ (1 / 2 + (n : ℝ)) *
          (Real.sqrt (Real.log (2 + scale cut i))) ^ (n + 2) * ‖u‖ ^ n := by
  obtain ⟨B, hB, hCut⟩ := translated_weightTerm_jet_le cut
  choose D hD hRatio using fun n => uncutWhiteSymbol_ratio_jet_le c (M := 2) (by norm_num) n
  refine ⟨leibnizConstant B D, leibnizConstant_nonneg hB hD, fun n i k p u a => ?_⟩
  let S := scale cut i
  let T := Real.sqrt (Real.log (2 + S))
  let G := fun l : Space3 => (weightTerm cut (translatedTriple (l, p)) i : ℂ)
  let F := fun l : Space3 => uncutWhiteSymbol c (translatedTriple (l, p)) a
  have hS : 0 < S := scale_pos cut i
  have hLog := log_two_add_scale_ge_one (scale_ge_one cut i)
  have hT₁ : 1 ≤ T := (Real.le_sqrt zero_le_one (zero_le_one.trans hLog)).mpr
    (by simpa using hLog)
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  have hQ : ContDiff ℝ ∞ (fun l : Space3 => translatedTriple (l, p)) :=
    translatedTriple_smooth.comp (contDiff_id.prodMk contDiff_const)
  change ‖directionalJet u n (fun l => G l * F l) k‖ ≤
    leibnizConstant B D n * S ^ (1 / 2 + (n : ℝ)) * T ^ (n + 2) * ‖u‖ ^ n
  by_cases hk : translatedTriple (k, p) ∈ weightTermWindow cut i
  · let W := S ^ (1 / 2 : ℝ) * T ^ 2
    let P := (S * T) * ‖u‖
    have hP : 0 ≤ P := mul_nonneg (mul_nonneg hS.le hT.le) (norm_nonneg u)
    have hLegs := termWindow_leg_bounds hk
    have hk₀ (j : Fin 3) : translatedTriple (k, p) j ≠ 0 := norm_pos_iff.mp
      ((mul_pos (inv_pos.mpr hT) (inv_pos.mpr hS)).trans_le (hLegs j).1)
    have hGAt : ContDiffAt ℝ ∞ G k := ((weightTerm_contDiff cut i).comp hQ).contDiffAt
    have hFAt : ContDiffAt ℝ ∞ F k :=
      ContDiffAt.comp (g := fun l => uncutWhiteSymbol c l a)
        (f := fun l => translatedTriple (l, p)) k
        (uncutWhiteSymbol_contDiffAt c a hk₀) hQ.contDiffAt
    have hF (m : ℕ) : ‖directionalJet u m F k‖ ≤ (D m * W) * P ^ m := by
      rw [translated_jet_eq_shell u k p m (uncutWhiteSymbol_contDiffAt c a hk₀)]
      have h := hRatio m T⁻¹ (inv_pos.mpr hT) ((inv_le_one₀ hT).mpr hT₁)
        S⁻¹ (inv_pos.mpr hS) (translatedTriple (k, p)) hLegs (translatedDirection u) a
      rw [inv_inv, translatedDirection_norm, Real.inv_rpow hS.le, ← Real.rpow_neg hS.le,
        show -(-1 / 2 - (m : ℝ)) = 1 / 2 + (m : ℝ) by ring,
        Real.rpow_add hS, Real.rpow_natCast] at h
      refine h.trans_eq ?_
      change _ = (D m * (S ^ (1 / 2 : ℝ) * T ^ 2)) * ((S * T) * ‖u‖) ^ m
      simp only [mul_pow, pow_add]
      ring
    have hProd := directionalJet_mul_le u k n hGAt hFAt hP hB (fun m => hCut m i k p u) hF
    have hFactor : leibnizConstant B (fun m => D m * W) n = leibnizConstant B D n * W := by
      simp only [leibnizConstant, Finset.sum_mul, mul_assoc]
    rw [hFactor] at hProd
    refine hProd.trans_eq ?_
    change leibnizConstant B D n * (S ^ (1 / 2 : ℝ) * T ^ 2) * ((S * T) * ‖u‖) ^ n = _
    simp only [mul_pow, pow_add, Real.rpow_add hS, Real.rpow_natCast]
    ring
  · have hNear : G =ᶠ[𝓝 k] fun _ => 0 :=
      (weightTerm_eventuallyEq_zero hk).comp_tendsto hQ.continuous.continuousAt.tendsto
    have hProd : (fun l => G l * F l) =ᶠ[𝓝 k] fun _ => 0 := by
      filter_upwards [hNear] with l hl
      rw [hl, zero_mul]
    have hZero : directionalJet u n (fun _ => (0 : ℂ)) k = 0 := by
      cases n with
      | zero => rfl
      | succ n => exact positive_jet_of_const u k (Nat.succ_ne_zero n) 0
    rw [directionalJet_congr u n hProd, hZero, norm_zero]
    have hC := leibnizConstant_nonneg hB hD n
    positivity

end QG.Scalar.Evaporation.TerminalActualShearCutJets
