import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearSymbol

/-! Fixed-order dyadic jets of the explicit uncut white shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Evaporation.TerminalActualShearJets

open WhiteSymbol TerminalActualShearSymbol TerminalContractedPhase TerminalOuterSymbolBudget
open TerminalContractedShell (SpinPair)
open TerminalRadialWindow (Taper)
open private symbolCoefficient shellSymbol radiusProduct tensorSymbol matterSymbol matterSymbol_apply
  matterCoefficient from QG.Boson.Symbol
open private phaseDirection legJet from QG.Boson.Symbol.PlaneJet
open private legScale legScale_eq from QG.Boson.WhiteSymbol.Scaling
open private symbolCoefficient_contDiffAt radiusProduct_contDiffAt
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearSymbol
open private translatedTriple_apply translatedTriple_smooth translatedWeight_joint_smoothAt
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private directionalJet_affine directionalJet_congr directionalJet_eq_fderiv
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

set_option maxHeartbeats 850000

/-- The explicit symmetrized symbol with the real physical cutoff removed. -/
def uncutWhiteSymbol (c : Constants) : Shell 3 → Spins 3 → ℂ :=
  WhiteSymbol.average (fun k a => (legScale c k : ℂ) * symbolCoefficient c k a)

/-- The exact installed cutoff remains a real multiplier of the uncut
symbol. -/
theorem actualSymbol_eq_cut_smul (c : Constants) (cut : ShearCut) (k : Shell 3)
    (a : Spins 3) :
    actualSymbol c cut k a = cut.weight k • uncutWhiteSymbol c k a := by
  rw [actualSymbol, average_scaledSymbol_cut, uncutWhiteSymbol, Complex.real_smul]

private theorem momentumRadius_dilation {r : ℝ} (hr : 0 < r) (k : Shell 3) :
    momentumRadius (r • k) = r * momentumRadius k := by
  simp only [momentumRadius, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, Finset.mul_sum]

private theorem radiusProduct_dilation {r : ℝ} (hr : 0 < r) (k : Shell 3) :
    radiusProduct (r • k) = r ^ 3 * radiusProduct k := by
  simp only [radiusProduct, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem normalizedLeg_dilation {r : ℝ} (hr : 0 < r) (R : ℝ) (p : Space3) (v : Fibre) :
    normalizedLeg (r * R) (r • p) v = normalizedLeg R p v := by
  have hratio (a : ℝ) : (↑(r * a) : ℂ) / ↑(r * R) = (a : ℂ) / R := by
    push_cast
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  have hp (d : Axis) : phaseDirection (r • p) d / (↑(r * R) : ℂ) =
      phaseDirection p d / (R : ℂ) := by
    simp only [phaseDirection, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, hratio, ← mul_div_assoc]
  have hn : (↑‖r • p‖ : ℂ) / ↑(r * R) = (↑‖p‖ : ℂ) / R := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hratio]
  simp only [normalizedLeg_apply, legJet, hp, hn]

private theorem tensorSymbol_dilation {r : ℝ} (hr : 0 < r) (k : Shell 3)
    (v : Fin 3 → Fibre) : tensorSymbol (r • k) v = tensorSymbol k v := by
  simp only [tensorSymbol, smul_apply, smul_eq_mul, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    momentumRadius_dilation hr, Pi.smul_apply, normalizedLeg_dilation hr]

private theorem matterSymbol_dilation {r : ℝ} (hr : 0 < r) (k : Shell 3)
    (v : Fin 3 → Fibre) : matterSymbol (r • k) v = matterSymbol k v := by
  have hratio (j : Fin 3) (d : Axis) :
      (r • k : Shell 3) j d / momentumRadius (r • k) = k j d / momentumRadius k := by
    rw [momentumRadius_dilation hr]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hr.ne'
  simp only [matterSymbol_apply, matterCoefficient, hratio]

/-- The explicit unwhitened cubic coefficient has degree minus two. Both
normalized tensor jets and the matter coordinate ratios have degree zero. -/
theorem symbolCoefficient_dilation (c : Constants) {r : ℝ} (hr : 0 < r)
    (k : Shell 3) (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
    symbolCoefficient c (r • k) a = (r ^ (-2 : ℝ) : ℝ) • symbolCoefficient c k a := by
  have hP : 0 < radiusProduct k := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hRatio : momentumRadius (r • k) / radiusProduct (r • k) =
      r ^ (-2 : ℝ) * (momentumRadius k / radiusProduct k) := by
    rw [momentumRadius_dilation hr, radiusProduct_dilation hr, Real.rpow_neg hr.le, Real.rpow_two]
    field_simp [hr.ne', hP.ne']
  simp only [symbolCoefficient, shellSymbol, smul_apply, hRatio, _root_.add_apply, smul_eq_mul,
    tensorSymbol_dilation hr, matterSymbol_dilation hr, Complex.real_smul, Complex.ofReal_mul]
  ring

private theorem legScale_dilation (c : Constants) {r : ℝ} (hr : 0 < r) (k : Shell 3) :
    legScale c (r • k) = r ^ (3 / 2 : ℝ) * legScale c k := by
  have hs : Real.sqrt (r ^ 3) = r ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  rw [legScale_eq, legScale_eq]
  change _ * Real.sqrt (radiusProduct (r • k)) = _ * (_ * Real.sqrt (radiusProduct k))
  rw [radiusProduct_dilation hr, Real.sqrt_mul (by positivity : 0 ≤ r ^ 3), hs]
  ring

/-- Whitening raises the frequency degree by three halves, so the
symmetrized uncut symbol has degree minus one half. -/
theorem uncutWhiteSymbol_dilation (c : Constants) {r : ℝ} (hr : 0 < r)
    (k : Shell 3) (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
    uncutWhiteSymbol c (r • k) a = (r ^ (-1 / 2 : ℝ) : ℝ) • uncutWhiteSymbol c k a := by
  have hScale : (↑(r ^ (3 / 2 : ℝ)) : ℂ) * (↑(r ^ (-2 : ℝ)) : ℂ) = (↑(r ^ (-1 / 2 : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hr]
    norm_num
  have hTerm (σ : Equiv.Perm (Fin 3)) :
      (legScale c ((r • k) ∘ σ) : ℂ) * symbolCoefficient c ((r • k) ∘ σ) (a ∘ σ) =
        (↑(r ^ (-1 / 2 : ℝ)) : ℂ) *
          ((legScale c (k ∘ σ) : ℂ) * symbolCoefficient c (k ∘ σ) (a ∘ σ)) := by
    change (legScale c (r • (k ∘ σ)) : ℂ) * symbolCoefficient c (r • (k ∘ σ)) (a ∘ σ) = _
    rw [legScale_dilation c hr, symbolCoefficient_dilation c hr (k ∘ σ) (fun j => hk (σ j))]
    simp only [Complex.ofReal_mul, Complex.real_smul]
    rw [← hScale]
    ring
  simp only [uncutWhiteSymbol, WhiteSymbol.average, WhiteSymbol.rotate, Complex.real_smul]
  simp_rw [hTerm, ← Finset.mul_sum]
  ring

theorem uncutWhiteSymbol_contDiffAt (c : Constants) (a : Spins 3) {k : Shell 3}
    (hk : ∀ j, k j ≠ 0) : ContDiffAt ℝ ∞ (fun l : Shell 3 => uncutWhiteSymbol c l a) k := by
  let G (l : Shell 3) (b : Spins 3) : ℂ := (legScale c l : ℂ) * symbolCoefficient c l b
  have hScale {l : Shell 3} (hl : ∀ j, l j ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : Shell 3 => (legScale c z : ℂ)) l := by
    have hp : 0 < radiusProduct l := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hl j)
    simp only [legScale_eq]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp l
      (contDiffAt_const.mul ((radiusProduct_contDiffAt hl).sqrt hp.ne'))
  have hRot (σ : Equiv.Perm (Fin 3)) :
      ContDiffAt ℝ ∞ (fun l : Shell 3 => rotate G σ l a) k := by
    have hkσ : ∀ j, (k ∘ σ) j ≠ 0 := fun j => hk (σ j)
    have hPerm : ContDiffAt ℝ ∞ (fun l : Shell 3 => l ∘ σ) k :=
      contDiffAt_pi.mpr fun i => contDiffAt_apply ℝ Space3 (σ i) k
    exact ((hScale hkσ).mul (symbolCoefficient_contDiffAt c (a ∘ σ) hkσ)).comp k hPerm
  exact contDiffAt_const.mul (ContDiffAt.sum fun σ _ => hRot σ)


/-- The real directional jet of order `n` has degree `-1/2-n` on the
open chart where all three physical legs are nonzero. -/
theorem uncutWhiteSymbol_jet_dilation (c : Constants) (a : Spins 3)
    {r : ℝ} (hr : 0 < r) {k : Shell 3} (hk : ∀ j, k j ≠ 0) (u : Shell 3) (n : ℕ) :
    directionalJet u n (fun l => uncutWhiteSymbol c l a) (r • k) =
      (r ^ (-1 / 2 - (n : ℝ)) : ℝ) • directionalJet u n (fun l => uncutWhiteSymbol c l a) k := by
  let f := fun l : Shell 3 => uncutWhiteSymbol c l a
  change directionalJet u n f (r • k) = _ • directionalJet u n f k
  have hrk : ∀ j, (r • k) j ≠ 0 := fun j => smul_ne_zero hr.ne' (hk j)
  have hs := uncutWhiteSymbol_contDiffAt c a hk
  have hsr := uncutWhiteSymbol_contDiffAt c a hrk
  let L : Shell 3 →L[ℝ] Shell 3 := r • ContinuousLinearMap.id ℝ _
  have hL (z : Shell 3) : L z = r • z := rfl
  have haff := directionalJet_affine L 0 u k n (f := f)
    (by simpa only [zero_add, hL] using hsr)
  simp only [zero_add, hL] at haff
  have hnz : ∀ᶠ z : Shell 3 in 𝓝 k, ∀ j, z j ≠ 0 :=
    Filter.eventually_all.mpr fun j =>
      ((continuous_apply j).continuousAt.tendsto.eventually (eventually_ne_nhds (hk j)))
  have he : (fun z => f (r • z)) =ᶠ[𝓝 k] fun z => (r ^ (-1 / 2 : ℝ) : ℝ) • f z := by
    filter_upwards [hnz] with z hz
    exact uncutWhiteSymbol_dilation c hr z hz a
  have hmul : directionalJet u n (fun z => (r ^ (-1 / 2 : ℝ) : ℝ) • f z) k =
      (r ^ (-1 / 2 : ℝ) : ℝ) • directionalJet u n f k := by
    have hsmul : ContDiffAt ℝ ∞ (fun z => (r ^ (-1 / 2 : ℝ) : ℝ) • f z) k :=
      (contDiffAt_const (c := r ^ (-1 / 2 : ℝ))).smul hs
    rw [directionalJet_eq_fderiv u k n hsmul, directionalJet_eq_fderiv u k n hs,
      iteratedFDeriv_const_smul_apply' (hs.of_le (by simp))]
    rfl
  have hdir : directionalJet (r • u) n f (r • k) =
      r ^ n • directionalJet u n f (r • k) := by
    rw [directionalJet_eq_fderiv _ _ _ hsr, directionalJet_eq_fderiv _ _ _ hsr]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ n f (r • k)).map_smul_univ (fun _ => r) (fun _ => u)
  rw [directionalJet_congr u n he, hmul, hdir] at haff
  calc
    _ = (r ^ (-(n : ℝ)) : ℝ) • ((r ^ n : ℝ) • directionalJet u n f (r • k)) := by
      rw [smul_smul, ← Real.rpow_natCast, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_smul]
    _ = _ := by rw [← haff, smul_smul, ← Real.rpow_add hr, neg_add_eq_sub]

/-- On the normalized comparability annulus the derivative operator norm
is bounded uniformly in the spin triple. The constant depends on the
constants of the model, both annulus edges and the fixed jet order. -/
theorem uncutWhiteSymbol_normalized_fderiv_le (c : Constants) {δ M : ℝ}
    (hδ : 0 < δ) (n : ℕ) :
    ∃ C ≥ 0, ∀ (k : Shell 3), (∀ j, δ ≤ ‖k j‖ ∧ ‖k j‖ ≤ M) → ∀ a : Spins 3,
      ‖iteratedFDeriv ℝ n (fun l => uncutWhiteSymbol c l a) k‖ ≤ C := by
  let s := Metric.closedBall (0 : Shell 3) M ∩ {k : Shell 3 | ∀ j, δ ≤ ‖k j‖}
  have hClosed : IsClosed {k : Shell 3 | ∀ j, δ ≤ ‖k j‖} := by
    have he : {k : Shell 3 | ∀ j, δ ≤ ‖k j‖} = ⋂ j, {k : Shell 3 | δ ≤ ‖k j‖} := by
      ext k
      simp
    rw [he]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j).norm
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right hClosed
  have hB (a : Spins 3) : ∃ B, ∀ k ∈ s,
      ‖iteratedFDeriv ℝ n (fun l => uncutWhiteSymbol c l a) k‖ ≤ B := by
    apply hs.exists_bound_of_continuousOn
    intro k hk
    have hLeg : ∀ j, k j ≠ 0 := fun j => norm_pos_iff.mp (hδ.trans_le (hk.2 j))
    exact ((uncutWhiteSymbol_contDiffAt c a hLeg).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  choose B hB using hB
  refine ⟨∑ a, max 0 (B a), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro k hk a
  have hks : k ∈ s :=
    ⟨by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
      exact fun j => (hk j).2,
      fun j => (hk j).1⟩
  exact (hB a k hks).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun b _ => le_max_left 0 (B b)) (Finset.mem_univ a)))

/-- Uniform fixed-order control at every comparable positive scale. The
direction is measured with the shell sup norm. No estimate on the
constant as the lower comparability edge tends to zero is used. -/
theorem uncutWhiteSymbol_jet_le (c : Constants) {δ M : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ C ≥ 0, ∀ (r : ℝ), 0 < r → ∀ (k : Shell 3),
      (∀ j, δ * r ≤ ‖k j‖ ∧ ‖k j‖ ≤ M * r) → ∀ (u : Shell 3) (a : Spins 3),
      ‖directionalJet u n (fun l => uncutWhiteSymbol c l a) k‖ ≤
        C * r ^ (-1 / 2 - (n : ℝ)) * ‖u‖ ^ n := by
  obtain ⟨C, hC, hB⟩ := uncutWhiteSymbol_normalized_fderiv_le c (M := M) hδ n
  refine ⟨C, hC, fun r hr k hk u a => ?_⟩
  let w : Shell 3 := r⁻¹ • k
  have hw (j : Fin 3) : δ ≤ ‖w j‖ ∧ ‖w j‖ ≤ M := by
    change δ ≤ ‖(r⁻¹ • k) j‖ ∧ ‖(r⁻¹ • k) j‖ ≤ M
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact ⟨(le_div_iff₀ hr).mpr (hk j).1, (div_le_iff₀ hr).mpr (hk j).2⟩
  have hw₀ (j : Fin 3) : w j ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hw j).1)
  have hrw : r • w = k := by simp [w, smul_smul, hr.ne']
  have he := congrArg norm (uncutWhiteSymbol_jet_dilation c a hr hw₀ u n)
  have hpow : 0 ≤ r ^ (-1 / 2 - (n : ℝ)) := Real.rpow_nonneg hr.le _
  rw [hrw, norm_smul, Real.norm_of_nonneg hpow,
    directionalJet_eq_fderiv u w n (uncutWhiteSymbol_contDiffAt c a hw₀)] at he
  rw [he, mul_right_comm C]
  calc
    _ ≤ r ^ (-1 / 2 - (n : ℝ)) *
        (‖iteratedFDeriv ℝ n (fun l => uncutWhiteSymbol c l a) w‖ * ‖u‖ ^ n) := by
      apply mul_le_mul_of_nonneg_left _ hpow
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ n (fun l => uncutWhiteSymbol c l a) w).le_opNorm (fun _ => u)
    _ ≤ r ^ (-1 / 2 - (n : ℝ)) * (C * ‖u‖ ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB w hw a) (by positivity)) hpow
    _ = _ := by ring

private def translatedDirection : Space3 →L[ℝ] Shell 3 :=
  ContinuousLinearMap.pi ![-ContinuousLinearMap.id ℝ Space3, ContinuousLinearMap.id ℝ Space3, 0]

private theorem translatedDirection_apply (u : Space3) (j : Fin 3) :
    translatedDirection u j = ![-u, u, 0] j := by
  fin_cases j <;> rfl

private theorem translatedDirection_norm (u : Space3) : ‖translatedDirection u‖ = ‖u‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    rw [translatedDirection_apply]
    fin_cases j <;> simp
  · simpa [translatedDirection_apply] using norm_le_pi_norm (translatedDirection u) 1

/-- Differentiating first momentum in the literal translated shell
triple uses the direction `![-u,u,0]` with the spectator held fixed. -/
theorem translated_uncutWhiteSymbol_jet (c : Constants) (a : Spins 3) (k p u : Space3)
    (hk : ∀ j, translatedTriple (k, p) j ≠ 0) (n : ℕ) :
    directionalJet u n (fun l => uncutWhiteSymbol c (translatedTriple (l, p)) a) k =
      directionalJet (![-u, u, 0]) n (fun l => uncutWhiteSymbol c l a) (translatedTriple (k, p)) := by
  let y : Shell 3 := ![0, -p, p]
  have hL (l : Space3) : y + translatedDirection l = translatedTriple (l, p) := by
    funext j
    simp only [Pi.add_apply, translatedTriple_apply, translatedDirection_apply]
    fin_cases j <;> simp [y, sub_eq_add_neg, add_comm]
  have hs : ContDiffAt ℝ ∞ (fun l => uncutWhiteSymbol c l a) (y + translatedDirection k) := by
    rw [hL]
    exact uncutWhiteSymbol_contDiffAt c a hk
  have he := directionalJet_affine translatedDirection y u k n hs
  simp_rw [hL] at he
  rw [he]
  congr 1
  exact funext (translatedDirection_apply u)

/-- The first-momentum jet bound is uniform in the fixed spectator
through the same comparison conditions on all three translated legs. -/
theorem translated_uncutWhiteSymbol_jet_le (c : Constants) {δ M : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ C ≥ 0, ∀ (r : ℝ), 0 < r → ∀ (k p u : Space3),
      (∀ j, δ * r ≤ ‖translatedTriple (k, p) j‖ ∧ ‖translatedTriple (k, p) j‖ ≤ M * r) →
      ∀ a : Spins 3, ‖directionalJet u n (fun l => uncutWhiteSymbol c (translatedTriple (l, p)) a) k‖ ≤
        C * r ^ (-1 / 2 - (n : ℝ)) * ‖u‖ ^ n := by
  obtain ⟨C, hC, hB⟩ := uncutWhiteSymbol_jet_le c (M := M) hδ n
  refine ⟨C, hC, fun r hr k p u hk a => ?_⟩
  have hk₀ : ∀ j, translatedTriple (k, p) j ≠ 0 := fun j =>
    norm_pos_iff.mp ((mul_pos hδ hr).trans_le (hk j).1)
  rw [translated_uncutWhiteSymbol_jet c a k p u hk₀ n]
  simpa only [show (![-u, u, 0] : Shell 3) = translatedDirection u from
    (funext (translatedDirection_apply u)).symm, translatedDirection_norm] using
    hB r hr (translatedTriple (k, p)) hk (translatedDirection u) a

/-- Dyadic specialization, with signed shell index and the comparison
constants fixed independently of that index. -/
theorem translated_uncutWhiteSymbol_dyadic_jet_le (c : Constants) {δ M : ℝ}
    (hδ : 0 < δ) (n : ℕ) :
    ∃ C ≥ 0, ∀ (i : ℤ) (k p u : Space3),
      (∀ j, δ * (2 : ℝ) ^ i ≤ ‖translatedTriple (k, p) j‖ ∧
        ‖translatedTriple (k, p) j‖ ≤ M * (2 : ℝ) ^ i) →
      ∀ a : Spins 3, ‖directionalJet u n (fun l => uncutWhiteSymbol c (translatedTriple (l, p)) a) k‖ ≤
        C * ((2 : ℝ) ^ i) ^ (-1 / 2 - (n : ℝ)) * ‖u‖ ^ n := by
  obtain ⟨C, hC, hB⟩ := translated_uncutWhiteSymbol_jet_le c (M := M) hδ n
  exact ⟨C, hC, fun i => hB ((2 : ℝ) ^ i) (by positivity)⟩


/-- At a comparable translated triple the differentiated physical cutoff
appears in the exact Leibniz sum for the actual shear. -/
theorem translated_actualSymbol_jet (c : Constants) (cut : ShearCut) (a : Spins 3)
    (k p u : Space3) (hk : ∀ j, translatedTriple (k, p) j ≠ 0) (n : ℕ) :
    directionalJet u n (fun l => actualSymbol c cut (translatedTriple (l, p)) a) k =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
        directionalJet u j (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) k *
        directionalJet u (n - j) (fun l => uncutWhiteSymbol c (translatedTriple (l, p)) a) k := by
  have hk₀ : k ≠ 0 := fun hz => hk 0 (by simp [translatedTriple_apply, hz])
  have hP : ContDiffAt ℝ ∞ (fun l : Space3 => (l, p)) k :=
    contDiffAt_id.prodMk contDiffAt_const
  have hCut := (translatedWeight_joint_smoothAt cut (k, p) hk₀).comp k hP
  have hF := (uncutWhiteSymbol_contDiffAt c a hk).comp k
    (translatedTriple_smooth.contDiffAt.comp k hP)
  simp_rw [actualSymbol_eq_cut_smul, Complex.real_smul]
  exact directionalJet_mul u k n hCut hF

/-- The fixed-order pointwise estimate for the actual symbol keeps the
cutoff derivatives at their physical scale in each Leibniz term. -/
theorem translated_actualSymbol_jet_le (c : Constants) {δ M : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (cut : ShearCut) (r : ℝ), 0 < r →
      ∀ (k p u : Space3),
        (∀ j, δ * r ≤ ‖translatedTriple (k, p) j‖ ∧ ‖translatedTriple (k, p) j‖ ≤ M * r) →
        ∀ (a : Spins 3) (n : ℕ),
          ‖directionalJet u n (fun l => actualSymbol c cut (translatedTriple (l, p)) a) k‖ ≤
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
              ‖directionalJet u j (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) k‖ *
              (C (n - j) * r ^ (-1 / 2 - ((n - j : ℕ) : ℝ)) * ‖u‖ ^ (n - j)) := by
  choose C hC hB using fun n => translated_uncutWhiteSymbol_jet_le c (M := M) hδ n
  refine ⟨C, hC, fun cut r hr k p u hk a n => ?_⟩
  have hk₀ : ∀ j, translatedTriple (k, p) j ≠ 0 := fun j =>
    norm_pos_iff.mp ((mul_pos hδ hr).trans_le (hk j).1)
  rw [translated_actualSymbol_jet c cut a k p u hk₀ n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hB (n - j) r hr k p u hk a)
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- The translated contracted amplitude with the exact physical cutoff
factored off. This includes the retained taper, angular factor and spin
pair selection. -/
def uncutContractedModeSymbol (c : Constants) (T : Taper) (H : Harmonics) (m : ModeIndex)
    (i : SpinPair) (q : Space3 × Space3) : ℂ :=
  conj (∑ a : Spins 3, if (a 1, a 2) = i then
    uncutWhiteSymbol c (translatedTriple q) a * retainedFactor T H m (-q.1) (a 0) else 0)

theorem actualContractedModeSymbol_eq_mul {c : Constants} (A : Shear c)
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex)
    (i : SpinPair) (q : Space3 × Space3) :
    contractedModeSymbol A T H m i q =
      (A.cut.weight (translatedTriple q) : ℂ) * uncutContractedModeSymbol c T H m i q :=
  contractedModeSymbol_cut A T H m i q (symbolCoefficient c) hK

/-- The integrated tail budget uses Lebesgue measure on the stated slice
set. The physical cutoff jets and the integrated derivative budget for
the retained uncut amplitude are explicit inputs. -/
theorem actualContractedModeSymbol_jetL1On_le {c : Constants} (A : Shear c)
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex) (i : SpinPair)
    (p u : Space3) {s : Set Space3} (hs : MeasurableSet s) (hz : (0 : Space3) ∉ s)
    (hF : ∀ k ∈ s, ContDiffAt ℝ ∞ (fun l => uncutContractedModeSymbol c T H m i (l, p)) k)
    {Λ M : ℝ} (hΛ : 0 ≤ Λ) (B D : ℕ → ℝ) (hB₀ : ∀ j, 0 ≤ B j)
    (hB : ∀ j k, k ∈ s →
      ‖directionalJet u j (fun l => (A.cut.weight (translatedTriple (l, p)) : ℂ)) k‖ ≤
        B j * Λ ^ j)
    (hI : ∀ j, IntegrableOn (fun k =>
      ‖directionalJet u j (fun l => uncutContractedModeSymbol c T H m i (l, p)) k‖) s)
    (hD : ∀ j, jetL1On u j (fun l => uncutContractedModeSymbol c T H m i (l, p)) s ≤
      D j * M * Λ ^ j) (n : ℕ) :
    IntegrableOn (fun k => ‖directionalJet u n (fun l => contractedModeSymbol A T H m i (l, p)) k‖) s ∧
      jetL1On u n (fun l => contractedModeSymbol A T H m i (l, p)) s ≤
        leibnizConstant B D n * M * Λ ^ n := by
  simp_rw [actualContractedModeSymbol_eq_mul A hK]
  exact contractedModeSymbol_jetL1On_le A.cut p u hs hz hF hΛ B D hB₀ hB hI hD n

end QG.Scalar.Evaporation.TerminalActualShearJets
