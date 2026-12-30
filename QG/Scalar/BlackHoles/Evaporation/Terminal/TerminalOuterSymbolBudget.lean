import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization

/-! Directional derivative bounds for the exterior terminal-array calculation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open QG.ScalarModel (Space3)

namespace QG.Scalar.Evaporation.TerminalOuterSymbolBudget

open TerminalOuterLocalization
open TerminalRadialPacketTail (detectorInterval)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional jet with the same differentiation convention as the
iterated transport for the exterior wave. -/
def directionalJet (u : E) : ℕ → (E → F) → E → F
  | 0 => id
  | n + 1 => fun f => directionalJet u n (fun k => fderiv ℝ f k u)

theorem directionalJet_smooth (u : E) (n : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directionalJet u n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem directionalJet_support (u : E) (n : ℕ) (f : E → F) :
    tsupport (directionalJet u n f) ⊆ tsupport f := by
  induction n generalizing f with
  | zero => exact subset_rfl
  | succ n ih => exact (ih _).trans (tsupport_fderiv_apply_subset ℝ u)

/-- The derivative along an affine momentum line coincides with the
Cartesian directional jet wherever the amplitude is smooth. -/
theorem directionalJet_eq_iteratedDeriv (u k : E) (n : ℕ) {f : E → F}
    (hf : ContDiffAt ℝ ∞ f k) :
    directionalJet u n f k = iteratedDeriv n (fun t : ℝ => f (k + t • u)) 0 := by
  induction n generalizing f with
  | zero => simp [directionalJet]
  | succ n ih =>
    have hdf : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w u) k :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    change directionalJet u n (fun w => fderiv ℝ f w u) k = _
    rw [ih hdf, iteratedDeriv_succ']
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hline (t : ℝ) : HasDerivAt (fun s : ℝ => k + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add k
    have hlim : Tendsto (fun t : ℝ => k + t • u) (𝓝 0) (𝓝 k) := by
      simpa using (hline 0).continuousAt.tendsto
    have hnear := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hlim.eventually hnear] with t ht
    exact ((ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv.symm

/-- The exact Leibniz sum for a real multiplier and a directional amplitude. -/
theorem directionalJet_smul (u k : E) (n : ℕ) {a : E → ℝ} {f : E → F}
    (ha : ContDiffAt ℝ ∞ a k) (hf : ContDiffAt ℝ ∞ f k) :
    directionalJet u n (fun w => a w • f w) k =
      ∑ i ∈ Finset.range (n + 1), n.choose i •
        (directionalJet u i a k • directionalJet u (n - i) f k) := by
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => k + t • u) 0 := by fun_prop
  have ha' : ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ => a (k + t • u)) 0 :=
    (ContDiffAt.comp 0 (by simpa using ha) hs).of_le (by simp)
  have hf' : ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ => f (k + t • u)) 0 :=
    (ContDiffAt.comp 0 (by simpa using hf) hs).of_le (by simp)
  rw [directionalJet_eq_iteratedDeriv u k n (f := fun w => a w • f w) (ha.smul hf)]
  simp_rw [directionalJet_eq_iteratedDeriv u k _ ha, directionalJet_eq_iteratedDeriv u k _ hf]
  have he : ((fun t : ℝ => a (k + t • u)) • (fun t : ℝ => f (k + t • u))) =
      fun t : ℝ => a (k + t • u) • f (k + t • u) := rfl
  rw [← he]
  simpa only [iteratedDerivWithin_univ] using
    (iteratedDerivWithin_smul (s := univ) (mem_univ (0 : ℝ)) uniqueDiffOn_univ
      ha'.contDiffWithinAt hf'.contDiffWithinAt)

theorem directionalJet_mul (u k : E) (n : ℕ) {a f : E → ℂ}
    (ha : ContDiffAt ℝ ∞ a k) (hf : ContDiffAt ℝ ∞ f k) :
    directionalJet u n (fun w => a w * f w) k =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        directionalJet u i a k * directionalJet u (n - i) f k := by
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => k + t • u) 0 := by fun_prop
  simp_rw [directionalJet_eq_iteratedDeriv u k n (ha.mul hf),
    directionalJet_eq_iteratedDeriv u k _ ha, directionalJet_eq_iteratedDeriv u k _ hf]
  exact iteratedDeriv_fun_mul ((ContDiffAt.comp 0 (by simpa using ha) hs).of_le (by simp)) ((ContDiffAt.comp 0 (by simpa using hf) hs).of_le (by simp))

private theorem directionalJet_congr (u : E) (n : ℕ) {x : E} {f g : E → F}
    (h : f =ᶠ[𝓝 x] g) : directionalJet u n f x = directionalJet u n g x := by
  induction n generalizing f g with
  | zero => exact h.eq_of_nhds
  | succ n ih => exact ih ((h.fderiv (𝕜 := ℝ)).fun_comp (fun L => L u))

private theorem directionalJet_eq_fderiv (u x : E) (n : ℕ) {f : E → F}
    (hf : ContDiffAt ℝ ∞ f x) :
    directionalJet u n f x = iteratedFDeriv ℝ n f x (fun _ => u) := by
  induction n generalizing f with
  | zero => simp [directionalJet]
  | succ n ih =>
    let J := ContinuousLinearMap.apply ℝ F u
    have hdf := hf.fderiv_right (m := ∞) (by simp)
    have hJ : ContDiffAt ℝ ∞ (J ∘ fderiv ℝ f) x := J.contDiff.contDiffAt.comp x hdf
    change directionalJet u n (J ∘ fderiv ℝ f) x = _
    rw [ih hJ, J.iteratedFDeriv_comp_left hdf (by simp), iteratedFDeriv_succ_apply_right]
    rfl

private theorem directionalJet_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] E) (y : E) (v x : G) (n : ℕ) {f : E → F}
    (hf : ContDiffAt ℝ ∞ f (y + L x)) :
    directionalJet v n (fun z => f (y + L z)) x = directionalJet (L v) n f (y + L x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change directionalJet v n (fun z => fderiv ℝ (fun w => f (y + L w)) z v) x =
      directionalJet (L v) n (fun z => fderiv ℝ f z (L v)) (y + L x)
    have hL (z : G) : HasFDerivAt (fun w => y + L w) L z := L.hasFDerivAt.const_add y
    have hnear := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    have heq : (fun z => fderiv ℝ (fun w => f (y + L w)) z v) =ᶠ[𝓝 x]
        fun z => fderiv ℝ f (y + L z) (L v) := by
      filter_upwards [(hL x).continuousAt.tendsto.eventually hnear] with z hz
      change fderiv ℝ (f ∘ fun w => y + L w) z v = _
      rw [((hz.differentiableAt one_ne_zero).hasFDerivAt.comp z (hL z)).fderiv]
      rfl
    rw [directionalJet_congr v n heq]
    exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

/-- Reciprocal of the normalized directional slope from the Cartesian
integration-by-parts operator. -/
def reciprocalSlope (u : Space3) (q : ℝ) (k : Space3) : ℝ := (phaseSlope u q k)⁻¹

private abbrev SlopeParameters := Space3 × ℝ × Space3

private def jointReciprocal (z : SlopeParameters) : ℝ := reciprocalSlope z.1 z.2.1 z.2.2

private def momentumInclusion : Space3 →L[ℝ] SlopeParameters :=
  (0 : Space3 →L[ℝ] Space3).prod ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3))

private theorem jointReciprocal_smooth {z : SlopeParameters}
    (hk : z.2.2 ≠ 0) (hq : phaseSlope z.1 z.2.1 z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ jointReciprocal z := by
  have hv : ContDiff ℝ ∞ (fun p : SlopeParameters => p.2.2) := contDiff_snd.snd
  have hu : ContDiff ℝ ∞ (fun p : SlopeParameters => p.1) := contDiff_fst
  have hq' : ContDiff ℝ ∞ (fun p : SlopeParameters => p.2.1) := contDiff_snd.fst
  have hin : ContDiffAt ℝ ∞ (fun p : SlopeParameters => ⟪p.2.2, p.1⟫_ℝ) z :=
    hv.contDiffAt.inner ℝ hu.contDiffAt
  have hnorm := (contDiffAt_norm ℝ hk).comp z hv.contDiffAt
  exact (contDiffAt_const.sub (hq'.contDiffAt.mul (hin.div hnorm (norm_ne_zero_iff.mpr hk)))).inv hq

private theorem reciprocalSlope_smooth {u k : Space3} {q : ℝ} (hu : ‖u‖ = 1) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) (hk : k ≠ 0) : ContDiffAt ℝ ∞ (reciprocalSlope u q) k := by
  have hne := ((sub_pos.mpr hq₁).trans_le (phaseSlope_lower hu hq₀ k)).ne'
  have h := jointReciprocal_smooth (z := (u,q,k)) hk hne
  have hinc : ContDiffAt ℝ ∞ (fun w : Space3 => (u,q,w)) k := by fun_prop
  have hcomp : ContDiffAt ℝ ∞ (jointReciprocal ∘ fun w : Space3 => (u,q,w)) k :=
    h.comp k hinc
  exact hcomp

private theorem jointReciprocal_jet {u k : Space3} {q : ℝ} (hu : ‖u‖ = 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hk : k ≠ 0) (n : ℕ) :
    directionalJet u n (reciprocalSlope u q) k =
      iteratedFDeriv ℝ n jointReciprocal (u,q,k) (fun _ => momentumInclusion u) := by
  have hne := ((sub_pos.mpr hq₁).trans_le (phaseSlope_lower hu hq₀ k)).ne'
  have h := jointReciprocal_smooth (z := (u,q,k)) hk hne
  have hpoint : (u,q,0) + momentumInclusion k = (u,q,k) := by simp [momentumInclusion]
  have haff := directionalJet_affine momentumInclusion (u,q,0) u k n (f := jointReciprocal)
    (by rwa [hpoint])
  have hfun : (fun z => jointReciprocal ((u,q,0) + momentumInclusion z)) = reciprocalSlope u q := by
    funext z
    simp [momentumInclusion, jointReciprocal]
  rw [hfun, hpoint] at haff
  rw [haff, directionalJet_eq_fderiv _ _ _ h]

private theorem reciprocalSlope_homogeneous (u : Space3) (q : ℝ) {r : ℝ} (hr : 0 < r)
    (k : Space3) : reciprocalSlope u q (r • k) = reciprocalSlope u q k := by
  unfold reciprocalSlope phaseSlope
  rw [norm_smul, Real.norm_of_nonneg hr.le, real_inner_smul_left, mul_div_mul_left _ _ hr.ne']

private theorem reciprocalSlope_jet_scale {u k : Space3} {q r : ℝ}
    (hu : ‖u‖ = 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hr : 0 < r) (hk : k ≠ 0) (n : ℕ) :
    directionalJet u n (reciprocalSlope u q) k =
      r ^ n * directionalJet u n (reciprocalSlope u q) (r • k) := by
  let L := r • (ContinuousLinearMap.id ℝ Space3)
  have hrk : r • k ≠ 0 := smul_ne_zero hr.ne' hk
  have hs := reciprocalSlope_smooth hu hq₀ hq₁ hrk
  have haff := directionalJet_affine L 0 u k n (f := reciprocalSlope u q)
    (by simpa [L] using hs)
  have hom : (fun z => reciprocalSlope u q (0 + L z)) = reciprocalSlope u q := by
    funext z
    simpa [L] using reciprocalSlope_homogeneous u q hr z
  rw [hom] at haff
  simp only [zero_add, L, smul_apply, ContinuousLinearMap.id_apply] at haff
  rw [haff, directionalJet_eq_fderiv _ _ _ hs, directionalJet_eq_fderiv _ _ _ hs]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (iteratedFDeriv ℝ n (reciprocalSlope u q) (r • k)).map_smul_univ
      (fun _ => r) (fun _ => u)

/-- The reciprocal slope has (j)-th directional derivatives bounded by
a uniform constant times the inverse (j)-th power of the frequency.
Compactness is on both unit spheres and on a fixed closed slope interval. -/
theorem reciprocalSlope_jet_le {Q : ℝ} (hQ : Q < 1) (n : ℕ) :
    ∃ B ≥ 0, ∀ (u k : Space3), ‖u‖ = 1 → k ≠ 0 → ∀ q ∈ Icc (0 : ℝ) Q,
      ‖directionalJet u n (reciprocalSlope u q) k‖ ≤ B * ‖k‖⁻¹ ^ n := by
  let S : Set SlopeParameters := Metric.sphere 0 1 ×ˢ (Icc 0 Q ×ˢ Metric.sphere 0 1)
  let D := fun z : SlopeParameters => ‖iteratedFDeriv ℝ n jointReciprocal z
    (fun _ => momentumInclusion z.1)‖
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_sphere _ _))
  have hD : ContinuousOn D S := by
    intro z hz
    have hu : ‖z.1‖ = 1 := by simpa using hz.1
    have hk : ‖z.2.2‖ = 1 := by simpa using hz.2.2
    have hne := ((sub_pos.mpr (hz.2.1.2.trans_lt hQ)).trans_le
      (phaseSlope_lower hu hz.2.1.1 z.2.2)).ne'
    have h := jointReciprocal_smooth (norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero)) hne
    have ht : Continuous (fun z : SlopeParameters => fun _ : Fin n => momentumInclusion z.1) :=
      continuous_pi (fun _ => momentumInclusion.continuous.comp continuous_fst)
    exact (((h.continuousAt_iteratedFDeriv (by simp)).eval ht.continuousAt).norm).continuousWithinAt
  obtain ⟨B, hB⟩ := hS.bddAbove_image hD
  refine ⟨max 0 B, le_max_left _ _, fun u k hu hk q hq => ?_⟩
  let w := direction k
  have hw : ‖w‖ = 1 := direction_norm hk
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hm : (u,q,w) ∈ S := ⟨by simpa using hu, hq, by simpa using hw⟩
  have hb : ‖directionalJet u n (reciprocalSlope u q) w‖ ≤ max 0 B := by
    rw [jointReciprocal_jet hu hq.1 (hq.2.trans_lt hQ) hw₀]
    exact (hB (mem_image_of_mem D hm)).trans (le_max_right _ _)
  have hkw : ‖k‖ • w = k := by
    simp [w, direction, smul_smul, norm_ne_zero_iff.mpr hk]
  have he := reciprocalSlope_jet_scale hu hq.1 (hq.2.trans_lt hQ) (norm_pos_iff.mpr hk) hw₀ n
  rw [hkw] at he
  have hr : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have he' : directionalJet u n (reciprocalSlope u q) k =
      ‖k‖⁻¹ ^ n * directionalJet u n (reciprocalSlope u q) w := by
    rw [he, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul]
  rw [he', norm_mul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

open private transportedSymbol_smooth outer_parameters from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization

/-- Lebesgue (L^1) budget of a directional jet in physical momentum. -/
def jetL1 (u : Space3) (n : ℕ) (f : Space3 → ℂ) : ℝ :=
  ∫ k, ‖directionalJet u n f k‖

private theorem jetL1_integrable (u : Space3) (n : ℕ) {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun k => ‖directionalJet u n f k‖) := by
  exact ((directionalJet_smooth u n hf).continuous.integrable_of_hasCompactSupport
    (hfc.of_isClosed_subset isClosed_closure (directionalJet_support u n f))).norm

/-- One integration-by-parts transport costs one directional derivative.
The product rule places the remaining (m+1) derivatives on the
reciprocal slope and the previous symbol in all Leibniz configurations. -/
theorem transportedSymbol_jetL1_step {u : Space3} {q : ℝ} (hu : ‖u‖ = 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) (hz : (0 : Space3) ∉ tsupport A)
    (B : ℕ → ℝ)
    (hB : ∀ i : ℕ, ∀ k ∈ tsupport A, ‖directionalJet u i (reciprocalSlope u q) k‖ ≤ B i)
    (j m : ℕ) :
    jetL1 u m (transportedSymbol u q A (j + 1)) ≤
      ∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * B i *
        jetL1 u (m + 1 - i) (transportedSymbol u q A j) := by
  let f := transportedSymbol u q A j
  let g := transportedSymbol u q A (j + 1)
  let a := reciprocalSlope u q
  let W := fun i => ((m + 1).choose i : ℝ) * B i
  have hf := transportedSymbol_smooth hu hq₀ hq₁ hA hz j
  have hg := transportedSymbol_smooth hu hq₀ hq₁ hA hz (j + 1)
  have hfs : tsupport f ⊆ tsupport A := transportedSymbol_support u q A j
  have hgs : tsupport g ⊆ tsupport f :=
    (tsupport_fderiv_apply_subset ℝ u).trans (tsupport_smul_subset_right a f)
  have hfc : HasCompactSupport f := hAc.of_isClosed_subset isClosed_closure hfs
  have hgc : HasCompactSupport g := hfc.of_isClosed_subset isClosed_closure hgs
  have hI (i : ℕ) : Integrable (fun k => W i * ‖directionalJet u (m + 1 - i) f k‖) :=
    (jetL1_integrable u (m + 1 - i) hf hfc).const_mul _
  have hpoint (k : Space3) :
      ‖directionalJet u m g k‖ ≤
        ∑ i ∈ Finset.range (m + 2), W i * ‖directionalJet u (m + 1 - i) f k‖ := by
    by_cases hk : k ∈ tsupport f
    · have hk₀ : k ≠ 0 := fun he => hz (he ▸ hfs hk)
      have he : directionalJet u m g k =
          directionalJet u (m + 1) (fun w => a w • f w) k := rfl
      rw [he, directionalJet_smul u k (m + 1) (reciprocalSlope_smooth hu hq₀ hq₁ hk₀) hf.contDiffAt]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [RCLike.norm_nsmul (K := ℂ), norm_smul, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB i k (hfs hk)) (Nat.cast_nonneg _)) (norm_nonneg _)
    · have hzero (n : ℕ) : directionalJet u n f k = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht => hk (directionalJet_support u n f ht)
      have hzero' : directionalJet u m g k = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht => hk (hgs (directionalJet_support u m g ht))
      simp [hzero, hzero']
  change (∫ k, ‖directionalJet u m g k‖) ≤ _
  refine (integral_mono (jetL1_integrable u m hg hgc)
    (integrable_finsetSum _ fun i _ => hI i) hpoint).trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp only [integral_const_mul, W, jetL1, f]

/-- Constants for iterating the finite Leibniz bound, with all frequency
powers factored outside the constants. -/
def transportConstant (B D : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => D
  | j + 1 => fun m =>
    ∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * B i *
      transportConstant B D j (m + 1 - i)

theorem transportConstant_nonneg {B D : ℕ → ℝ} (hB : ∀ n, 0 ≤ B n) (hD : ∀ n, 0 ≤ D n)
    (j m : ℕ) : 0 ≤ transportConstant B D j m := by
  induction j generalizing m with
  | zero => exact hD m
  | succ j ih =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hB i)) (ih _)

/-- A common derivative scale (S) and a fixed amplitude factor (M)
propagate to exactly (S^{j+m}) at transport order (j) and residual
directional derivative order (m). -/
theorem transportedSymbol_jetL1_le {u : Space3} {q S M : ℝ} (hu : ‖u‖ = 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hS : 0 ≤ S) {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) (hz : (0 : Space3) ∉ tsupport A)
    (B D : ℕ → ℝ) (hB₀ : ∀ i, 0 ≤ B i)
    (hB : ∀ i : ℕ, ∀ k ∈ tsupport A,
      ‖directionalJet u i (reciprocalSlope u q) k‖ ≤ B i * S ^ i)
    (hD : ∀ i : ℕ, jetL1 u i A ≤ D i * M * S ^ i)
    (j m : ℕ) :
    jetL1 u m (transportedSymbol u q A j) ≤ transportConstant B D j m * M * S ^ (j + m) := by
  induction j generalizing m with
  | zero => simpa only [transportedSymbol, transportConstant, zero_add] using hD m
  | succ j ih =>
    refine (transportedSymbol_jetL1_step hu hq₀ hq₁ hA hAc hz _ hB j m).trans ?_
    change _ ≤ (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * B i *
      transportConstant B D j (m + 1 - i)) * M * S ^ (j + 1 + m)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ m + 1 := by
      have := Finset.mem_range.mp hi
      omega
    calc
      _ ≤ ((m + 1).choose i : ℝ) * (B i * S ^ i) *
            (transportConstant B D j (m + 1 - i) * M * S ^ (j + (m + 1 - i))) :=
        mul_le_mul_of_nonneg_left (ih _) (by positivity [hB₀ i])
      _ = _ := by
        have he : i + (j + (m + 1 - i)) = j + 1 + m := by omega
        rw [← he, pow_add]
        ring


/-- The physical annulus with lower endpoint (1/(RD_R)) supports the
transport derivative scale (R^{3/2}) when (D_R) is at most (sqrt R). -/
theorem inverseFrequency_le {R D : ℝ} (hR : 0 < R) (hD : 0 < D)
    (hD' : D ≤ Real.sqrt R) {k : Space3} (hk : (R * D)⁻¹ ≤ ‖k‖) :
    ‖k‖⁻¹ ≤ R ^ (3 / 2 : ℝ) := by
  have hr : 0 < R * D := mul_pos hR hD
  calc
    _ ≤ ((R * D)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hr) hk
    _ = R * D := inv_inv _
    _ ≤ R * Real.sqrt R := mul_le_mul_of_nonneg_left hD' hR.le
    _ = R ^ (1 : ℝ) * R ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by rw [← Real.rpow_add hR]; norm_num

/-- Supplies the uniform hypothesis of the outer localization theorem
from the true frequency margin and the installed directional (L^1)
bounds on the tapered physical Cartesian amplitude. -/
theorem exterior_transport_budget (A : ℝ → Space3 → ℂ) (C K : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (A R) ∧ HasCompactSupport (A R) ∧
      (0 : Space3) ∉ tsupport (A R))
    (hfreq : ∀ R, 1 ≤ R → ∀ k ∈ tsupport (A R), ‖k‖⁻¹ ≤ R ^ (3 / 2 : ℝ))
    (hamp : ∀ i : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ u : Space3, ‖u‖ = 1 →
      jetL1 u i (A R) ≤ D * R ^ (K + 3 * (i : ℝ) / 2)) :
    ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R, ∀ x ∈ outerRegion C R,
      (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) (A R) j k‖) ≤
        D * R ^ (K + 3 * (j : ℝ) / 2) := by
  let Q := (C + 1) / (C + 2)
  have hQ : Q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  choose B hB₀ hB using (fun n : ℕ => reciprocalSlope_jet_le hQ n)
  choose D hD₀ hD using hamp
  refine fun j => ⟨transportConstant B D j 0, transportConstant_nonneg hB₀ hD₀ j 0,
    fun R hR d hd x hx => ?_⟩
  obtain ⟨hx₀, hq₀, hq₁⟩ := outer_parameters hC hR hd hx
  obtain ⟨hA, hAc, hz⟩ := hreg R hR
  let u := direction x
  let q := d / ‖x‖
  let S := R ^ (3 / 2 : ℝ)
  have hu : ‖u‖ = 1 := direction_norm hx₀
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hscale (i : ℕ) : S ^ i = R ^ (3 * (i : ℝ) / 2) := by
    change (R ^ (3 / 2 : ℝ)) ^ i = _
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  have hB' (i : ℕ) (k : Space3) (hk : k ∈ tsupport (A R)) :
      ‖directionalJet u i (reciprocalSlope u q) k‖ ≤ B i * S ^ i := by
    have hk₀ : k ≠ 0 := fun h => hz (h ▸ hk)
    exact (hB i u k hu hk₀ q ⟨hq₀,hq₁⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hfreq R hR k hk) i) (hB₀ i))
  have hD' (i : ℕ) : jetL1 u i (A R) ≤ D i * R ^ K * S ^ i := by
    rw [hscale, mul_assoc, ← Real.rpow_add hr]
    exact hD i R hR u hu
  have h := transportedSymbol_jetL1_le (M := R ^ K) hu hq₀ (hq₁.trans_lt hQ)
    (by positivity : 0 ≤ S) hA hAc hz B D hB₀ hB' hD' j 0
  rw [add_zero, hscale, mul_assoc, ← Real.rpow_add hr] at h
  exact h


open TerminalRadialWindow (Taper)

/-- The norm of an installed physical directional derivative is integrated
on its actual positive frequency band. -/
def jetL1On (u : Space3) (n : ℕ) (f : Space3 → ℂ) (s : Set Space3) : ℝ :=
  ∫ k in s, ‖directionalJet u n f k‖

private theorem directionalJet_smoothAt (u : E) (n : ℕ) {f : E → F} {k : E}
    (hf : ContDiffAt ℝ ∞ f k) : ContDiffAt ℝ ∞ (directionalJet u n f) k := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

/-- Coefficient of the product of two scaled derivative lists. -/
def leibnizConstant (B D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i * D (n - i)

theorem leibnizConstant_nonneg {B D : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i)
    (n : ℕ) : 0 ≤ leibnizConstant B D n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i)) (hD _)

private theorem jetL1On_mul_le (u : Space3) {s : Set Space3} (hs : MeasurableSet s)
    {a f : Space3 → ℂ} (ha : ∀ k ∈ s, ContDiffAt ℝ ∞ a k)
    (hf : ∀ k ∈ s, ContDiffAt ℝ ∞ f k)
    {S Ma Mf : ℝ} (hS : 0 ≤ S) (hMa : 0 ≤ Ma) (B D : ℕ → ℝ) (hB₀ : ∀ i, 0 ≤ B i)
    (hB : ∀ i k, k ∈ s → ‖directionalJet u i a k‖ ≤ B i * Ma * S ^ i)
    (hI : ∀ i, IntegrableOn (fun k => ‖directionalJet u i f k‖) s)
    (hD : ∀ i, jetL1On u i f s ≤ D i * Mf * S ^ i) (n : ℕ) :
    IntegrableOn (fun k => ‖directionalJet u n (fun w => a w * f w) k‖) s ∧
      jetL1On u n (fun w => a w * f w) s ≤ leibnizConstant B D n * (Ma * Mf) * S ^ n := by
  let W := fun i => (n.choose i : ℝ) * (B i * Ma * S ^ i)
  let G := fun k => ∑ i ∈ Finset.range (n + 1), W i * ‖directionalJet u (n - i) f k‖
  have hGI : IntegrableOn G s :=
    integrable_finsetSum _ fun i _ => (hI (n - i)).const_mul (W i)
  have hcont : ContinuousOn (fun k => ‖directionalJet u n (fun w => a w * f w) k‖) s := by
    intro k hk
    exact (directionalJet_smoothAt u n ((ha k hk).mul (hf k hk))).continuousAt.norm.continuousWithinAt
  have hp (k : Space3) (hk : k ∈ s) :
      ‖directionalJet u n (fun w => a w * f w) k‖ ≤ G k := by
    rw [directionalJet_mul u k n (ha k hk) (hf k hk)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB i k hk) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hint : IntegrableOn (fun k => ‖directionalJet u n (fun w => a w * f w) k‖) s := by
    apply hGI.mono' (hcont.aestronglyMeasurable hs)
    filter_upwards [ae_restrict_mem hs] with k hk
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hp k hk
  refine ⟨hint, (setIntegral_mono_on hint hGI hs hp).trans ?_⟩
  unfold G leibnizConstant
  rw [integral_finsetSum _ (fun i _ => (hI (n - i)).const_mul (W i)),
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  rw [integral_const_mul]
  have hW : 0 ≤ W i :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hB₀ i) hMa) (pow_nonneg hS i))
  calc
    _ ≤ W i * (D (n - i) * Mf * S ^ (n - i)) :=
      mul_le_mul_of_nonneg_left (hD (n - i)) hW
    _ = _ := by
      have hp : S ^ n = S ^ i * S ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hi']
      rw [hp]
      dsimp only [W]
      ring

/-- The actual Cartesian taper including the radial Fourier normalization. -/
def cartesianTaper (T : Taper) (k : Space3) : ℂ :=
  (T.χ ‖k‖ : ℂ) / Real.sqrt (2 * Real.pi)

/-- The separately supplied taper and inverse Cotton bounds are supremum
bounds on the actual Cartesian support. The installed angular/radial
physical factor contributes its directional (L^1) bounds on that support. -/
theorem cartesianSymbol_jetL1_le (u : Space3) (T : Taper) (physical cottonInv : Space3 → ℂ)
    {S Mt Mc Mp : ℝ} (hS : 0 ≤ S) (hMt : 0 ≤ Mt) (hMc : 0 ≤ Mc)
    (Bt Bc Dp : ℕ → ℝ) (hBt₀ : ∀ i, 0 ≤ Bt i) (hBc₀ : ∀ i, 0 ≤ Bc i)
    (hT : ∀ k ∈ tsupport (cartesianSymbol T physical cottonInv),
      ContDiffAt ℝ ∞ (cartesianTaper T) k)
    (hC : ∀ k ∈ tsupport (cartesianSymbol T physical cottonInv), ContDiffAt ℝ ∞ cottonInv k)
    (hP : ∀ k ∈ tsupport (cartesianSymbol T physical cottonInv), ContDiffAt ℝ ∞ physical k)
    (hBt : ∀ i k, k ∈ tsupport (cartesianSymbol T physical cottonInv) →
      ‖directionalJet u i (cartesianTaper T) k‖ ≤ Bt i * Mt * S ^ i)
    (hBc : ∀ i k, k ∈ tsupport (cartesianSymbol T physical cottonInv) →
      ‖directionalJet u i cottonInv k‖ ≤ Bc i * Mc * S ^ i)
    (hIp : ∀ i, IntegrableOn (fun k => ‖directionalJet u i physical k‖)
      (tsupport (cartesianSymbol T physical cottonInv)))
    (hDp : ∀ i, jetL1On u i physical (tsupport (cartesianSymbol T physical cottonInv)) ≤
      Dp i * Mp * S ^ i) (n : ℕ) :
    jetL1 u n (cartesianSymbol T physical cottonInv) ≤
      leibnizConstant Bt (leibnizConstant Bc Dp) n * (Mt * (Mc * Mp)) * S ^ n := by
  let A := cartesianSymbol T physical cottonInv
  let s := tsupport A
  let f := fun k => cottonInv k * physical k
  have hs : MeasurableSet s := isClosed_closure.measurableSet
  have hF := fun i : ℕ => jetL1On_mul_le u hs hC hP hS hMc Bc Dp hBc₀ hBc hIp hDp i
  have hA := jetL1On_mul_le u hs hT (fun k hk => (hC k hk).mul (hP k hk))
    hS hMt Bt (leibnizConstant Bc Dp) hBt₀ hBt (fun i => (hF i).1) (fun i => (hF i).2) n
  have he : A = fun k => cartesianTaper T k * f k := by
    funext k
    simp only [A, cartesianSymbol, cartesianTaper, f]
    ring
  have hrestrict : jetL1On u n A s = jetL1 u n A := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro k hk
    have hzero : directionalJet u n A k = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hk (directionalJet_support u n A h)
    simp [hzero]
  rw [← hrestrict, he]
  exact hA.2

end QG.Scalar.Evaporation.TerminalOuterSymbolBudget
