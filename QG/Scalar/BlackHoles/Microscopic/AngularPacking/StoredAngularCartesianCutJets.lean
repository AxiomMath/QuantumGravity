import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningCutJets

/-! The joint cutoff's derivative rate in actual Cartesian momenta. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH hiding count
open scoped ContDiff

namespace QG.Scalar.Microscopic.StoredAngularCartesianCutJets

open StoredAngularOpeningCutJets (labelCut labelCut_derivative_bound)
open StoredAngularUniformOpening (width width_and_degree_rate)
open StoredPartnerRegularity (contDiff_momentum energy_contDiffAt)
open StoredPartnerColumns (count)
open StoredPolygonCoordinates (length_pos)
open private coreRaw_support cut_raw_subset cutCoefficient cutData
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut
open private numerator from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity
open private labelCut_eq referenceProfile_smooth from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningCutJets

variable {n : ℕ}

private def labels (c : Constants) (u : Shell n) : Space3 × ℝ :=
  (Body.momentum c u, Body.energy c u)

private theorem labels_smul (c : Constants) {a : ℝ} (ha : 0 < a) (u : Shell n) :
    labels c (a • u) = a • labels c u := by
  ext : 1
  · simp only [labels, Body.momentum, Prod.smul_fst, Pi.smul_apply, ← Finset.smul_sum,
      smul_smul, mul_comm a]
  · simp only [labels, Body.energy, frequency, Prod.smul_snd, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private def regularShell (n : ℕ) : Set (Shell n) :=
  ⋂ j, {u | u j ≠ 0}

private theorem regularShell_open (n : ℕ) : IsOpen (regularShell n) := by
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_ne_fun (continuous_apply j) continuous_const

private theorem labels_smooth {c : Constants} {u : Shell n} (hu : u ∈ regularShell n) :
    ContDiffAt ℝ ∞ (labels c) u :=
  (contDiff_momentum c).contDiffAt.prodMk (energy_contDiffAt (mem_iInter.mp hu))

private def scaledCore (n : ℕ) : Set (Shell n) :=
  Metric.closedBall 0 2 ∩ ⋂ j, {u | 1/14 ≤ ‖u j‖}

private theorem scaledCore_subset (n : ℕ) : scaledCore n ⊆ regularShell n := by
  intro u hu
  apply mem_iInter.mpr
  intro j hz
  have hj := mem_iInter.mp hu.2 j
  change (1/14 : ℝ) ≤ ‖u j‖ at hj
  rw [hz, norm_zero] at hj
  norm_num at hj

private theorem labels_bound (c : Constants) (n q : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ i ≤ q, ∀ u ∈ scaledCore n,
      ‖iteratedFDeriv ℝ i (labels c) u‖ ≤ K := by
  have hk : IsCompact (scaledCore n) :=
    (isCompact_closedBall _ _).inter_right (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_apply j).norm)
  have hex (i : ℕ) : ∃ A : ℝ, ∀ u ∈ scaledCore n, ‖iteratedFDeriv ℝ i (labels c) u‖ ≤ A :=
    hk.exists_bound_of_continuousOn fun u hu =>
      ((labels_smooth (scaledCore_subset n hu)).continuousAt_iteratedFDeriv
        (k := i) (by simp)).continuousWithinAt
  choose A hA using hex
  refine ⟨1 + ∑ i ∈ Finset.range (q+1), max 0 (A i),
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => le_max_left 0 (A i)), ?_⟩
  intro i hi u hu
  exact (hA i u hu).trans ((le_max_right 0 _).trans
    ((Finset.single_le_sum (f := fun j => max 0 (A j)) (fun j _ => le_max_left 0 (A j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)))

private theorem pullback_scale {g : Shell n → ℝ} {a : ℝ} (ha : 0 < a)
    (q : ℕ) (u : Shell n) :
    iteratedFDeriv ℝ q g (a • u) =
      (a⁻¹)^q • iteratedFDeriv ℝ q (fun v => g (a • v)) u := by
  let T : Shell n ≃L[ℝ] Shell n :=
    (LinearEquiv.smulOfNeZero ℝ (Shell n) a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearEquiv
  let f : Shell n → ℝ := fun v => g (a • v)
  have hT (z : Shell n) : T z = a⁻¹ • z := rfl
  have hfun : f ∘ T = g := by
    funext z
    simp [f, hT, smul_smul, mul_inv_cancel₀ ha.ne']
  have h := T.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := a • u) (mem_univ _) q
  simp only [hfun, preimage_univ, iteratedFDerivWithin_univ, hT,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
  rw [h]
  ext v
  simp only [f, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, hT, smul_apply]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

/-- On the ordinary-leg collar of the stored partner, a Cartesian derivative
of the joint label factor costs the sum of the inverse scales for the shell
and window. The constant fixes only the model, arity and derivative order. -/
theorem labelCut_cartesian_derivative_bound (c : Constants) (n q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (a e δ : ℝ), 0 < a → ∀ (hδ : 0 < δ) (k : Shell n),
      ‖k‖ ≤ a*2 → (∀ j, a/14 ≤ ‖k j‖) →
      ‖iteratedFDeriv ℝ q (labelCut e hδ ∘ labels c) k‖ ≤
        K * (a⁻¹ + δ⁻¹)^q := by
  obtain ⟨M, hM, hLabels⟩ := labels_bound c n q
  choose A hA hCut using labelCut_derivative_bound
  let B := ∑ i ∈ Finset.range (q+1), A i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hA i
  refine ⟨q.factorial * B * M^q, by positivity, ?_⟩
  intro a e δ ha hδ k hk hlegs
  let u : Shell n := a⁻¹ • k
  have hku : k = a • u := by simp [u, smul_smul, mul_inv_cancel₀ ha.ne']
  have hu : u ∈ scaledCore n := by
    refine ⟨?_, mem_iInter.mpr ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖a⁻¹ • k‖ ≤ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
      exact (div_le_iff₀ ha).mpr (by simpa [mul_comm] using hk)
    · intro j
      change (1/14 : ℝ) ≤ ‖a⁻¹ • k j‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div,
        le_div_iff₀ ha]
      simpa [div_eq_mul_inv, mul_comm] using hlegs j
  have hus := scaledCore_subset n hu
  let L := max 1 (a * δ⁻¹)
  have hL : 1 ≤ L := le_max_left 1 _
  let g : Space3 × ℝ → ℝ := fun z => labelCut e hδ (a • z)
  have hs : ContDiff ℝ ∞ (labelCut e hδ) := by
    rw [labelCut_eq]
    exact referenceProfile_smooth.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
  have hg : ContDiff ℝ ∞ g := hs.comp (contDiff_id.const_smul a)
  have houter (i : ℕ) (hi : i ≤ q) :
      ‖iteratedFDeriv ℝ i g (labels c u)‖ ≤ B * L^q := by
    change ‖iteratedFDeriv ℝ i (fun z => labelCut e hδ (a • z)) (labels c u)‖ ≤ _
    rw [congrFun (iteratedFDeriv_comp_const_smul a
      (hs.of_le (by simp) : ContDiff ℝ i (labelCut e hδ))) _, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ha.le _)]
    calc
      _ ≤ a^i * (A i * (δ⁻¹)^i) :=
        mul_le_mul_of_nonneg_left (hCut i _ _ hδ _) (pow_nonneg ha.le _)
      _ = A i * (a * δ⁻¹)^i := by rw [mul_pow]; ring
      _ ≤ B * L^q := by
        refine mul_le_mul
          (Finset.single_le_sum (fun j _ => hA j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
          ((pow_le_pow_left₀ (by positivity) (le_max_right _ _) i).trans
            (pow_le_pow_right₀ hL hi)) (by positivity) hB
  have hinner (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) :
      ‖iteratedFDeriv ℝ i (labels c) u‖ ≤ M^i :=
    (hLabels i hiq u hu).trans (by simpa only [pow_one] using pow_le_pow_right₀ hM hi)
  have ho := regularShell_open n
  have hcomp := norm_iteratedFDerivWithin_comp_le (n := q) hg.contDiffOn
    (fun v hv => (labels_smooth hv).contDiffWithinAt) (by simp) uniqueDiffOn_univ
    ho.uniqueDiffOn (mapsTo_univ _ _) hus
    (fun i hi => by simpa only [iteratedFDerivWithin_univ] using houter i hi)
    (fun i hi hi' => by rw [iteratedFDerivWithin_of_isOpen i ho hus]; exact hinner i hi hi')
  rw [iteratedFDerivWithin_of_isOpen q ho hus] at hcomp
  rw [hku, pullback_scale ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_pos.mpr ha).le _)]
  have heq : (fun v : Shell n => (labelCut e hδ ∘ labels c) (a • v)) = g ∘ labels c := by
    funext v
    exact congrArg (labelCut e hδ) (labels_smul c ha v)
  rw [heq]
  have hrate : a⁻¹ * L ≤ a⁻¹ + δ⁻¹ := by
    rcases le_total 1 (a * δ⁻¹) with h | h
    · simp only [L, max_eq_right h, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      exact le_add_of_nonneg_left (inv_pos.mpr ha).le
    · simp only [L, max_eq_left h, mul_one]
      exact le_add_of_nonneg_right (inv_pos.mpr hδ).le
  calc
    _ ≤ (a⁻¹)^q * (q.factorial * (B * L^q) * M^q) :=
      mul_le_mul_of_nonneg_left hcomp (pow_nonneg (inv_pos.mpr ha).le _)
    _ = q.factorial * B * M^q * (a⁻¹ * L)^q := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrate _) (by positivity)

/-- On the support of the actual stored partner numerator, the inverse
shell scale is absorbed by the inverse label width. -/
theorem stored_labelCut_cartesian_derivative_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {e δ : ℝ} (_he : 0 < e) (hδ : 0 < δ),
      δ ≤ e/(64*count odd) → ∀ k ∈ tsupport (numerator c (cutCoefficient e odd hδ)),
        ‖iteratedFDeriv ℝ q (fun v : Shell (count odd) =>
          labelCut e hδ (Body.momentum c v, Body.energy c v)) k‖ ≤ K * (δ⁻¹)^q := by
  obtain ⟨K, hK, hb⟩ := labelCut_cartesian_derivative_bound c (count odd) q
  refine ⟨K * (c.length+1)^q, by have := length_pos c; positivity, ?_⟩
  intro e δ he hδ hwidth k hk
  have hraw := coreRaw_support he hwidth (cut_raw_subset hδ hk)
  have hN : (1 : ℝ) ≤ count odd := by cases odd <;> norm_num [count]
  have hN' : (count odd : ℝ) ≤ 7 := by cases odd <;> norm_num [count]
  have hNp : 0 < (count odd : ℝ) := zero_lt_one.trans_le hN
  have ha : 0 < e/c.length := div_pos he (length_pos c)
  have hk' : ‖k‖ ≤ (e/c.length)*2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [mul_comm (e/c.length), ← mul_div_assoc, le_div_iff₀ (length_pos c), mul_comm ‖k j‖]
    have hf := (abs_le.mp (hraw.1 j)).2
    have h₀ := div_le_self he.le hN
    unfold frequency at hf
    linarith only [hf, h₀, he]
  have hleg (j : Fin (count odd)) : (e/c.length)/14 ≤ ‖k j‖ := by
    rw [div_right_comm, div_le_iff₀ (length_pos c), mul_comm ‖k j‖]
    have hf := (abs_le.mp (hraw.1 j)).1
    have h₀ := div_le_div_of_nonneg_left he.le hNp hN'
    unfold frequency at hf
    linarith only [hf, h₀, he]
  have hd : δ ≤ e := hwidth.trans (div_le_self he.le (by linarith))
  have hrate : (e/c.length)⁻¹ + δ⁻¹ ≤ (c.length+1)*δ⁻¹ := by
    rw [inv_div, div_eq_mul_inv, add_mul, one_mul]
    exact add_le_add_left
      (mul_le_mul_of_nonneg_left (inv_anti₀ hδ hd) (length_pos c).le) _
  refine (hb _ _ _ ha hδ k hk' hleg).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrate _) hK

/-- The normalized envelope keeps the original numerator support, so
the Cartesian label estimate also applies there. -/
theorem envelope_labelCut_cartesian_derivative_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {s : IdleLaw.Setting} {e m τ C δ : ℝ}
      (he : 0 < e) (hδ : 0 < δ) (hsmall : δ ≤ e/(64*count odd))
      (hband : Icc (e/count odd/2) (2*(e/count odd)) ⊆ BodyPlacement.partnerBand s C)
      (hprice : 2*δ ≤ C*m^(-1+τ)),
      ∀ k ∈ tsupport (StoredAngularUniformCut.makeEnvelope
          (c := c) he hδ hsmall hband hprice).envelope.fn,
        ‖iteratedFDeriv ℝ q (fun v : Shell (count odd) =>
          labelCut e hδ (Body.momentum c v, Body.energy c v)) k‖ ≤ K * (δ⁻¹)^q := by
  obtain ⟨K, hK, hb⟩ := stored_labelCut_cartesian_derivative_bound c odd q
  refine ⟨K, hK, ?_⟩
  intro s e m τ C δ he hδ hsmall hband hprice k hk
  let D := cutData (c := c) he hδ hsmall hband hprice
  have hsub : tsupport (StoredPartnerHalfDensity.profile D).fn ⊆
      tsupport (numerator c (cutCoefficient e odd hδ)) :=
    closure_mono fun _ hp h => hp (StoredPartnerHalfDensity.profile_eq_zero D h)
  exact hb he hδ hsmall k (hsub hk)

/-- The original opening width supplies the physical mass rate for each
Cartesian derivative of the label cutoff. -/
theorem opening_labelCut_cartesian_derivative_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x}
      {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
      {m τ C : ℝ} (P : QG.Canonical.BH.IdleLaw.Opening B s),
      7 * P.ports.C < C → IdleLaw.threshold s ≤ m → τ ≤ 7/36 →
      ∀ (hδ : 0 < width odd P.d.partner m τ C) k,
        k ∈ tsupport (numerator c (cutCoefficient P.d.partner odd hδ)) →
        ‖iteratedFDeriv ℝ q (fun v : Shell (count odd) =>
          labelCut P.d.partner hδ (Body.momentum c v, Body.energy c v)) k‖ ≤
            K * ((450*C+4/C)*m^(1-τ))^q := by
  obtain ⟨K, hK, hb⟩ := stored_labelCut_cartesian_derivative_bound c odd q
  refine ⟨K, hK, ?_⟩
  intro x w f J F B s m τ C P hports hm hτ hδ k hk
  have he : 0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hdeg : 0 ≤ (IdleLaw.Jp s : ℝ)/P.d.partner := div_nonneg (Nat.cast_nonneg _) he.le
  have hwidth := (le_add_of_nonneg_right hdeg).trans (width_and_degree_rate P hports hm hτ odd)
  exact (hb he hδ (min_le_left _ _) k hk).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hδ).le hwidth q) hK)

end QG.Scalar.Microscopic.StoredAngularCartesianCutJets
