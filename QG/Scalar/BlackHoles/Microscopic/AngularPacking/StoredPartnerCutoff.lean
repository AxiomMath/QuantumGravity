import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerBands
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerGeometry
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity
import QG.Scalar.BlackHoles.Records.Outgoing.PreparedRotorGraph

/-! A normalized rotation-degree-zero column on the literal stored band.
The centre energy can vary strictly inside the original opening tolerance. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BindingRanges
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Microscopic.StoredPartnerCutoff

open StoredPolygonCoordinates StoredPartnerRegularity StoredPartnerGeometry
open StoredPartnerColumns (count Profile)
open StoredPartnerBands (centre centre_price centre_frequency)
open PhysicalHardShellCutoffs (energy_perm)
open private momentum_perm bump bump_bound bump_center from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private rotor_one_mem_degree from QG.Scalar.BlackHoles.Records.Outgoing.PreparedRotorGraph

variable {c : Constants} {s : IdleLaw.Setting} {e m τ C t δ : ℝ} {odd : Bool}

private theorem count_pos (odd : Bool) : 0 < count odd := by cases odd <;> decide

private def leg (a : ℝ) (ha : 0 < a) (hδ : 0 < δ) (E : ℝ)
    (y : Space3) : ℝ :=
  bump (a^2) (mul_pos ha hδ) (E^2 * ‖y‖^2)

private def coefficient (t : ℝ) (odd : Bool) (ht : 0 < t) (hδ : 0 < δ)
    (P : Space3) (E : ℝ) (y : Shell (count odd)) : ℂ :=
  ↑(bump 0 (sq_pos_of_pos hδ) (‖P‖^2) * bump t hδ E *
    ∏ j, leg (t / count odd) (div_pos ht (Nat.cast_pos.mpr (count_pos odd))) hδ E (y j))

private def raw (c : Constants) (t : ℝ) (odd : Bool) (ht : 0 < t) (hδ : 0 < δ)
    (k : Shell (count odd)) : ℂ :=
  coefficient t odd ht hδ (Body.momentum c k) (Body.energy c k) (shape k)

private theorem leg_bound {a E : ℝ} {ha : 0 < a} {hδ : 0 < δ} {y : Space3}
    (hE : 0 ≤ E) (h : leg a ha hδ E y ≠ 0) :
    |E * ‖y‖ - a| < δ := by
  have hz : 0 ≤ E * ‖y‖ := mul_nonneg hE (norm_nonneg _)
  have hcut := bump_bound h
  rw [← mul_pow, sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ E * ‖y‖ + a)] at hcut
  exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left
    (show a ≤ E * ‖y‖ + a by linarith) (abs_nonneg _)).trans_lt
    (by nlinarith only [hcut])) ha.le

private theorem raw_pointwise {ht : 0 < t} {hδ : 0 < δ} (hsmall : 4*δ < t/count odd)
    {k : Shell (count odd)} (h : raw c t odd ht hδ k ≠ 0) :
    (∀ j, |frequency c (k j) - t/count odd| ≤ 3*δ) ∧
    |Body.energy c k - t| ≤ δ ∧ ‖Body.momentum c k‖ ≤ δ := by
  have h' : bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c k‖^2) *
      bump t hδ (Body.energy c k) *
      (∏ j, leg (t / count odd) (div_pos ht (Nat.cast_pos.mpr (count_pos odd))) hδ
        (Body.energy c k) (shape k j)) ≠ 0 := by
    intro hz
    exact h (by rw [raw, coefficient, hz, Complex.ofReal_zero])
  have hE := bump_bound (right_ne_zero_of_mul (left_ne_zero_of_mul h'))
  have hP := bump_bound (left_ne_zero_of_mul (left_ne_zero_of_mul h'))
  rw [sub_zero, abs_of_nonneg (sq_nonneg (‖Body.momentum c k‖))] at hP
  have hP' : ‖Body.momentum c k‖ ≤ δ := by nlinarith [norm_nonneg (Body.momentum c k)]
  have h1 : (1 : ℝ) ≤ count odd := Nat.one_le_cast.mpr (count_pos odd)
  have ht' := div_le_self ht.le h1
  have hE' : 0 ≤ Body.energy c k := by linarith [(abs_le.mp hE.le).1]
  have hρ : radius c k ≠ 0 := by
    intro hzero
    have hd := radius_deviation c (count_pos odd) k
    rw [hzero, sub_zero, abs_of_nonneg hE'] at hd
    linarith [(abs_le.mp hE.le).1]
  refine ⟨fun j => ?_, hE.le, hP'⟩
  have hp := right_ne_zero_of_mul h'
  have hj := leg_bound hE' (fun hj => hp (Finset.prod_eq_zero (Finset.mem_univ j) hj))
  have hd := lab_rest_deviation c (count_pos odd) k hρ j
  calc
    _ = |(frequency c (k j) - Body.energy c k * ‖shape k j‖) +
        (Body.energy c k * ‖shape k j‖ - t / count odd)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hd, hj, hP'])

private theorem raw_support {ht : 0 < t} {hδ : 0 < δ} (hsmall : 4*δ < t/count odd) :
    tsupport (raw c t odd ht hδ) ⊆
    {k | (∀ j, |frequency c (k j) - t/count odd| ≤ 3*δ) ∧
      |Body.energy c k - t| ≤ δ ∧ ‖Body.momentum c k‖ ≤ δ} := by
  apply closure_minimal (fun k hk => raw_pointwise hsmall (k := k) hk)
  change IsClosed ({k : Shell (count odd) | ∀ j, |frequency c (k j) - t/count odd| ≤ 3*δ} ∩
    ({k : Shell (count odd) | |Body.energy c k-t| ≤ δ} ∩
     {k : Shell (count odd) | ‖Body.momentum c k‖ ≤ δ}))
  have hfreq (j : Fin (count odd)) :
      Continuous (fun k : Shell (count odd) => frequency c (k j)) := by unfold frequency; fun_prop
  have hE : Continuous (Body.energy c : Shell (count odd) → ℝ) :=
    continuous_finsetSum _ fun j _ => hfreq j
  apply IsClosed.inter _ ((isClosed_le ((hE.sub continuous_const).abs) continuous_const).inter
    (isClosed_le (contDiff_momentum c).continuous.norm continuous_const))
  rw [show {k : Shell (count odd) | ∀ j, |frequency c (k j) - t/count odd| ≤ 3*δ} =
     ⋂ j : Fin (count odd), {k : Shell (count odd) | |frequency c (k j) - t/count odd| ≤ 3*δ}
     by ext k; simp]
  exact isClosed_iInter fun j => isClosed_le (((hfreq j).sub continuous_const).abs) continuous_const

private theorem raw_regular {ht : 0 < t} {hδ : 0 < δ} (hsmall : 4*δ < t/count odd) :
    tsupport (raw c t odd ht hδ) ⊆ {k | Regular c k} := by
  intro k hk
  obtain ⟨hleg, _, hP⟩ := raw_support (c := c) (ht := ht) (hδ := hδ) hsmall hk
  apply regular_of_momentum c (count_pos odd)
  intro j
  have h1 : (1 : ℝ) ≤ count odd := Nat.one_le_cast.mpr (count_pos odd)
  have hp := div_le_self (norm_nonneg (Body.momentum c k)) h1
  linarith [(abs_le.mp (hleg j)).1]

private theorem raw_smooth {ht : 0 < t} {hδ : 0 < δ} (hsmall : 4*δ < t/count odd)
    {k : Shell (count odd)} (hk : k ∈ tsupport (raw c t odd ht hδ)) :
    ContDiffAt ℝ ∞ (raw c t odd ht hδ) k := by
  have hreg := raw_regular (c := c) (ht := ht) (hδ := hδ) hsmall hk
  have hy := shape_contDiffAt hreg.2.1 hreg.2.2.1.ne'
  have hE := energy_contDiffAt (c := c) hreg.1
  change ContDiffAt ℝ ∞ (fun q : Shell (count odd) =>
    (↑(bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c q‖^2) * bump t hδ (Body.energy c q) *
      ∏ j, leg (t / count odd) (div_pos ht (Nat.cast_pos.mpr (count_pos odd))) hδ
        (Body.energy c q) (shape q j)) : ℂ)) k
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp
  apply ContDiffAt.mul
  · exact (((bump 0 (sq_pos_of_pos hδ)).contDiff.comp
      ((contDiff_norm_sq ℝ).comp (contDiff_momentum c))).contDiffAt).mul
      ((bump t hδ).contDiff.contDiffAt.comp k hE)
  · apply contDiffAt_prod
    intro j _
    unfold leg
    exact (bump _ _).contDiff.contDiffAt.comp k ((hE.pow 2).mul
      ((contDiff_norm_sq ℝ).contDiffAt.comp k
        ((contDiff_apply ℝ Space3 j).contDiffAt.comp k hy)))

private theorem raw_compact {ht : 0 < t} {hδ : 0 < δ} (hsmall : 4*δ < t/count odd) :
    HasCompactSupport (raw c t odd ht hδ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Shell (count odd))
    ((t / count odd + 3*δ) / c.length))
  intro k hk
  by_contra! h
  apply hk
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpos : 0 ≤ (t / count odd + 3*δ) / c.length := by
    have hN : (0 : ℝ) < count odd := Nat.cast_pos.mpr (count_pos odd)
    exact div_nonneg (add_nonneg (div_nonneg ht.le hN.le) (by positivity)) (length_pos c).le
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  intro j
  have hleg := (abs_le.mp ((raw_pointwise hsmall h).1 j)).2
  exact (le_div_iff₀ (length_pos c)).mpr (by unfold frequency at hleg; linarith)

private theorem raw_nonzero (ht : 0 < t) (hδ : 0 < δ) (odd : Bool) :
    raw c t odd ht hδ (centre c t odd) ≠ 0 := by
  obtain ⟨he, hp⟩ := centre_price c t ht odd
  have hr : radius c (centre c t odd) = t := by
    have h := radius_deviation c (count_pos odd) (centre c t odd)
    rw [hp, he, norm_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h.symm
  have hfreq (j : Fin (count odd)) : t * ‖shape (centre c t odd) j‖ = t / count odd := by
    have hl := centred_frequency c (k := centre c t odd) (hr.trans_ne ht.ne') j
    rw [hr] at hl
    have hs : centred (centre c t odd) j = centre c t odd j := by
      have hsum : ∑ i, centre c t odd i = 0 := by
        have h := congrArg (c.length⁻¹ • ·) hp
        simpa only [Body.momentum, smul_smul, inv_mul_cancel₀ (length_pos c).ne', one_smul, smul_zero] using h
      simp [centred, hsum]
    rw [hs, centre_frequency c t ht odd j] at hl
    exact hl.symm
  have hfreq' (j : Fin (count odd)) : t^2 * ‖shape (centre c t odd) j‖^2 = (t/count odd)^2 := by
    rw [← mul_pow, hfreq]
  rw [raw, coefficient, hp, he]
  simp only [leg, norm_zero, zero_pow (by decide : 2 ≠ 0), bump_center, hfreq', Finset.prod_const_one,
    mul_one, Complex.ofReal_one]
  exact one_ne_zero

private def cutoffData (ht : 0 < t) (hδ : 0 < δ) (hsmall : 4*δ < t/count odd)
    (hband : Icc (t/count odd-3*δ) (t/count odd+3*δ) ⊆ BodyPlacement.partnerBand s C)
    (hbudget : |t-e| + 2*δ ≤ C*m^(-1+τ)) : StoredPartnerHalfDensity.Data c s e m τ C odd := by
  refine ⟨coefficient t odd ht hδ, ?_, ?_, raw_compact hsmall, raw_regular hsmall, ?_,
    ?_, ⟨centre c t odd, raw_nonzero ht hδ odd⟩⟩
  · intro P E y _ _
    refine ⟨coefficient t odd ht hδ P E y • (1 : Mat3 → ℂ), Submodule.smul_mem _ _
      (rotor_one_mem_degree _), fun G hG => ?_⟩
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, coefficient, leg, spun_norm hG]
  · exact fun k hk => raw_smooth hsmall hk
  · intro π k
    simp only [pull, energy_perm, momentum_perm, halfDensity_perm, shape_perm, coefficient,
      Function.comp_apply]
    rw [Equiv.prod_comp π (fun j => leg _ _ hδ (Body.energy c k) (shape k j))]
  · intro k hk
    obtain ⟨hleg, hE, hP⟩ := raw_pointwise hsmall (k := k) hk
    refine ⟨fun j => hband ?_, ?_⟩
    · have h := abs_le.mp (hleg j)
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    · have htriangle : |Body.energy c k - e| ≤ |Body.energy c k - t| + |t-e| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (Body.energy c k - t) (t-e)
      linarith only [hE, hP, htriangle, hbudget]

variable (ht : 0 < t) (hδ : 0 < δ) (hsmall : 4*δ < t/count odd)
  (hband : Icc (t/count odd-3*δ) (t/count odd+3*δ) ⊆ BodyPlacement.partnerBand s C)
  (hbudget : |t-e| + 2*δ ≤ C*m^(-1+τ))

/-- The local cutoff produces a canonical profile on the registered price band. -/
def profile : Profile c s e m τ C odd :=
  StoredPartnerHalfDensity.profile (cutoffData ht hδ hsmall hband hbudget)

theorem profile_energy {k : Shell (count odd)}
    (hk : (profile (c := c) ht hδ hsmall hband hbudget).fn k ≠ 0) :
    |Body.energy c k - t| ≤ δ := by
  apply (raw_pointwise (ht := ht) (hδ := hδ) hsmall (k := k) ?_).2.1
  intro hzero
  exact hk (StoredPartnerHalfDensity.profile_eq_zero (cutoffData ht hδ hsmall hband hbudget) hzero)

theorem profile_even (k : Shell (count odd)) :
    (profile (c := c) ht hδ hsmall hband hbudget).fn (-k) =
      (profile (c := c) ht hδ hsmall hband hbudget).fn k := by
  have h := StoredPartnerHalfDensity.profile_parity
    (cutoffData (c := c) ht hδ hsmall hband hbudget) 1 (fun q => by
    change pull c (coefficient t odd ht hδ) (-q) = 1 * pull c (coefficient t odd ht hδ) q
    simp only [pull, momentum_neg, energy_neg, shape_neg, halfDensity_neg, coefficient,
      Pi.neg_apply, leg, norm_neg, one_mul]) k
  simpa only [profile, one_mul] using h

end QG.Scalar.Microscopic.StoredPartnerCutoff
