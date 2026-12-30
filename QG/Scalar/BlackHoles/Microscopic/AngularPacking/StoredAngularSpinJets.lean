import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularEnvelopeJets
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardSpinJets

/-! Spin-uniform derivatives in the compact scaled stored-frame charts. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Canonical.BindingRanges
open QG.Scalar.Binding
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.StoredAngularSpinJets

open MovingSpin MovingSpinCover PressureHardSpinJets
open StoredPartnerColumns (count)
open StoredPartnerRegularity StoredPolygonCoordinates
open StoredAngularFrame (orientation orientation_smooth frame_proper frame_smooth)
open StoredAngularFrameDerivatives (shape_smul derivative_scale)
open StoredAngularUniformCut (fixedWeights fixedWeights_smooth)
open StoredAngularEnvelopeJets (envelope)
open private scaledRegular scaledRegular_compact scaledRegular_regular support_scaledRegular
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularHalfDensityJets
open private regular_nhds from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerRegularity
open private opening_price_pos opening_constant_pos openingCutData
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningNormalization
open private width_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformOpening
open private cutCoefficient from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut
open private numerator from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity
open private compressCLM wordMatrix_contDiffOn from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardSpinJets

variable {c : Constants} {odd : Bool}

private def regularDomain (c : Constants) (odd : Bool) : Set (Shell (count odd)) :=
  {k | Regular c k ∧ orientation (fixedWeights odd) (shape k) ≠ 0}

private theorem regularDomain_open (c : Constants) (odd : Bool) : IsOpen (regularDomain c odd) := by
  apply isOpen_iff_mem_nhds.mpr
  intro k hk
  have hr : Regular c k := hk.1
  have h := ((orientation_smooth (fixedWeights_smooth odd)).contDiffAt.comp k
    (shape_contDiffAt hr.2.1 hr.2.2.1.ne')).continuousAt
  exact (regular_nhds hr).and (h.eventually_ne hk.2)

private def asFrame (R : Mat3) : VacancySO3 :=
  if h : spinFrame R then
    ⟨R, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr h.1, h.2⟩⟩
  else 1

/-- On the determinant collar this reads the original recovered frame. -/
def properFrame (odd : Bool) (k : Shell (count odd)) : VacancySO3 :=
  asFrame (StoredAngularFrameDerivatives.read (fixedWeights odd) k)

theorem properFrame_val {k : Shell (count odd)} (hk : orientation (fixedWeights odd) (shape k) ≠ 0) :
    (properFrame odd k).val = StoredAngularFrameDerivatives.read (fixedWeights odd) k := by
  have hr : spinFrame (StoredAngularFrameDerivatives.read (fixedWeights odd) k) := frame_proper hk
  simp only [properFrame, asFrame, dite_eq_left hr]

private theorem properFrame_smul {a : ℝ} (ha : 0 < a) (k : Shell (count odd)) :
    properFrame odd (a • k) = properFrame odd k := by
  unfold properFrame StoredAngularFrameDerivatives.read
  rw [shape_smul ha]

open scoped Matrix.Norms.Elementwise in
private theorem properFrame_entry_contDiffAt {k : Shell (count odd)}
    (hk : k ∈ regularDomain c odd) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => (properFrame odd z).val i j) k := by
  have hr : Regular c k := hk.1
  have hread := (frame_smooth (fixedWeights_smooth odd) hk.2).comp k
    (shape_contDiffAt hr.2.1 hr.2.2.1.ne')
  have hentry : ContDiff ℝ ∞ (fun A : Mat3 => A i j) :=
    (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin 3 → ℝ) i)
  refine (hentry.contDiffAt.comp k hread).congr_of_eventuallyEq ?_
  have he : ∀ᶠ z in 𝓝 k, z ∈ regularDomain c odd := (regularDomain_open c odd).mem_nhds hk
  exact he.mono fun z hz =>
    congrArg (fun A : Mat3 => A i j) (properFrame_val hz.2)

private def relative (odd : Bool) (P : VacancySO3) (k : Shell (count odd)) : VacancySO3 :=
  P⁻¹ * properFrame odd k

private theorem relative_entry_contDiffAt {k : Shell (count odd)} (hk : k ∈ regularDomain c odd)
    (P : VacancySO3) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => (relative odd P z).val i j) k := by
  change ContDiffAt ℝ ∞ (fun z => ∑ t : Fin 3, (P⁻¹).val i t * (properFrame odd z).val t j) k
  exact ContDiffAt.sum fun t _ => contDiffAt_const.mul (properFrame_entry_contDiffAt hk t j)

private def chart (c : Constants) (odd : Bool) (P : VacancySO3) : Set (Shell (count odd)) :=
  {k ∈ regularDomain c odd | 0 < traceCoordinate (relative odd P k).val}

private theorem chart_open (c : Constants) (odd : Bool) (P : VacancySO3) : IsOpen (chart c odd P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro k hk
  have he (i : Fin 3) := (relative_entry_contDiffAt hk.1 P i i).continuousAt
  have ht : ContinuousAt (fun k => traceCoordinate (relative odd P k).val) k :=
    (((continuousAt_const.add (he 0)).add (he 1)).add (he 2)).div_const 4
  exact inter_mem ((regularDomain_open c odd).mem_nhds hk.1) (continuousAt_const.eventually_lt ht hk.2)

private theorem own_chart {k : Shell (count odd)} (hk : k ∈ regularDomain c odd) :
    k ∈ chart c odd (properFrame odd k) := by
  refine ⟨hk, ?_⟩
  simp only [relative, inv_mul_cancel]
  norm_num [traceCoordinate, Matrix.one_apply]

private theorem trace_smooth (c : Constants) (odd : Bool) (P : VacancySO3) :
    ContDiffOn ℝ ∞ (fun z => traceLift (relative odd P z).val) (chart c odd P) :=
  traceLift_contDiffOn (fun i j _ hk => (relative_entry_contDiffAt hk.1 P i j).contDiffWithinAt)
    (fun _ hk => hk.2)

private theorem relative_spin_smooth (c : Constants) (odd : Bool) (P : VacancySO3) (J : ℕ) :
    ContDiffOn ℝ ∞ (fun z => descended J (relative odd P z)) (chart c odd P) := by
  let g := fun z => traceLift (relative odd P z).val
  have hg := trace_smooth c odd P
  have hPower : ContDiffOn ℝ ∞ (fun z => symmetricPower (2*J) (g z)) (chart c odd P) :=
    (compressCLM (2*J)).contDiff.comp_contDiffOn (wordMatrix_contDiffOn g hg (2*J))
  exact hPower.congr fun z hz => descended_traceLift (relative odd P z) hz.2 J

private theorem proper_spin_eq (odd : Bool) (P : VacancySO3) (J : ℕ) (k : Shell (count odd)) :
    descended J (properFrame odd k) = descended J P * descended J (relative odd P k) := by
  rw [← descended_mul, relative, mul_inv_cancel_left]

private theorem descended_norm_le (P : VacancySO3) (J : ℕ) : ‖descended J P‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := cover_surjective P
  rw [descended_cover]
  change ‖symmetricPower (2*J) g.val‖ ≤ 1
  have hg : g.val.conjTranspose * g.val = 1 := Matrix.mem_unitaryGroup_iff'.mp g.property.1
  let A := symmetricPower (2*J) g.val
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [show A.conjTranspose * A = 1 from symmetricPower_unitary (2*J) _ hg, norm_one] at h
  change ‖A‖ ≤ 1
  exact (sq_le_sq₀ (norm_nonneg A) zero_le_one).1 (by rw [pow_two, ← h, one_pow])

private theorem compact_chart_jets (P : VacancySO3) {K : Set (Shell (count odd))}
    (hK : IsCompact K) (hsub : K ⊆ chart c odd P) (q : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ u ∈ K, ∀ J : ℕ,
      ‖iteratedFDeriv ℝ q (fun z => descended J (properFrame odd z)) u‖ ≤ ((2*J : ℕ)*M)^q := by
  let A := fun z => traceLift (relative odd P z).val
  have hs := chart_open c odd P
  have hA := trace_smooth c odd P
  have hBound (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u ∈ K, ‖iteratedFDeriv ℝ j A u‖ ≤ C := by
    have hc : ContinuousOn (iteratedFDeriv ℝ j A) K := fun u hu =>
      (((hA.contDiffAt (hs.mem_nhds (hsub hu))).continuousAt_iteratedFDeriv (k := j) (by simp))
        ).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun u hu => (hC u hu).trans (le_max_left _ _)⟩
  choose C hC hC' using hBound
  let M := 1 + ∑ j ∈ Finset.range (q+1), C j
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j)
  refine ⟨M, hM, fun u hu J => ?_⟩
  have hjet (j : ℕ) (hj : j ≤ q) : ‖iteratedFDeriv ℝ j A u‖ ≤ M^j := by
    rcases j with _ | j
    · simpa only [norm_iteratedFDeriv_zero, pow_zero, A] using
        traceLift_norm_le (relative odd P u) (hsub hu).2
    · exact (hC' _ u hu).trans ((Finset.single_le_sum (fun j _ => hC j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hM (Nat.succ_ne_zero _))))
  have hrel := descended_derivative_bound hs (relative odd P)
    (fun i j _ hz => (relative_entry_contDiffAt hz.1 P i j).contDiffWithinAt)
    (fun _ hz => hz.2) (hsub hu) (zero_le_one.trans hM) J q hjet
  let left := ContinuousLinearMap.mul ℝ (Matrix (Weight (2*J)) (Weight (2*J)) ℂ) (descended J P)
  have hLeft : ‖left‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans (descended_norm_le P J)
  have he : (fun z => descended J (properFrame odd z)) =
      left ∘ (fun z => descended J (relative odd P z)) := funext (proper_spin_eq odd P J)
  rw [he]
  exact (left.norm_iteratedFDeriv_comp_left
    ((relative_spin_smooth c odd P J).contDiffAt (hs.mem_nhds (hsub hu))) (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hLeft).trans hrel)

private theorem compact_spin_jets {K : Set (Shell (count odd))}
    (hK : IsCompact K) (hsub : K ⊆ regularDomain c odd) (q : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ u ∈ K, ∀ J : ℕ,
      ‖iteratedFDeriv ℝ q (fun z => descended J (properFrame odd z)) u‖ ≤ ((2*J : ℕ)*M)^q := by
  have hBall (u : K) : ∃ ε > (0 : ℝ), Metric.ball u.val ε ⊆ chart c odd (properFrame odd u.val) :=
    Metric.mem_nhds_iff.mp ((chart_open c odd _).mem_nhds (own_chart (hsub u.2)))
  choose ε hε hε' using hBall
  let U (u : K) := Metric.ball u.val (ε u / 2)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun u hu => U ⟨u, hu⟩)
    (fun u hu => Metric.ball_mem_nhds _ (half_pos (hε ⟨u, hu⟩)))
  let V (u : K) := K ∩ Metric.closedBall u.val (ε u/2)
  have hV (u : K) : V u ⊆ chart c odd (properFrame odd u.val) := fun _ hz =>
    hε' u (Metric.closedBall_subset_ball (half_lt_self (hε u)) hz.2)
  choose M hM hJets using fun u : K =>
    compact_chart_jets (properFrame odd u.val) (hK.inter_right Metric.isClosed_closedBall) (hV u) q
  refine ⟨1 + ∑ u ∈ t, M u, le_add_of_nonneg_right
    (Finset.sum_nonneg fun u _ => zero_le_one.trans (hM u)), ?_⟩
  intro u hu J
  obtain ⟨z, hzt, hzu⟩ := mem_iUnion₂.mp (ht hu)
  refine (hJets z u ⟨hu, Metric.ball_subset_closedBall hzu⟩ J).trans
    (pow_le_pow_left₀ (by have := hM z; positivity) ?_ _)
  exact mul_le_mul_of_nonneg_left
    ((Finset.single_le_sum (fun i _ => zero_le_one.trans (hM i)) hzt).trans
      (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)

private def scaledCarrier (c : Constants) (odd : Bool) : Set (Shell (count odd)) :=
  scaledRegular c (count odd) ∩ {k | 1/12000 ≤ |orientation (fixedWeights odd) (shape k)|}

private theorem scaledCarrier_compact (c : Constants) (odd : Bool) :
    IsCompact (scaledCarrier c odd) := by
  have hn : 0 < count odd := by cases odd <;> decide
  have hf : ContinuousOn (fun k : Shell (count odd) => |orientation (fixedWeights odd) (shape k)|)
      (scaledRegular c (count odd)) := by
    intro k hk
    have hr := scaledRegular_regular hn hk
    exact ((orientation_smooth (fixedWeights_smooth odd)).contDiffAt.comp k
      (shape_contDiffAt hr.2.1 hr.2.2.1.ne')).continuousAt.abs.continuousWithinAt
  exact hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici (scaledRegular_compact c (count odd)) _

private theorem scaledCarrier_subset (c : Constants) (odd : Bool) :
    scaledCarrier c odd ⊆ regularDomain c odd := by
  have hn : 0 < count odd := by cases odd <;> decide
  intro k hk
  refine ⟨scaledRegular_regular hn hk.1, fun hn => ?_⟩
  have h := hk.2
  change (1/12000:ℝ) ≤ |orientation (fixedWeights odd) (shape k)| at h
  rw [hn, abs_zero] at h
  norm_num at h

variable {x : Realized c} {w : Field x} {f : Factors x} {W : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f W F} {m τ C : ℝ} {s : IdleLaw.Setting}

private theorem opening_regular (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m)
    {k : Shell (count odd)} (hk : k ∈ tsupport (envelope (τ := τ) P hp hd hm odd).envelope.fn) :
    k ∈ regularDomain c odd :=
  ⟨(envelope (τ := τ) P hp hd hm odd).envelope.regular hk,
    (envelope (τ := τ) P hp hd hm odd).envelope.oriented k hk⟩

theorem opening_spin_smoothAt (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m)
    {k : Shell (count odd)} (hk : k ∈ tsupport (envelope (τ := τ) P hp hd hm odd).envelope.fn)
    (J : ℕ) : ContDiffAt ℝ ∞ (fun u => descended J (properFrame odd u)) k := by
  let R := properFrame odd k
  have hs := (chart_open c odd R).mem_nhds (own_chart (opening_regular P hp hd hm hk))
  simp_rw [proper_spin_eq odd R J]
  exact contDiffAt_const.mul ((relative_spin_smooth c odd R J).contDiffAt hs)

theorem opening_spin_derivative_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {x : Realized c} {w : Field x} {f : Factors x} {W : ℝ} {F : Barrier}
      {B : QG.Canonical.BH.System w f W F} {m τ C : ℝ} {s : IdleLaw.Setting}
      (P : QG.Canonical.BH.IdleLaw.Opening B s) (hp : 7*P.ports.C < C)
      (hd : P.d.C < C) (hm : 0 < m) (J : ℕ)
      (k : Shell (count odd)), k ∈ tsupport (envelope (τ := τ) P hp hd hm odd).envelope.fn →
        ‖iteratedFDeriv ℝ q (fun z => descended J (properFrame odd z)) k‖ ≤
          K * ((J : ℝ)/P.d.partner)^q := by
  obtain ⟨M, hM, hjet⟩ := compact_spin_jets (scaledCarrier_compact c odd)
    (scaledCarrier_subset c odd) q
  let K := max 1 ((2*c.length*M)^q)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro x w f W F B m τ C s P hp hd hm J k hk
  let a := P.d.partner/c.length
  let u : Shell (count odd) := a⁻¹ • k
  have he := opening_price_pos P
  have ha : 0 < a := div_pos he (length_pos c)
  have hs : k ∈ tsupport (numerator c (cutCoefficient P.d.partner odd
      (width_pos (τ := τ) he hm (opening_constant_pos P hp) odd))) := by
    let D := openingCutData (τ := τ) P hp hd hm odd
    have hsub : tsupport (StoredPartnerHalfDensity.profile D).fn ⊆ tsupport (numerator c D.coefficient) :=
      closure_mono (fun _ hx hz => hx (StoredPartnerHalfDensity.profile_eq_zero D hz))
    exact hsub hk
  have hu : u ∈ scaledCarrier c odd := by
    refine ⟨support_scaledRegular c odd he _ (min_le_left _ _) hs, ?_⟩
    change (1/12000:ℝ) ≤ |orientation (fixedWeights odd) (shape (a⁻¹ • k))|
    rw [shape_smul (inv_pos.mpr ha)]
    exact ((envelope (τ := τ) P hp hd hm odd).scaled k hk).2.2
  have hku : a • u = k := by simp [u, smul_smul, mul_inv_cancel₀ ha.ne']
  have hscale := derivative_scale (g := fun z : Shell (count odd) => descended J (properFrame odd z))
    (fun ha z => congrArg (descended J) (properFrame_smul ha z)) ha q u
  rw [← hku, hscale,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _)]
  calc
    _ ≤ a⁻¹^q * ((2*J : ℕ)*M)^q := mul_le_mul_of_nonneg_left (hjet u hu J) (by positivity)
    _ = (2*c.length*M)^q * ((J : ℝ)/P.d.partner)^q := by
      rw [← mul_pow, ← mul_pow]
      push_cast
      dsimp [a]
      rw [inv_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QG.Scalar.Microscopic.StoredAngularSpinJets
