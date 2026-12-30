import QG.Scalar.Laboratory.Paths.PathChannels
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Approximation.Symbols.Flat

/-! Exact orthogonality of the perturbed loads on the reached reset blank. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.PathOrthogonality
open QG.ScalarModel QG.ScalarModel.Paths QG.Boson QG.Recognition QG.Approximation

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L}

private def pairing (u : Label) : Label →L[ℝ] ℝ where
  toFun z := sigma z u
  map_add' z v := by
    simp only [sigma, Prod.fst_add, Prod.snd_add, flat_eq_inner, map_add, inner_add_left]
    ring
  map_smul' b z := by
    simp only [RingHom.id_apply, sigmaScale, smul_eq_mul]
  cont := by
    simp only [sigma, flat_eq_inner]
    fun_prop

private theorem pairing_apply (u z : Label) : pairing u z = sigma z u := rfl

private theorem leg_support (i : Paths.Slot) : pairSupport (tsupport (l.f i)) (legLoad l r i) := by
  constructor
  · simp [legLoad, momentumPulse, SliceSupport]
  · refine ⟨?_, fun a b => ?_⟩
    · change tsupport (r • (l.f i : Space3 → ℝ)) ⊆ tsupport (l.f i)
      exact tsupport_smul_subset_right (fun _ : Space3 => r) _
    · simp [legLoad, momentumPulse]

/-- The support and normalization in any certified reset give the
four diagonal leg-generator pairings. -/
theorem reset_leg_pair (R : Paths.Reset l r c) (i j : Paths.Slot) :
    sigma (legLoad l r i) (R.q j) = if i = j then c.hbar else 0 := by
  by_cases hij : i = j
  · subst j
    exact (R.plane i).2.2.trans (ite_eq_left rfl).symm
  · exact (sigma_eq_zero_of_disjoint (leg_support i) ⟨(R.plane j).1, (R.plane j).2.1⟩
      (l.separate hij)).trans (ite_eq_right hij).symm

/-- The translation coordinate of a momentum displacement in one reset plane. -/
def translation (R : Paths.Reset l r c) (z : Label) (k : Paths.Slot) : ℝ :=
  sigma z (R.q k) / c.hbar

private def plane (R : Paths.Reset l r c) (a b : Paths.Slot → ℝ) : Label :=
  ∑ i, (a i • R.q i + b i • legLoad l r i)

/-- The component of a momentum displacement commuting with all reset planes. -/
def residual (R : Paths.Reset l r c) (z : Label) : Label :=
  z - plane R 0 (translation R z)

private theorem leg_fst (i : Paths.Slot) : (legLoad l r i).1 = 0 := by
  simp [legLoad, momentumPulse]

private theorem plane_fst_zero (b : Paths.Slot → ℝ) : (plane R 0 b).1 = 0 := by
  simp [plane, Prod.fst_sum, leg_fst]

private theorem momentum_pair_zero {z u : Label} (hz : z.1 = 0) (hu : u.1 = 0) :
    sigma z u = 0 := by
  rw [sigma, hz, hu, flatSymm 0 u.2, flatZero, flatZero, sub_self]

private theorem residual_fst {z : Label} (hz : z.1 = 0) : (residual R z).1 = 0 := by
  simp [residual, hz, plane_fst_zero]

private theorem plane_pair_q (b : Paths.Slot → ℝ) (k : Paths.Slot) :
    sigma (plane R 0 b) (R.q k) = b k * c.hbar := by
  change pairing (R.q k) (plane R 0 b) = _
  simp only [plane, Pi.zero_apply, zero_smul, zero_add, map_sum, map_smul, smul_eq_mul,
    pairing_apply, reset_leg_pair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

private theorem residual_pair_q (z : Label) (k : Paths.Slot) :
    sigma (residual R z) (R.q k) = 0 := by
  change pairing (R.q k) (z - plane R 0 (translation R z)) = 0
  rw [map_sub, pairing_apply, pairing_apply, plane_pair_q, translation,
    div_mul_cancel₀ _ c.quantum.ne', sub_self]

private theorem residual_pair_plane {z : Label} (hz : z.1 = 0) (a b : Paths.Slot → ℝ) :
    sigma (residual R z) (plane R a b) = 0 := by
  rw [sigmaSkew (plane R a b)]
  change -pairing (residual R z) (plane R a b) = 0
  simp only [plane, map_sum, map_add, map_smul, smul_eq_mul, pairing_apply]
  have h (k : Paths.Slot) : sigma (R.q k) (residual R z) = 0 := by
    rw [sigmaSkew (residual R z), residual_pair_q, neg_zero]
  simp [h, momentum_pair_zero (leg_fst _) (residual_fst hz)]

private def scaledW (w : Field x) (L : ℝ) (z : Label) : Op x.H :=
  unitaryOp (w.W (dilate L (amplitude c.hbar z)))

private theorem scaledW_phase (hL : 0 < L) (u v : Label) :
    ordinaryPhase (dilate L (amplitude c.hbar u)) (dilate L (amplitude c.hbar v)) =
      QG.phase c.hbar (sigma u v) := by
  rw [ordinaryPhase, dilate_pair hL, ← ordinaryPhase, phase_label c.quantum]

private theorem scaledW_mul (hL : 0 < L) (u v : Label) :
    scaledW w L u * scaledW w L v = QG.phase c.hbar (sigma u v) • scaledW w L (u + v) := by
  have hadd : dilate L (amplitude c.hbar (u + v)) =
      dilate L (amplitude c.hbar u) + dilate L (amplitude c.hbar v) := by
    funext k i
    simp only [amplitude_add_label, dilate, Pi.add_apply, mul_add]
  unfold scaledW
  rw [hadd, ← scaledW_phase hL]
  apply ContinuousLinearMap.ext
  exact fixed_mark_weyl w
    (dilate_valid hL (amplitude_valid c.quantum u))
    (dilate_valid hL (amplitude_valid c.quantum v))

private theorem phase_zero (hbar : ℝ) : QG.phase hbar 0 = 1 := by simp [QG.phase]

private theorem scaledW_zero : scaledW w L 0 = 1 := by
  have hd : dilate L (amplitude c.hbar 0) = amplitude c.hbar 0 := by
    funext k i
    simp [amplitude_zero_label, dilate]
  unfold scaledW
  rw [hd, w.extend]
  apply ContinuousLinearMap.ext
  exact x.C.zeroLabel

private theorem scaledW_adjoint (hL : 0 < L) (z : Label) :
    (scaledW w L z).adjoint = scaledW w L (-z) := by
  have hp : sigma z (-z) = 0 := by
    rw [sigmaSkew (-z) z, ← neg_one_smul ℝ z, sigmaScale]
    simp [sigma, flatSymm z.2 z.1]
  have he : scaledW w L z * scaledW w L (-z) = 1 := by
    rw [scaledW_mul hL, hp, phase_zero, one_smul, add_neg_cancel, scaledW_zero]
  let U := w.W (dilate L (amplitude c.hbar z))
  change (unitaryOp U).adjoint = _
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro v
  apply U.injective
  change U (U.symm v) = (scaledW w L z * scaledW w L (-z)) v
  rw [U.apply_symm_apply, he, one_apply_eq_self]

private theorem residual_commutes (hL : 0 < L) {z : Label} (hz : z.1 = 0)
    (a b : Paths.Slot → ℝ) : Commute (scaledW w L (residual R z))
      (unitaryOp (displacement w R L a b)) := by
  change Commute (scaledW w L (residual R z)) (scaledW w L (plane R a b))
  apply fixed_mark_commute w
    (dilate_valid hL (amplitude_valid c.quantum _))
    (dilate_valid hL (amplitude_valid c.quantum _))
  rw [dilate_pair hL]
  have he := amplitude_sigma c.quantum (residual R z) (plane R a b)
  rw [residual_pair_plane hz] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero two_ne_zero c.quantum.ne')

private theorem old_zero (s : Canonical.Paths.Stored w R L) : unitaryOp (s.old 0 0) = 1 := by
  have h := s.weyl 0 0 0 0
  simp [cis] at h
  apply ContinuousLinearMap.ext
  intro v
  apply (s.old 0 0).injective
  exact DFunLike.congr_fun h v

/-- A translation of at least two in one slot makes the fresh characteristic
exactly zero, irrespective of the phase coordinates. -/
theorem resetValue_zero_of_separated (R : Paths.Reset l r c) (a b : Paths.Slot → ℝ)
    {k : Paths.Slot} (hk : 2 ≤ |b k|) : resetValue R a b = 0 := by
  unfold resetValue
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : R.packet k y = 0
  · simp [hy]
  by_cases hy' : R.packet k (y - b k) = 0
  · simp [hy']
  have hs : y ∈ Set.Ioo (-1 : ℝ) 1 := (R.fresh k).2.1 (subset_tsupport _ hy)
  have ht : y - b k ∈ Set.Ioo (-1 : ℝ) 1 := (R.fresh k).2.1 (subset_tsupport _ hy')
  have hb : |b k| < 2 := abs_lt.mpr
    ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  exact False.elim (hk.not_gt hb)

/-- The field marginal of the reached blank factors a momentum characteristic
into the fresh packet product and the vacuum reading on the commuting part. -/
theorem read_scaled_momentum (s : Canonical.Paths.Stored w R L) (hL : 0 < L)
    {z : Label} (hz : z.1 = 0) :
    s.blank.read (s.J.left.pull (unitaryOp (w.W (dilate L (amplitude c.hbar z))))) =
      resetValue R 0 (translation R z) *
        ev x.o (unitaryOp (w.W (dilate L (amplitude c.hbar (residual R z))))) := by
  let b := translation R z
  let C := scaledW w L (residual R z)
  have hs := s.swap 0 b 0 0 C (residual_commutes hL hz)
  have hu : unitaryOp (displacement w R L 0 0) = 1 := by
    change scaledW w L (plane R 0 0) = _
    rw [show plane R 0 0 = 0 by simp [plane], scaledW_zero]
  rw [old_zero s, s.J.right.total, mul_one, hu, one_mul] at hs
  have hw : unitaryOp (displacement w R L 0 b) * C = scaledW w L z := by
    change scaledW w L (plane R 0 b) * scaledW w L (residual R z) = _
    rw [scaledW_mul hL, sigmaSkew (residual R z), residual_pair_plane hz, neg_zero, phase_zero,
      one_smul, show plane R 0 b + residual R z = z by dsimp [b, residual]; abel]
  rwa [hw] at hs

/-- On the reached blank, the momentum displacement has zero reading when
one of its exact reset translations exceeds the packet overlap. -/
private theorem blank_zero_of_separated (s : Canonical.Paths.Stored w R L) (hL : 0 < L)
    {z : Label} (hz : z.1 = 0) {k : Paths.Slot} (hsep : 2 ≤ |translation R z k|) :
    s.blank.read (s.J.left.pull (scaledW w L z)) = 0 := by
  rw [scaledW, read_scaled_momentum s hL hz, resetValue_zero_of_separated R 0 _ hsep, zero_mul]

/-- The perturbation adds to the noiseless load with zero Weyl phase, since
both labels have zero configuration component. -/
theorem load_eq_noiseless_mul (w : Field x) (hL : 0 < L) (h : Path → Test) (i : Path) :
    unitaryOp (load w l r L h i) = unitaryOp (load w l r L 0 i) *
      unitaryOp (w.W (dilate L (amplitude c.hbar (momentumPulse (h i))))) := by
  change scaledW w L (L • jointLoad l r i + momentumPulse (h i)) =
    scaledW w L (L • jointLoad l r i + momentumPulse 0) * scaledW w L (momentumPulse (h i))
  rw [show momentumPulse 0 = (0 : Label) from rfl, add_zero, scaledW_mul hL,
    momentum_pair_zero (by simp [jointLoad, momentumPulse]) (by simp [momentumPulse]),
    phase_zero, one_smul]

private theorem joint_pair (R : Paths.Reset l r c) (i : Path) (k : Paths.Slot) :
    sigma (jointLoad l r i) (R.q k) =
      (if (false, i.1) = k then c.hbar else 0) + (if (true, i.2) = k then c.hbar else 0) := by
  have hlegs : jointLoad l r i = legLoad l r (false, i.1) + legLoad l r (true, i.2) := by
    simp [jointLoad, legLoad, momentumPulse, smul_add]
  change pairing (R.q k) (jointLoad l r i) = _
  rw [hlegs, map_add, pairing_apply, pairing_apply, reset_leg_pair, reset_leg_pair]

private theorem distinguishing_slot (R : Paths.Reset l r c) {i j : Path} (hij : i ≠ j) :
    ∃ k : Paths.Slot, sigma (jointLoad l r i) (R.q k) = c.hbar ∧
      sigma (jointLoad l r j) (R.q k) = 0 := by
  by_cases h : i.1 = j.1
  · have h' : j.2 ≠ i.2 := fun e => hij (Prod.ext h e.symm)
    exact ⟨(true, i.2), by simp [joint_pair], by simp [joint_pair, h']⟩
  · exact ⟨(false, i.1), by simp [joint_pair], by simp [joint_pair, Ne.symm h]⟩

/-- Distinct loads are exactly orthogonal on any reached reset blank once
the two error translations in each slot have magnitude below one. -/
theorem load_orthogonal (s : Canonical.Paths.Stored w R L) {h : Path → Test} (hL : 8 < L)
    (herr : ∀ i k, |translation R (momentumPulse (h i)) k| < 1)
    {i j : Path} (hij : i ≠ j) :
    s.blank.read (s.J.left.pull ((unitaryOp (load w l r L h i)).adjoint *
      unitaryOp (load w l r L h j))) = 0 := by
  let z (p : Path) := L • jointLoad l r p + momentumPulse (h p)
  obtain ⟨k, hi, hj⟩ := distinguishing_slot R hij
  have ht : translation R (-z i + z j) k =
      -L + translation R (momentumPulse (h j)) k - translation R (momentumPulse (h i)) k := by
    change pairing (R.q k) (-(L • jointLoad l r i + momentumPulse (h i)) +
      (L • jointLoad l r j + momentumPulse (h j))) / c.hbar = _
    simp only [map_add, map_neg, map_smul, smul_eq_mul, pairing_apply, hi, hj, mul_zero,
      zero_add, translation]
    field_simp [c.quantum.ne']
    ring
  have hsep : 2 ≤ |translation R (-z i + z j) k| := by
    have hneg : translation R (-z i + z j) k ≤ -2 := by
      rw [ht]
      linarith [(abs_lt.mp (herr i k)).1, (abs_lt.mp (herr j k)).2]
    exact (by linarith : 2 ≤ -translation R (-z i + z j) k).trans (neg_le_abs _)
  have hz : (-z i + z j).1 = 0 := by
    simp [z, jointLoad, momentumPulse]
  have hpos : 0 < L := by linarith
  change s.blank.read (s.J.left.pull ((scaledW w L (z i)).adjoint * scaledW w L (z j))) = 0
  rw [scaledW_adjoint hpos, scaledW_mul hpos, map_smul, readScale,
    blank_zero_of_separated s hpos hz hsep, mul_zero]

/-- Momentum perturbations vary continuously in each reset coordinate. -/
theorem continuous_translation (R : Paths.Reset l r c) (k : Paths.Slot) :
    Continuous (fun p : Test => translation R (momentumPulse p) k) := by
  change Continuous (fun p : Test => pairing (R.q k) (momentumPulse p) / c.hbar)
  unfold momentumPulse
  fun_prop

@[simp] theorem translation_zero (R : Paths.Reset l r c) (k : Paths.Slot) :
    translation R 0 k = 0 := by
  change pairing (R.q k) 0 / c.hbar = 0
  rw [map_zero, zero_div]

@[simp] theorem residual_zero (R : Paths.Reset l r c) : residual R 0 = 0 := by
  simp [residual, plane]

/-- The commuting remainder of a scalar momentum label varies continuously. -/
theorem continuous_residual (R : Paths.Reset l r c) :
    Continuous (fun p : Test => residual R (momentumPulse p)) := by
  unfold residual plane
  refine (show Continuous momentumPulse from by unfold momentumPulse; fun_prop).sub ?_
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.add ((continuous_translation R k).smul continuous_const)

/-- For each fixed reset, one eventual tail works for every pair of distinct
paths and every stored witness at that index. -/
theorem eventually_load_orthogonal (w : Field x) (R : Paths.Reset l r c)
    {L : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ} (he : Paths.ErrorClass L h b) :
    ∀ᶠ n in atTop, ∀ (s : Canonical.Paths.Stored w R (L n)) (i j : Path), i ≠ j →
      s.blank.read (s.J.left.pull ((unitaryOp (load w l r (L n) (h n) i)).adjoint *
        unitaryOp (load w l r (L n) (h n) j))) = 0 := by
  have herr : ∀ᶠ n in atTop, ∀ i k, |translation R (momentumPulse (h n i)) k| < 1 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    have hlim : Tendsto (fun n => translation R (momentumPulse (h n i)) k) atTop (𝓝 0) := by
      have hzero : translation R (momentumPulse 0) k = 0 := translation_zero R k
      rw [← hzero]
      exact ((continuous_translation R k).tendsto 0).comp (he.2.2.2 i)
    exact (tendsto_order.mp (continuous_abs.continuousAt.tendsto.comp hlim)).2 1 (by simp)
  filter_upwards [he.1.eventually_gt_atTop 8, herr] with n hn hsmall s i j hij
  exact load_orthogonal s hn hsmall hij

/-- On the same eventual tail, every signed wait has an exactly normalized
all-outcome Gram on each stored blank. -/
theorem eventually_normalized (w : Field x) (R : Paths.Reset l r c)
    {L : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ} (he : Paths.ErrorClass L h b) :
    ∀ᶠ n in atTop, ∀ (s : Canonical.Paths.Stored w R (L n)) (wait : ℝ),
      PathChannels.Normalized s (h n) wait :=
  (eventually_load_orthogonal w R he).mono fun n hn s wait =>
    (PathChannels.normalized_iff_load_orthogonal s (h n) wait).mpr (hn s)

end QG.Scalar.Laboratory.PathOrthogonality
