import QG.Scalar.Laboratory.Paths.PathOrthogonality

/-! The Weyl law and strong continuity of the physical four-slot displacement. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Laboratory.PathCCR
open QG.ScalarModel QG.ScalarModel.Paths QG.Boson QG.Approximation

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  (w : Field x) (R : Paths.Reset l r c)

private def pathLabel (a b : Paths.Slot → ℝ) : Label :=
  ∑ i, (a i • R.q i + b i • legLoad l r i)

private theorem pathLabel_add (a b u v : Paths.Slot → ℝ) :
    pathLabel R (a + u) (b + v) = pathLabel R a b + pathLabel R u v := by
  simp only [pathLabel, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_add_add_comm _ _ _ _

private def leftPair (z : Label) : Label →ₗ[ℝ] ℝ where
  toFun u := sigma u z
  map_add' u v := by
    simp only [sigma, Prod.fst_add, Prod.snd_add, flat_eq_inner, map_add, inner_add_left]
    ring
  map_smul' t u := QG.Recognition.sigmaScale t u z

private def rightPair (z : Label) : Label →ₗ[ℝ] ℝ := -leftPair z

private theorem leftPair_apply (z u : Label) : leftPair z u = sigma u z := rfl

private theorem rightPair_apply (z u : Label) : rightPair z u = sigma z u :=
  (QG.Recognition.sigmaSkew u z).symm

private theorem reset_pair_zero (i j : Paths.Slot) : sigma (R.q i) (R.q j) = 0 := by
  by_cases hij : i = j
  · subst j
    rw [sigma, QG.Recognition.flatSymm (R.q i).2, sub_self]
  · exact sigma_eq_zero_of_disjoint ⟨(R.plane i).1, (R.plane i).2.1⟩
      ⟨(R.plane j).1, (R.plane j).2.1⟩ (l.separate hij)

private theorem leg_pair_zero (i j : Paths.Slot) : sigma (legLoad l r i) (legLoad l r j) = 0 := by
  simp [legLoad, momentumPulse, sigma, flat]

private theorem reset_pair_leg (i j : Paths.Slot) :
    sigma (R.q i) (legLoad l r j) = if i = j then -c.hbar else 0 := by
  rw [QG.Recognition.sigmaSkew (legLoad l r j), PathOrthogonality.reset_leg_pair]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem pathLabel_pair_reset (a b : Paths.Slot → ℝ) (j : Paths.Slot) :
    sigma (pathLabel R a b) (R.q j) = b j * c.hbar := by
  change leftPair (R.q j) (pathLabel R a b) = _
  simp only [pathLabel, map_sum, map_add, map_smul, smul_eq_mul, leftPair_apply,
    reset_pair_zero, PathOrthogonality.reset_leg_pair, mul_zero, zero_add, mul_ite,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem pathLabel_pair_leg (a b : Paths.Slot → ℝ) (j : Paths.Slot) :
    sigma (pathLabel R a b) (legLoad l r j) = a j * (-c.hbar) := by
  change leftPair (legLoad l r j) (pathLabel R a b) = _
  simp only [pathLabel, map_sum, map_add, map_smul, smul_eq_mul, leftPair_apply,
    reset_pair_leg, leg_pair_zero, mul_zero, add_zero, mul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem pathLabel_pair (a b u v : Paths.Slot → ℝ) :
    sigma (pathLabel R a b) (pathLabel R u v) = c.hbar * ∑ i, (b i * u i - a i * v i) := by
  rw [← rightPair_apply]
  change rightPair (pathLabel R a b) (∑ i, (u i • R.q i + v i • legLoad l r i)) = _
  simp only [map_sum, map_add, map_smul, smul_eq_mul, rightPair_apply, pathLabel_pair_reset,
    pathLabel_pair_leg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem pathLabel_phase (a b u v : Paths.Slot → ℝ) :
    QG.phase c.hbar (sigma (pathLabel R a b) (pathLabel R u v)) =
      cis ((∑ i, (a i * v i - b i * u i)) / 2) := by
  have hsign : (∑ i, (b i * u i - a i * v i)) = -(∑ i, (a i * v i - b i * u i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm
  rw [pathLabel_pair, hsign, QG.phase, cis]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']

private def scaledAmplitude (L : ℝ) (z : Label) : Amp :=
  dilate L (amplitude c.hbar z)

private theorem scaledAmplitude_add (z u : Label) :
    scaledAmplitude (c := c) L (z + u) = scaledAmplitude (c := c) L z + scaledAmplitude (c := c) L u := by
  funext k i
  simp only [scaledAmplitude, amplitude_add_label, dilate, Pi.add_apply, mul_add]

private theorem scaledAmplitude_valid (hL : 0 < L) (z : Label) :
    Amplitude (scaledAmplitude (c := c) L z) :=
  dilate_valid hL (amplitude_valid c.quantum z)

/-- The actual physical displacement satisfies the phase in `Canonical.Paths.Stored.weyl`. -/
theorem displacement_weyl (hL : 0 < L) (a b u v : Paths.Slot → ℝ) :
    unitaryOp (displacement w R L a b) * unitaryOp (displacement w R L u v) =
      cis ((∑ i, (a i * v i - b i * u i)) / 2) •
        unitaryOp (displacement w R L (a + u) (b + v)) := by
  let z := pathLabel R a b
  let t := pathLabel R u v
  change unitaryOp (w.W (scaledAmplitude (c := c) L z)) *
      unitaryOp (w.W (scaledAmplitude (c := c) L t)) =
    _ • unitaryOp (w.W (scaledAmplitude (c := c) L (pathLabel R (a + u) (b + v))))
  have hphase : ordinaryPhase (scaledAmplitude (c := c) L z) (scaledAmplitude (c := c) L t) =
      cis ((∑ i, (a i * v i - b i * u i)) / 2) := by
    rw [ordinaryPhase, scaledAmplitude, scaledAmplitude, dilate_pair hL, ← ordinaryPhase,
      phase_label c.quantum]
    exact pathLabel_phase R a b u v
  rw [pathLabel_add, scaledAmplitude_add, ← hphase]
  exact ContinuousLinearMap.ext (fixed_mark_weyl w (scaledAmplitude_valid hL z)
    (scaledAmplitude_valid hL t))

/-- The displacement is unchanged when any slots with two zero coefficients are omitted. -/
theorem displacement_eq_sum_of_zero_off (s : Finset Paths.Slot) (a b : Paths.Slot → ℝ)
    (h : ∀ i ∉ s, a i = 0 ∧ b i = 0) :
    displacement w R L a b =
      w.W (dilate L (amplitude c.hbar (∑ i ∈ s, (a i • R.q i + b i • legLoad l r i)))) := by
  unfold displacement
  congr 3
  symm
  apply Finset.sum_subset (Finset.subset_univ s)
  intro i _ hi
  simp [(h i hi).1, (h i hi).2]

/-- The physical displacement at the origin is the identity, for every scale. -/
theorem displacement_zero : unitaryOp (displacement w R L 0 0) = 1 := by
  rw [displacement_eq_sum_of_zero_off w R ∅ 0 0 (by simp), Finset.sum_empty]
  have hd : dilate L (amplitude c.hbar 0) = amplitude c.hbar 0 := by
    funext k i
    simp [amplitude_zero_label, dilate]
  rw [hd, w.extend]
  exact ContinuousLinearMap.ext x.C.zeroLabel

private theorem pathLabel_continuous :
    Continuous (fun z : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) => pathLabel R z.1 z.2) := by
  unfold pathLabel
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_fst).smul continuous_const).add
      (((continuous_apply i).comp continuous_snd).smul continuous_const)

private theorem scaledAmplitude_norm_sub (hL : 0 < L) (z u : Label) :
    normAmp (scaledAmplitude (c := c) L z - scaledAmplitude (c := c) L u) =
      normAmp (amplitude c.hbar (z - u)) := by
  have he : scaledAmplitude (c := c) L z - scaledAmplitude (c := c) L u =
      scaledAmplitude (c := c) L (z - u) := by
    funext k i
    simp only [scaledAmplitude, amplitude_sub_label, dilate, Pi.sub_apply, mul_sub]
  rw [he, normAmp, scaledAmplitude, dilate_pair hL]
  rfl

/-- Strong operator continuity in all eight physical displacement coefficients. -/
theorem displacement_regular (hL : 0 < L) (y : x.H.E) :
    Continuous (fun z : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) =>
      displacement w R L z.1 z.2 y) := by
  apply continuous_iff_seqContinuous.mpr
  intro p z hp
  let f (p : (Paths.Slot → ℝ) × (Paths.Slot → ℝ)) :=
    scaledAmplitude (c := c) L (pathLabel R p.1 p.2)
  have hf (p : (Paths.Slot → ℝ) × (Paths.Slot → ℝ)) : Amplitude (f p) :=
    scaledAmplitude_valid hL (pathLabel R p.1 p.2)
  change Tendsto (fun n => w.W (f (p n)) y) atTop (𝓝 (w.W (f z) y))
  refine w.strong _ _ ⟨hf z, Eventually.of_forall (fun n => hf (p n)), ?_⟩ y
  simp only [f, scaledAmplitude_norm_sub hL]
  have hnorm : Continuous (fun u : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) =>
      normAmp (amplitude c.hbar (pathLabel R u.1 u.2 - pathLabel R z.1 z.2))) :=
    (amplitude_continuous c.quantum).comp ((pathLabel_continuous R).sub continuous_const)
  simpa only [Function.comp_def, sub_self, amplitude_zero_label, normAmp_zero] using
    (hnorm.tendsto z).comp hp

end QG.Scalar.Laboratory.PathCCR
