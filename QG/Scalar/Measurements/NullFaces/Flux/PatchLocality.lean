import QG.Scalar.Measurements.NullFaces.Flux.AngularPatch

/-! The polynomial square multiplier acts locally by the angular Laplacian. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology
open QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (Species ModeIndex Harmonics Disk supportedPotential angular faceSigma readScalar)

namespace QG.Scalar.Laboratory

/-- The ambient differential formula for minus the spherical Laplacian,
restricted to unit vectors when used on the face. -/
def angularLaplace (f : Function3) (y : Space3) : ℝ :=
  (∑ i : Axis, ∑ k : Axis, y i * y k * partialD (partialD f i) k y) -
    grad2 f y + 2 * ∑ i : Axis, y i * partialD f i y

private theorem patch_partial_congr {f g : Function3} {y : Space3}
    (h : f =ᶠ[𝓝 y] g) (i : Axis) :
    partialD f i =ᶠ[𝓝 y] partialD g i :=
  h.eventuallyEq_nhds.mono fun _ hp =>
    congrArg (fun T : Space3 →L[ℝ] ℝ => T (axis i)) (hp.fderiv_eq (𝕜 := ℝ))

private theorem angularLaplace_congr {f g : Function3} {y : Space3}
    (h : f =ᶠ[𝓝 y] g) :
    angularLaplace f =ᶠ[𝓝 y] angularLaplace g := by
  have h₁ : ∀ i : Axis, partialD f i =ᶠ[𝓝 y] partialD g i := patch_partial_congr h
  have h₂ (i k : Axis) : partialD (partialD f i) k =ᶠ[𝓝 y] partialD (partialD g i) k :=
    patch_partial_congr (h₁ i) k
  filter_upwards [Filter.eventually_all.mpr h₁,
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h₂ i))] with _ h₁' h₂'
  simp only [angularLaplace, grad2, h₁', h₂']

@[simp] private theorem angularLaplace_zero : angularLaplace 0 = 0 := by
  ext y
  simp [angularLaplace, grad2, partialD]

private theorem angularLaplace_iterate_eventually_zero {f : Function3} {y : Space3}
    (h : f =ᶠ[𝓝 y] 0) (k : ℕ) : (angularLaplace^[k]) f =ᶠ[𝓝 y] 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [Function.iterate_succ_apply', ← angularLaplace_zero]
      exact angularLaplace_congr ih

/-- Interpret a polynomial in the angular eigenvalue as a differential
operator on the angular argument at the fixed affine time. -/
def applyAngularPoly (P : Polynomial ℝ) (f : Function3) (y : Space3) : ℝ :=
  ∑ k ∈ P.support, P.coeff k * (angularLaplace^[k]) f y

/-- No polynomial angular multiplier extends the support of the angular slice. -/
theorem applyAngularPoly_zero_of_eventually_zero (P : Polynomial ℝ) {f : Function3} {y : Space3}
    (h : f =ᶠ[𝓝 y] 0) : applyAngularPoly P f y = 0 := by
  unfold applyAngularPoly
  apply Finset.sum_eq_zero
  intro k _
  rw [(angularLaplace_iterate_eventually_zero h k).eq_of_nhds, Pi.zero_apply, mul_zero]

private theorem patch_potential_eventually_zero {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (s : Species) {t : ℝ} {y : Space3}
    (hoff : (t,y) ∉ I ×ˢ O.region) :
    a s =ᶠ[𝓝 (t,y)] 0 := by
  have hn : (t,y) ∉ tsupport (a s) := fun h => hoff ((ha s).2.2 h)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with p hp
  by_contra hne
  exact hp (subset_closure (show p ∈ Function.support (a s) from hne))

theorem patch_potential_slices_zero {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (s : Species) {t : ℝ} {y : Space3}
    (hoff : (t,y) ∉ I ×ˢ O.region) :
    (fun v => a s (t,v)) =ᶠ[𝓝 y] 0 ∧
    (fun v => deriv (fun u => a s (u,v)) t) =ᶠ[𝓝 y] 0 := by
  have h := patch_potential_eventually_zero ha s hoff
  have hfix : Continuous (fun v : Space3 => (t,v)) := continuous_const.prodMk continuous_id
  refine ⟨h.comp_tendsto hfix.continuousAt, ?_⟩
  filter_upwards [hfix.continuousAt.tendsto.eventually h.eventuallyEq_nhds] with v hv
  have hmove : Continuous (fun u : ℝ => (u,v)) := continuous_id.prodMk continuous_const
  have hrad : (fun u => a s (u,v)) =ᶠ[𝓝 t] 0 := hv.comp_tendsto hmove.continuousAt
  change deriv (fun u => a s (u,v)) t = 0
  simpa [Pi.zero_def] using hrad.deriv_eq

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

/-- The local angular flux density for the exact squared multiplier. -/
def localAngularFlux (D : Diamond e b z) (a a' : Species → Function4)
    (s : Species) (t : ℝ) (y : Space3) : ℝ :=
  let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) t
  let P := angularSquarePoly D r s
  a s (t,y) * applyAngularPoly P (fun v => deriv (fun u => a' s (u,v)) t) y -
    deriv (fun u => a s (u,y)) t * applyAngularPoly P (fun v => a' s (t,v)) y

/-- The local density vanishes pointwise for disjoint screens. Both radial
slots preserve the support before applying the angular polynomial. -/
theorem localAngularFlux_eq_zero_of_disjoint (D : Diamond e b z)
    {I : Set ℝ} {O O' : Disk} {a a' : Species → Function4}
    (ha : supportedPotential I O a) (ha' : supportedPotential I O' a')
    (hdisj : Disjoint O.region O'.region) (s : Species) (t : ℝ) (y : Space3) :
    localAngularFlux D a a' s t y = 0 := by
  dsimp only [localAngularFlux]
  by_cases hy : y ∈ O.region
  · have hy' : y ∉ O'.region := fun hm => Set.disjoint_left.mp hdisj hy hm
    have h := patch_potential_slices_zero ha' s (t := t) (y := y) (fun h => hy' h.2)
    rw [applyAngularPoly_zero_of_eventually_zero _ h.2, applyAngularPoly_zero_of_eventually_zero _ h.1,
      mul_zero, mul_zero, sub_zero]
  · have h := patch_potential_slices_zero ha s (t := t) (y := y) (fun h => hy h.2)
    simp only [h.1.eq_of_nhds, h.2.eq_of_nhds, Pi.zero_apply, zero_mul, sub_zero]

/-- Harmonic expression for the local flux after the common multiplier
derivatives have cancelled. -/
def weightedPatchFlux (H : Harmonics) (D : Diamond e b z)
    (a a' : Species → Function4) (j : ModeIndex) (t : ℝ) : ℝ :=
  let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) t
  (angularSquarePoly D r j.type).eval (angular j) *
    (potentialMode H a j t * deriv (potentialMode H a' j) t -
      deriv (potentialMode H a j) t * potentialMode H a' j t)

/-- The exact remaining angular Parseval and summation identity uses the
canonical harmonics, the solid-angle measure, and the whole affine integral. -/
def AngularFluxParseval (H : Harmonics) (D : Diamond e b z)
    (a a' : Species → Function4) : Prop :=
  (∑' j, ∫ t in (0:ℝ)..D.B, weightedPatchFlux H D a a' j t) =
    ∫ t in (0:ℝ)..D.B, ∫ y : Angle,
      localAngularFlux D a a' .odd t y.val + localAngularFlux D a a' .polar t y.val +
        localAngularFlux D a a' .scalar t y.val ∂solid

private theorem patch_mode_zero_off_interval (H : Harmonics) {I : Set ℝ} {O : Disk}
    {a : Species → Function4} (ha : supportedPotential I O a) (j : ModeIndex)
    {t : ℝ} (ht : t ∉ I) : potentialMode H a j t = 0 := by
  unfold potentialMode readScalar
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun v => by
    have h := (patch_potential_slices_zero ha j.type
      (y := (v : Angle).val) (fun h => ht h.1)).1.eq_of_nhds
    change a j.type (t,v.val) = 0 at h
    change a j.type (t,v.val) * H.atMode j v.val = 0
    rw [h, zero_mul]

/-- The pointwise cancellation and the angular Parseval identity give the
smooth supported-potential orthogonality in the canonical flux. -/
theorem smooth_patch_flux_of_parseval (H : Harmonics) (D : Diamond e b z)
    {I : Set ℝ} {O O' : Disk} {a a' : Species → Function4}
    (ha : supportedPotential I O a) (ha' : supportedPotential I O' a')
    (hdisj : Disjoint O.region O'.region)
    (hDiff : ∀ j, ∀ t ∈ I,
      DifferentiableAt ℝ (potentialMode H a j) t ∧
      DifferentiableAt ℝ (potentialMode H a' j) t ∧ DifferentiableAt ℝ (angularMultiplier D j) t)
    (hParseval : AngularFluxParseval H D a a') :
    faceSigma D.B (angularRead H D a) (angularRead H D a') = 0 := by
  have he (j : ModeIndex) (t : ℝ) :
      angularRead H D a j t * deriv (angularRead H D a' j) t -
        deriv (angularRead H D a j) t * angularRead H D a' j t =
      weightedPatchFlux H D a a' j t := by
    by_cases ht : t ∈ I
    · obtain ⟨h₁, h₂, h₃⟩ := hDiff j t ht
      exact angularRead_flux_integrand H D a a' j t h₁ h₂ h₃
    · have h₁ := patch_mode_zero_off_interval H ha j ht
      have h₂ := patch_mode_zero_off_interval H ha' j ht
      rw [angularRead_eq_mul, angularRead_eq_mul]
      simp only [weightedPatchFlux, h₁, h₂, zero_mul, mul_zero, sub_zero]
  have hzero (t : ℝ) (s : Species) (y : Angle) :=
    localAngularFlux_eq_zero_of_disjoint D ha ha' hdisj s t y.val
  simpa only [faceSigma, he, hzero, add_zero, integral_zero, intervalIntegral.integral_zero, neg_zero]
    using congrArg Neg.neg hParseval

end QG.Scalar.Laboratory
