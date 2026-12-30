import QG.Canonical.RadialDelay
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSpatialTail
import QG.Scalar.Scattering.Delay.DelayFourierLp

/-! A joint position-space tail bound from Cartesian momentum derivatives,
on the canonical Fourier coordinates for the scalar Fock sector. -/

noncomputable section

open Filter MeasureTheory Set LineDeriv QG.ScalarModel
open scoped Classical ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Microscopic.StoredAngularFourierMoment

open QG.Canonical.RadialDelay (Position)
open private toShell toShell_preserving curry positionCoord momentumCoord sectors
  from QG.Canonical.RadialDelay
open private markerDerivative from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSpatialTail

private def chartMeasurable (n : ℕ) : Position n ≃ᵐ Shell n :=
  ((MeasurableEquiv.toLp 2 (Fin n × Axis → ℝ)).symm.trans (curry n)).trans
    (MeasurableEquiv.piCongrRight fun _ : Fin n => MeasurableEquiv.toLp 2 (Axis → ℝ))

private def chart (n : ℕ) : Position n ≃L[ℝ] Shell n :=
  (show Position n ≃ₗ[ℝ] Shell n from
    { toEquiv := (chartMeasurable n).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem integral_chart {n : ℕ} (g : Shell n → ℝ) :
    (∫ p : Position n, g (chart n p)) = ∫ k, g k :=
  (toShell_preserving n).integral_comp (chartMeasurable n).measurableEmbedding g

/-- Some physical leg in the canonical Fourier coordinates reaches the radius. -/
def exterior {n : ℕ} (R : ℝ) : Set (Position n) :=
  {p | ∃ i : Fin n, R ≤ ‖toShell p i‖}

theorem exterior_measurable {n : ℕ} (R : ℝ) : MeasurableSet (exterior (n := n) R) := by
  rw [show exterior (n := n) R = ⋃ i : Fin n, {p : Position n | R ≤ ‖chart n p i‖} by
    ext p
    simp only [exterior, mem_ofPred_eq, mem_iUnion]
    rfl]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (((continuous_apply i).comp (chart n).continuous).norm.measurable)

/-- The inverse Fourier integral in the same coordinates as the realized sector. -/
def positionWave {n : ℕ} (f : Shell n → ℂ) : Position n → ℂ :=
  𝓕⁻ (f ∘ toShell)

/-- The installed Fock coefficient in the canonical joint position coordinates. -/
abbrev positionRead {c : Constants} (x : Realized c) {n : ℕ} (σ : Spins n) :=
  positionCoord x σ

theorem positionRead_ae {c : Constants} (x : Realized c) {n : ℕ} (σ : Spins n)
    (v : x.H.E) {f : Shell n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hv : (fun k => x.F.wave n v k σ) =ᵐ[volume] f) :
    ⇑(positionRead x σ v) =ᵐ[volume] positionWave f := by
  let g : Position n → ℂ := f ∘ toShell
  have hs : ContDiff ℝ ∞ g := hf.comp (chart n).contDiff
  have hg : HasCompactSupport g := hc.comp_homeomorph (chart n).toHomeomorph
  let G := hg.toSchwartzMap hs
  have hGeq : (⇑G : Position n → ℂ) = g := rfl
  have h₂ : MemLp g 2 volume := hGeq ▸ G.memLp 2 volume
  have h₁ : Integrable g := hGeq ▸ G.integrable
  have hA : ⇑(momentumCoord x σ v) =ᵐ[volume] f := ((sectors x).coordinate_ae ⟨n, σ⟩ v).trans hv
  have hL : Lp.compMeasurePreserving toShell (toShell_preserving n) (momentumCoord x σ v) =
      h₂.toLp g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (momentumCoord x σ v) (toShell_preserving n),
      (toShell_preserving n).quasiMeasurePreserving.ae hA, h₂.coeFn_toLp] with p hp ha hval
    exact hp.trans (ha.trans hval.symm)
  change ((𝓕⁻ (Lp.compMeasurePreserving toShell (toShell_preserving n) (momentumCoord x σ v)) :
    Lp ℂ 2 (volume : Measure (Position n))) : Position n → ℂ) =ᵐ[volume] _
  rw [hL]
  exact QG.Scalar.Scattering.fourierInv_Lp_ae h₁ h₂

private theorem exterior_subset_coordinates {n : ℕ} {R : ℝ} (hR : 0 < R) :
    exterior (n := n) R ⊆ {p | ∃ i : Fin n × Axis, R/2 ≤ |p i|} := by
  intro p hp
  obtain ⟨i, hi⟩ := hp
  change ∃ a : Fin n × Axis, R/2 ≤ |p a|
  by_contra! hAll
  have hLeg : ‖toShell p i‖ ^ 2 ≤ 3 * (R/2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h (a : Axis) : (toShell p i a)^2 ≤ (R/2)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hAll (i,a)).le 2
    exact (Finset.sum_le_sum fun a _ => h a).trans_eq (by simp [Axis, nsmul_eq_mul])
  have hSq := pow_le_pow_left₀ hR.le hi 2
  nlinarith [sq_pos_of_pos hR]

private theorem direction_chart_bound {n : ℕ} (a : Fin n × Axis) :
    ‖chart n (EuclideanSpace.single a (1 : ℝ))‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases hi : i = a.1
  · subst i
    have he : chart n (EuclideanSpace.single a (1 : ℝ)) a.1 =
        EuclideanSpace.single a.2 (1 : ℝ) := by
      ext j
      change EuclideanSpace.single a (1 : ℝ) (a.1,j) = EuclideanSpace.single a.2 (1 : ℝ) j
      simp [Prod.ext_iff]
    rw [he]
    simp [EuclideanSpace.single, PiLp.norm_single]
  · have he : chart n (EuclideanSpace.single a (1 : ℝ)) i = 0 := by
      ext j
      change EuclideanSpace.single a (1 : ℝ) (i,j) = 0
      simp [Prod.ext_iff, hi]
    rw [he, norm_zero]
    exact zero_le_one

set_option maxHeartbeats 650000 in
/-- The squared joint tail beyond an arbitrary positive radius is paid
by the integrated squared Cartesian derivative, with every leg covered. -/
theorem jet_controls_exterior {n : ℕ} {f : Shell n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {R : ℝ} (hR : 0 < R) (q : ℕ) :
    R ^ (2*q) * (∫ p in exterior (n := n) R, ‖positionWave f p‖^2) ≤
      (3*n : ℝ) * ∫ k, ‖iteratedFDeriv ℝ q f k‖^2 := by
  let g := (hc.comp_homeomorph (chart n).toHomeomorph).toSchwartzMap
    (hf.comp (chart n).contDiff)
  let u (i : Fin n × Axis) : Position n := EuclideanSpace.single i 1
  let T : Set (Position n) := {p | ∃ i : Fin n × Axis, R/2 ≤ |p i|}
  have hG (s : 𝓢(Position n, ℂ)) : Integrable (fun p => ‖s p‖^2) :=
    (s.memLp 2).integrable_norm_pow (by norm_num)
  have hsub : (∫ p in exterior (n := n) R, ‖𝓕⁻ g p‖^2) ≤ ∫ p in T, ‖𝓕⁻ g p‖^2 :=
    setIntegral_mono_set (hG (𝓕⁻ g)).integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall (exterior_subset_coordinates hR))
  have hm := QG.Scalar.Laboratory.oneDateMarkerSpatialTail u g (half_pos hR) q
  have htail : (2 * Real.pi * (R/2)) ^ (2*q) * (∫ p in T, ‖𝓕⁻ g p‖^2) ≤
      ∑ i, ∫ p, ‖markerDerivative (u i) q g p‖^2 := by
    simpa only [u, T, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using hm
  have hDeriv (i : Fin n × Axis) (p : Position n) :
      ‖markerDerivative (u i) q g p‖ ≤ ‖iteratedFDeriv ℝ q f (chart n p)‖ := by
    rw [markerDerivative, ← iteratedLineDerivOp_const_eq_iter_lineDerivOp,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    change ‖iteratedFDeriv ℝ q (f ∘ (chart n).toContinuousLinearMap) p (fun _ => u i)‖ ≤ _
    rw [(chart n).toContinuousLinearMap.iteratedFDeriv_comp_right hf p (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine ((iteratedFDeriv ℝ q f (chart n p)).le_opNorm _).trans ?_
    simp only [ContinuousLinearEquiv.coe_coe, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (direction_chart_bound i))
  have hI : Integrable (fun k => ‖iteratedFDeriv ℝ q f k‖^2) := by
    have hC := (hf.of_le (by simp) : ContDiff ℝ q f).continuous_iteratedFDeriv'.norm.pow 2
    have hK := (hc.iteratedFDeriv (𝕜 := ℝ) q).comp_left (g := fun z => ‖z‖^2) (by simp)
    exact hC.integrable_of_hasCompactSupport hK
  have hEach (i : Fin n × Axis) :
      (∫ p, ‖markerDerivative (u i) q g p‖^2) ≤ ∫ k, ‖iteratedFDeriv ℝ q f k‖^2 := by
    rw [← integral_chart]
    exact integral_mono (hG _) ((toShell_preserving n).integrable_comp_of_integrable hI)
      (fun p => pow_le_pow_left₀ (norm_nonneg _) (hDeriv i p) 2)
  have hRadius : R ≤ 2 * Real.pi * (R/2) := by nlinarith [Real.pi_gt_three]
  have hPosition : ⇑(𝓕⁻ g : 𝓢(Position n, ℂ)) = positionWave f := by
    rw [SchwartzMap.fourierInv_coe]
    rfl
  rw [← hPosition]
  calc
    _ ≤ (2 * Real.pi * (R/2)) ^ (2*q) * (∫ p in T, ‖𝓕⁻ g p‖^2) :=
      mul_le_mul (pow_le_pow_left₀ hR.le hRadius _) hsub
        (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    _ ≤ _ := htail
    _ ≤ ∑ _i : Fin n × Axis, ∫ k, ‖iteratedFDeriv ℝ q f k‖^2 :=
      Finset.sum_le_sum fun i _ => hEach i
    _ = _ := by simp [Axis, Fintype.card_prod, nsmul_eq_mul, mul_comm]

end QG.Scalar.Microscopic.StoredAngularFourierMoment
