import QG.Scalar.Measurements.Area.Parameter
import QG.Scalar.Measurements.Area.Enclosures.RoughCost
import QG.Cutoffs.Trial

/-! Finite entropy price at every physical scale, via the transported column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Canonical.Null Boson Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement Physical

open private areaColumnTrial_le_one from QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
open private areaTrial_bddAbove from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativePrimalClosure
open private markPull_adjoint from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkFrame
open private generated_mem_adjoint from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {K : Hilbert} {M : Algebra K} {v o : K.E} {σ ω : State K}

theorem costDensity_small (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    (hσ : ∀ A, σ.read A = ev v A) (hω : ∀ A, ω.read A = ev o A) (a : ℝ) :
    (∫⁻ s in Ioc (0 : ℝ) a, costDensity (generated M) σ ω s) ≤ ENNReal.ofReal a := by
  calc
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) a, (1 : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      have hp := hs.1
      refine (costDensity_le_of_trial hv ho hσ hω hp
        (fun X _ => areaColumnTrial_le_one hp.le v o hv X)).trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [show (1 - (1+s)⁻¹)/s = (1+s)⁻¹ by field_simp; ring]
      exact (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hp)).le
    _ = _ := by rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]

private theorem trial_pull (U : Unitary K K) (s : ℝ) (v o : K.E) (X : Op K) :
    areaColumnTrial s (U.symm v) (U.symm v) (U.symm o) (pullOp U X) =
      areaColumnTrial s v v o X := by
  rw [areaColumnTrial, ← markPull_adjoint, areaColumnTrial]
  have hp (A : Op K) (y : K.E) : pullOp U A (U.symm y) = U.symm (A y) := by
    change U.symm (A (U (U.symm y))) = _
    rw [U.apply_symm_apply]
  rw [hp, hp, U.symm.inner_map_map, U.symm.norm_map, U.symm.norm_map]

/-- The same reciprocal coordinate works for both the fixed-scale rough
cost and the moving upper end of the admitted-letter window. -/
theorem costDensity_tail (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    (hσ : ∀ A, σ.read A = ev v A) (hω : ∀ A, ω.read A = ev o A)
    (U : Unitary K K) {R : ℝ} (hR : 0 < R) :
    let N := pullOp U '' generated M
    (∫⁻ s in Ioi R, costDensity (generated M) σ ω s) ≤
      ∫⁻ u in Ioc (0 : ℝ) R⁻¹, ENNReal.ofReal
        (u⁻¹ * areaPrimalColumn N u⁻¹ (U.symm v) (U.symm v) (U.symm o)) := by
  intro N
  have him : (fun u : ℝ => u⁻¹) '' Ioo 0 R⁻¹ = Ioi R := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using (inv_lt_inv₀ (inv_pos.mpr hR) hu.1).2 hu.2
    · intro hs
      have hs' : R < s := hs
      have hp := hR.trans hs'
      exact ⟨s⁻¹, ⟨inv_pos.mpr hp, (inv_lt_inv₀ hp hR).2 hs'⟩, inv_inv _⟩
  have hd (u : ℝ) (hu : u ∈ Ioo 0 R⁻¹) :
      HasDerivAt (fun t : ℝ => t⁻¹) (-(u⁻¹^2)) u := by
    refine ((hasDerivAt_id' u).inv hu.1.ne').congr_deriv ?_
    simp [div_eq_mul_inv]
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun u hu => (hd u hu).hasDerivWithinAt) inv_injective.injOn]
  refine le_trans ?_ (lintegral_mono_set Ioo_subset_Ioc_self)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
  have hs : 0 < u⁻¹ := inv_pos.mpr hu.1
  let B := areaPrimalColumn N u⁻¹ (U.symm v) (U.symm v) (U.symm o)
  have hB (X : Op K) (hX : X ∈ generated M) : areaColumnTrial u⁻¹ v v o X ≤ B := by
    rw [← trial_pull U]
    apply le_csSup (areaTrial_bddAbove N hs.le _ _ _)
    exact ⟨_, ⟨_, generated_mem_adjoint hX, markPull_adjoint U X⟩, rfl⟩
  refine le_trans (mul_le_mul_of_nonneg_left (costDensity_le_of_trial hv ho hσ hω hs hB)
    bot_le) ?_
  rw [abs_neg, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = u⁻¹ * (B - (1 + u⁻¹)⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self B (by positivity)) hs.le

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H H' : Harmonics} {I I' : Band}

theorem intervalTransport_vacuum (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
    {factors : Factors x} (hAssigned : Assigned x factors) {L : ℝ} (hL : 0 < L) :
    (intervalTransport x L).symm x.o = x.F.o := by
  apply (intervalTransport x L).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hF := fock_eq a T b hBoundary
  have hVac : x.J x.F.o = x.o := by
    rw [← show x.o = x.F.o from x.Q.vacuum]
    exact fieldMap_preserves_vacuum hAssigned
  change x.o = x.J (x.F.scaling L x.F.o)
  rw [hF] at hVac ⊢
  change x.o = x.J (T.scaling L T.vac)
  rw [T.scaling_vac hL]
  exact hVac.symm

theorem intervalCost_finite_of_enclosure (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
    {factors : Factors x} (hAssigned : Assigned x factors) (S : Set Species)
    (hOrd : ∀ R ≥ (1 : ℝ), ∀ Z, chosen S Z → smoothList Z I.range →
      unitaryOp (x.F.D (B.test Z)) ∈
        generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)))
    {Y : Profile} (hY : chosen S Y) (hs : smoothList Y I.range)
    {L : ℝ} (hL : 0 < L) {σ ω : State x.H} (hσ : displaced w B L Y σ)
    (hω : ∀ A, ω.read A = ev x.o A) :
    intervalCost (intervalAlgebra w B S L) σ ω < ⊤ := by
  let v := intervalRead w B L Y x.o
  have ho : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hv : ‖v‖ = 1 := ((w.W (dilate L (B.test Y))).norm_map _).trans ho
  let R := max 1 (L * shearRadius a)
  have hR : 1 ≤ R := le_max_left _ _
  have hT := interval_roughCost_finite w B B' t a T b hBoundary hAssigned hL hR
    (le_max_right _ _) S (hOrd _ hR) hY hs
  rw [intervalCost_resolvent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact (costDensity_small hv ho hσ hω 1).trans_lt ENNReal.ofReal_lt_top
  · refine (costDensity_tail hv ho hσ hω (intervalTransport x L) zero_lt_one).trans_lt ?_
    rw [inv_one, intervalTransport_vacuum a T b hBoundary hAssigned hL]
    exact hT

end QG.Scalar.Measurements.Area
