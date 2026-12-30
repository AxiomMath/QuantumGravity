import QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPressure
import QG.Scalar.BlackHoles.Binding.Pressure.PressureThreshold
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Positive label integration and localization for the reached auxiliary pressure test. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexOrder InnerProductSpace ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReachedInverse

namespace QG.Scalar.Binding.ReachedAuxiliaryBounds

private theorem lp_norm_sq_integral {X V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] (g : Lp V 2 μ) :
    ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ := by
  have hnorm : ‖g‖ = Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂μ) := by
    change lpNorm (⇑g) 2 μ = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable g)]
    norm_num [Real.sqrt_eq_rpow, Real.rpow_two]
  rw [hnorm, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem lp_integrable_norm_sq {X V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] (g : Lp V 2 μ) : Integrable (fun z => ‖g z‖ ^ 2) μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp g).integrable_norm_rpow (by norm_num) (by norm_num)

private theorem density_effect_eq_tsum {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ρ : Density E) (K : E →L[ℂ] F) :
    (ρ.read (K.adjoint.comp K)).re = ∑' n, ‖K (ρ.vec n)‖ ^ 2 := by
  rw [density_effect_norm_sq]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, referenceOp_apply, densityReference] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (referenceOp K ℕ (densityReference ρ))

section Reached

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {R ε : ℝ} {i l : Bool} {S : OnInputs a}
  {I : QG.Canonical.BH.IdleLaw.Inverse B a i l R ε}

private abbrev Positive := Lp x.H.E 2 (sectionMeasure a R)

/-- The positive L² component of the actual auxiliary analysis. -/
def positive (A : Applied S I) : x.H.E →L[ℂ] Positive (a := a) (R := R) :=
  A.read.comp (ReachedPressure.auxiliary I)

theorem positive_norm_sq (A : Applied S I) (v : x.H.E) :
    ‖positive A v‖ ^ 2 = ‖ReachedPressure.auxiliary I v‖ ^ 2 :=
  (A.successNorm (I.U v)).symm

theorem positive_norm_le (A : Applied S I) : ‖positive A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have he : ‖positive A v‖ = ‖ReachedPressure.auxiliary I v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (positive_norm_sq A v)
  rw [he]
  simpa only [one_mul] using
    ((ReachedPressure.auxiliary I).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (ReachedPressure.auxiliary_norm I) (norm_nonneg v))

/-- The successful coefficient on the physical label section. -/
def successfulCoefficient (v : x.H.E) (p : QG.Canonical.ReleasedColumn.ReleaseIndex) : x.H.E :=
  let label := labelAt (Body.mark l * R^3) p
  if label.2.2.2.2.2.1 then
    fibreTest a label I.event (classified a true true (coefficient a R false (x.J v) p))
  else 0

/-- The auxiliary analysis tests the physical vacancy and labels on the full
positive coefficient at the mark. -/
theorem positive_read (A : Applied S I) (v : x.H.E) :
    positive A v =ᵐ[sectionMeasure a R] successfulCoefficient (I := I) v := by
  filter_upwards [A.successRead (I.U v), A.completeRead v] with p hp hv
  change A.read (I.G.P I.event (I.Q (I.U v))) p = _
  rw [hp, successfulCoefficient, hv]

theorem auxiliary_norm_sq_integral (A : Applied S I) (v : x.H.E) :
    ‖ReachedPressure.auxiliary I v‖ ^ 2 =
      ∫ p, ‖successfulCoefficient (I := I) v p‖ ^ 2 ∂sectionMeasure a R := by
  rw [← positive_norm_sq A v, lp_norm_sq_integral]
  exact integral_congr_ae ((positive_read A v).fun_comp fun z => ‖z‖ ^ 2)

theorem auxiliary_density_positive (A : Applied S I) (ρ : State x.H) :
    (ρ.read ((ReachedPressure.auxiliary I).adjoint.comp (ReachedPressure.auxiliary I))).re =
      (ρ.read ((positive A).adjoint.comp (positive A))).re := by
  rw [density_effect_eq_tsum, density_effect_eq_tsum]
  exact tsum_congr fun n => (positive_norm_sq A (ρ.vec n)).symm

/-- All normal components retain their original weights. The squared
amplitude is the sum of their integrated successful label probabilities. -/
theorem auxiliary_density_integral (A : Applied S I) (ρ : State x.H) :
    (ρ.read ((ReachedPressure.auxiliary I).adjoint.comp (ReachedPressure.auxiliary I))).re =
      ∑' n, ∫ p, ‖successfulCoefficient (I := I) (ρ.vec n) p‖ ^ 2 ∂sectionMeasure a R := by
  rw [density_effect_eq_tsum]
  exact tsum_congr fun n => auxiliary_norm_sq_integral A (ρ.vec n)

end Reached

section Assembly

open private successfulProjection reached vacancyPull successful_read
  from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {R ε : ℝ} {i l : Bool}
  [TopologicalSpace.SeparableSpace (ReachedPositiveAnalysis.Carrier a R)]

/-- The actual successful positive map can be formed before constructing the
canonical inverse. Both vacancy flags are already in the label projection. -/
def reachedPositive (S : OnInputs a) (i l : Bool) (ε : ℝ) :
    x.H.E →L[ℂ] Positive (a := a) (R := R) :=
  (ReachedPositiveAnalysis.read a R).comp
    ((successfulProjection (a := a) (R := R) i l ε).comp (reached S).toContinuousLinearMap)

/-- The supplied geometric vacancy identity identifies the canonical
assembly's positive auxiliary analysis with the direct reached read. -/
theorem assembled_positive_eq_reached (S : OnInputs a) {aux : Hilbert}
    (split : Split x.H aux (ReachedPressureEvents.hilbert a R))
    (hR : ∀ j, active R j → B.clock.s.floor ≤ j)
    (hVac : ReachedAppliedAssembly.VacancyIntertwiner split l)
    (hStop : ReachedAppliedAssembly.StoppedOnSuccess (a := a) (R := R) i l ε) :
    positive (ReachedAppliedAssembly.applied S split hR hVac hStop) =
      reachedPositive S i l ε := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  change ReachedPositiveAnalysis.read a R
      (successfulProjection (a := a) (R := R) i l ε (vacancyPull split (reached S v)))
    =ᵐ[sectionMeasure a R] ReachedPositiveAnalysis.read a R
      (successfulProjection (a := a) (R := R) i l ε (reached S v))
  exact (successful_read (i := i) (ε := ε) split hVac (reached S v)).trans
    (ReachedPressureEvents.labelResolution_labels a R (Body.mark l * R^3) _
      (ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε) (reached S v)).symm

end Assembly

section Integration

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace X] {μ : Measure X}

/-- The energy of a finite family of positive analyses on the physical
label space is its integrated squared fibre norm. -/
theorem integrated_hit_energy (A : E →L[ℂ] Lp V 2 μ) {m : ℕ} (v : Fin m → E) :
    ∑ k, ‖A (v k)‖ ^ 2 = ∫ p, ∑ k, ‖A (v k) p‖ ^ 2 ∂μ := by
  simp_rw [lp_norm_sq_integral]
  rw [integral_finsetSum _ (fun k _ => lp_integrable_norm_sq (A (v k)))]

/-- Integrate a localized pointwise hit bound with the label measure. The
family may be any finite orthonormal test family in an application. -/
theorem integrated_hit_budget (A : E →L[ℂ] Lp V 2 μ) {m : ℕ} (v : Fin m → E)
    {hit : X → ℝ} (hHit : Integrable hit μ)
    (hLocal : ∀ᵐ p ∂μ, ∑ k, ‖A (v k) p‖ ^ 2 ≤ hit p) :
    ∑ k, ‖A (v k)‖ ^ 2 ≤ ∫ p, hit p ∂μ := by
  rw [integrated_hit_energy]
  exact integral_mono_ae (integrable_finsetSum _ (fun k _ => lp_integrable_norm_sq (A (v k))))
    hHit hLocal

end Integration

section SpectralCuts

variable {H : Hilbert} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem ref_apply_le (T : H.E →L[ℂ] V) {b : ℝ} (hb : ‖T‖ ≤ b)
    (z : lp (fun _ : ℕ => H.E) 2) : ‖referenceOp T ℕ z‖ ≤ b * ‖z‖ :=
  ((referenceOp T ℕ).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right ((referenceOp_norm_le T ℕ).trans hb) (norm_nonneg z))

private theorem projection_effect (P : Op H) (hP : IsStarProjection P) :
    P.adjoint.comp P = P := by
  rw [hP.isSelfAdjoint.adjoint_eq]
  exact hP.isIdempotentElem.eq

/-- Small operator error after the hard and momentum cuts transfers to the
uncut normal mixture with their rejection probabilities. -/
theorem replacement_of_spectral_cuts [CompleteSpace V] (ρ : State H)
    (K K₀ : H.E →L[ℂ] V)
    (P Q : Op H) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hK : ‖K‖ ≤ 1) (hK₀ : ‖K₀‖ ≤ 1) {e : ℝ}
    (hCut : ‖(K - K₀).comp (P.comp Q)‖ ≤ e) :
    Real.sqrt (ρ.read ((K - K₀).adjoint.comp (K - K₀))).re ≤
      e + 2 * Real.sqrt ((ρ.read (1 - P)).re + (ρ.read (1 - Q)).re) := by
  let z := densityReference ρ
  let P' := referenceOp P ℕ
  let Q' := referenceOp Q ℕ
  let D := K - K₀
  have hP' := referenceOp_projection P hP ℕ
  have heP : referenceOp (1 - P) ℕ z = (1 - P') z := by
    apply lp.ext
    funext n
    change (1 - P) (z n) = z n - P (z n)
    rw [sub_apply, one_apply_eq_self]
  have heQ : referenceOp (1 - Q) ℕ z = (1 - Q') z := by
    apply lp.ext
    funext n
    change (1 - Q) (z n) = z n - Q (z n)
    rw [sub_apply, one_apply_eq_self]
  have hsplit : referenceOp (1 - P.comp Q) ℕ z = (1 - P') z + P' ((1 - Q') z) := by
    apply lp.ext
    funext n
    change (1 - P.comp Q) (z n) = (1 - P) (z n) + P ((1 - Q) (z n))
    simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have horth : ⟪(1 - P') z, P' ((1 - Q') z)⟫_ℂ = 0 := by
    rw [← P'.adjoint_inner_left, hP'.isSelfAdjoint.adjoint_eq, sub_apply,
      one_apply_eq_self, map_sub, show P' (P' z) = P' z from
        DFunLike.congr_fun hP'.isIdempotentElem.eq z, sub_self, inner_zero_left]
  have hnormP : ‖P' ((1 - Q') z)‖ ≤ ‖(1 - Q') z‖ :=
    (P'.le_opNorm _).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hP'.norm_le _) (norm_nonneg ((1 - Q') z)))
  have hsquare : ‖referenceOp (1 - P.comp Q) ℕ z‖ ^ 2 ≤
      (ρ.read (1 - P)).re + (ρ.read (1 - Q)).re := by
    rw [← projection_effect (1 - P) hP.one_sub, ← projection_effect (1 - Q) hQ.one_sub,
      density_effect_norm_sq, density_effect_norm_sq, heP, heQ, hsplit]
    have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← pow_two] at he
    rw [he]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hnormP 2) _
  have hDrop : ‖referenceOp (1 - P.comp Q) ℕ z‖ ≤
      Real.sqrt ((ρ.read (1 - P)).re + (ρ.read (1 - Q)).re) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsquare
  have hD : ‖D‖ ≤ 2 := (norm_sub_le K K₀).trans (by linarith)
  have hDecomp : referenceOp D ℕ z =
      referenceOp (D.comp (P.comp Q)) ℕ z + referenceOp D ℕ (referenceOp (1 - P.comp Q) ℕ z) := by
    apply lp.ext
    funext n
    change D (z n) = D (P (Q (z n))) + D ((1 - P.comp Q) (z n))
    simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [density_effect_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change ‖referenceOp D ℕ z‖ ≤ _
  rw [hDecomp]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ((ref_apply_le D hD _).trans (mul_le_mul_of_nonneg_left hDrop (by norm_num)))
  simpa only [z, densityReference_norm, mul_one] using ref_apply_le _ hCut z

end SpectralCuts

section Exterior

variable {H : Hilbert}

private theorem read_mono_re (ρ : State H) {S T : Op H} (h : S ≤ T) :
    (ρ.read S).re ≤ (ρ.read T).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  have hs := (Complex.hasSum_re (readSum ρ (T - S))).nonneg
    (fun k => hpos.re_inner_nonneg_right (ρ.vec k))
  change 0 ≤ (readFunctional ρ (T - S)).re at hs
  change (readFunctional ρ S).re ≤ (readFunctional ρ T).re
  simpa only [map_sub, Complex.sub_re, sub_nonneg] using hs

/-- The norm cost of inserting a positive exterior contraction is bounded
by its missing expectation in the original density. -/
theorem exterior_loss_le_missing (ρ : State H) (L : Op H) (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1) :
    (ρ.read ((1 - L).adjoint.comp (1 - L))).re ≤ 1 - (ρ.read L).re := by
  have hD : 0 ≤ 1 - L := sub_nonneg.mpr hL₁
  have hd : ‖1 - L‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hD).mpr (sub_le_self 1 hL₀)
  have hh := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hD hd
  have hAdj : (1 - L).adjoint = 1 - L := hD.isSelfAdjoint.adjoint_eq
  have hle : (1 - L).adjoint.comp (1 - L) ≤ 1 - L := by
    rw [hAdj]
    exact hh
  have hr := read_mono_re ρ hle
  change _ ≤ (readFunctional ρ (1 - L)).re at hr
  change _ ≤ 1 - (readFunctional ρ L).re
  simpa only [map_sub, Complex.sub_re, show readFunctional ρ 1 = 1 from readOne ρ, Complex.one_re]
    using hr

private theorem signed_effect_norm_le (T : Op H) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1) :
    ‖(2 : ℂ) • T - 1‖ ≤ 1 := by
  have hLo : (-1 : Op H) ≤ (2 : ℂ) • T - 1 := by
    rw [le_sub_iff_add_le, neg_add_cancel, two_smul]
    exact add_nonneg hT₀ hT₀
  have hHi : (2 : ℂ) • T - 1 ≤ (1 : Op H) := by
    rw [sub_le_iff_le_add, two_smul]
    exact add_le_add hT₁ hT₁
  have hSelf : IsSelfAdjoint ((2 : ℂ) • T - 1) := by
    rw [two_smul]
    exact (hT₀.isSelfAdjoint.add hT₀.isSelfAdjoint).sub (by simp [IsSelfAdjoint])
  exact (IsSelfAdjoint.norm_le_max_of_le_of_le hLo hHi hSelf).trans
    (by
      rw [norm_neg, max_self]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (by intro v; rw [one_apply_eq_self, one_mul]))

/-- Use a tested exterior effect and its two expectation errors to transfer
the exterior distance with the factor one half. -/
theorem exterior_loss_of_test (ρ ω : State H) (obs : Set (Op H)) (L T : Op H)
    (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    (hTest : (2 : ℂ) • T - 1 ∈ obs)
    {eρ eω eRef : ℝ}
    (hρ : |(ρ.read L).re - (ρ.read T).re| ≤ eρ)
    (hω : |(ω.read L).re - (ω.read T).re| ≤ eω)
    (hRef : 1 - (ω.read L).re ≤ eRef) :
    Real.sqrt (ρ.read ((1 - L).adjoint.comp (1 - L))).re ≤
      Real.sqrt (predual ρ ω obs / 2 + (eρ + eω + eRef)) := by
  let D : Op H := (2 : ℂ) • T - 1
  have hUnits : BddAbove {r | ∃ E ∈ obs, ‖E‖ ≤ 1 ∧ r = ‖ρ.read E - ω.read E‖} := by
    apply (unitBound ρ ω).mono
    rintro _ ⟨E, _, he, hr⟩
    exact ⟨E, Set.mem_univ E, he, hr⟩
  have hd : ‖ρ.read D - ω.read D‖ ≤ predual ρ ω obs :=
    le_csSup hUnits ⟨D, hTest, signed_effect_norm_le T hT₀ hT₁, rfl⟩
  have he : (ω.read D - ρ.read D).re = 2 * ((ω.read T).re - (ρ.read T).re) := by
    change (readFunctional ω D - readFunctional ρ D).re = _
    simp only [D, map_sub, map_smul, smul_eq_mul, Complex.sub_re]
    change ((2 : ℂ) * ω.read T).re - (ω.read (1 : Op H)).re -
      (((2 : ℂ) * ρ.read T).re - (ρ.read (1 : Op H)).re) = _
    norm_num [readOne, Complex.mul_re]
    ring
  have hReal := Complex.re_le_norm (ω.read D - ρ.read D)
  rw [he, norm_sub_rev] at hReal
  apply Real.sqrt_le_sqrt
  have hLoss := exterior_loss_le_missing ρ L hL₀ hL₁
  linarith [(abs_le.mp hρ).1, (abs_le.mp hω).2]

end Exterior

section FieldProjection

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem orthonormal_snoc {m : ℕ} {v : Fin m → E} (hv : Orthonormal ℂ v)
    {u : E} (hu : ‖u‖ = 1) (hOrth : ∀ j, ⟪v j, u⟫_ℂ = 0) :
    Orthonormal ℂ (Fin.snoc v u) := by
  rw [orthonormal_iff_ite]
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [hu]
  · rw [Fin.snoc_last, Fin.snoc_castSucc, ← inner_conj_symm, hOrth, map_zero]
    exact (ite_eq_right (Fin.castSucc_ne_last _).symm).symm
  · simp [hOrth]
  · simpa only [Fin.snoc_castSucc, Fin.castSucc_inj] using orthonormal_iff_ite.mp hv _ _

/-- A bound on every finite orthonormal test family gives a finite-dimensional
field cut with controlled rank and a small operator on its complement. -/
theorem field_projection_of_orthonormal_budget (A : E →L[ℂ] F) {τ budget : ℝ} (hτ : 0 < τ)
    (hBudget : ∀ {m} (v : Fin m → E), Orthonormal ℂ v → ∑ j, ‖A (v j)‖ ^ 2 ≤ budget) :
    ∃ (V : Submodule ℂ E) (_ : FiniteDimensional ℂ V),
      (Module.finrank ℂ V : ℝ) ≤ budget / τ ^ 2 ∧
        ‖A.comp (1 - V.starProjection)‖ ≤ τ := by
  let Large (m : ℕ) := ∃ v : Fin m → E, Orthonormal ℂ v ∧ ∀ j, τ ≤ ‖A (v j)‖
  have hRank {m : ℕ} (hm : Large m) : (m : ℝ) ≤ budget / τ ^ 2 := by
    obtain ⟨v, hv, hlo⟩ := hm
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ hτ.le (hlo j) 2
    apply (le_div_iff₀ (sq_pos_of_pos hτ)).mpr
    exact (by simpa using hsum : (m : ℝ) * τ ^ 2 ≤ ∑ j, ‖A (v j)‖ ^ 2).trans (hBudget v hv)
  let N := ⌈budget / τ ^ 2⌉₊
  let n := Nat.findGreatest Large N
  have hN {m : ℕ} (hm : Large m) : m ≤ N := by
    exact_mod_cast (hRank hm).trans (Nat.le_ceil _)
  have hLarge : Large n := by
    apply Nat.findGreatest_spec (Nat.zero_le N)
    refine ⟨Fin.elim0, ?_, fun j => Fin.elim0 j⟩
    rw [orthonormal_iff_ite]
    intro j
    exact Fin.elim0 j
  obtain ⟨v, hv, hV⟩ := hLarge
  let V := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hDim : Module.finrank ℂ V = n := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hv.linearIndependent
  have hUnit (u : E) (hu : ‖u‖ = 1) (hUV : u ∈ Vᗮ) : ‖A u‖ ≤ τ := by
    by_contra! hLargeU
    have hOrth (j : Fin n) : ⟪v j, u⟫_ℂ = 0 :=
      (V.mem_orthogonal u).mp hUV _ (Submodule.subset_span ⟨j, rfl⟩)
    have hNext : Large (n + 1) := by
      refine ⟨Fin.snoc v u, orthonormal_snoc hv hu hOrth, ?_⟩
      intro j
      induction j using Fin.lastCases
      · simpa only [Fin.snoc_last] using hLargeU.le
      · simpa only [Fin.snoc_castSucc] using hV _
    exact (Nat.not_succ_le_self n) (Nat.le_findGreatest (hN hNext) hNext)
  have hSmall (z : E) (hz : z ∈ Vᗮ) : ‖A z‖ ≤ τ * ‖z‖ := by
    by_cases hzero : z = 0
    · simp [hzero]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hzero
    let u := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      exact inv_mul_cancel₀ hn.ne'
    have he : ‖A u‖ = ‖A z‖ / ‖z‖ := by
      simp only [u, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      rw [div_eq_mul_inv, mul_comm]
    exact (div_le_iff₀ hn).mp (he ▸ hUnit u hu (Vᗮ.smul_mem _ hz))
  refine ⟨V, inferInstance, hDim ▸ ?_, ContinuousLinearMap.opNorm_le_bound _ hτ.le ?_⟩
  · exact hRank ⟨v, hv, hV⟩
  · intro z
    have he : (1 - V.starProjection : E →L[ℂ] E) = Vᗮ.starProjection := by
      rw [sub_eq_iff_eq_add, add_comm]
      exact V.id_eq_sum_starProjection_self_orthogonalComplement
    rw [he, ContinuousLinearMap.comp_apply]
    exact (hSmall _ (Vᗮ.starProjection_apply_mem z)).trans
      (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le z) hτ.le)

variable [CompleteSpace E] [CompleteSpace F]

/-- A contraction before the hit operator preserves the finite orthonormal
energy budget. Only the span of the particular tested vectors is compressed. -/
theorem orthonormal_budget_comp (A : E →L[ℂ] F) (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) {budget : ℝ}
    (hBudget : ∀ {m} (v : Fin m → E), Orthonormal ℂ v → ∑ j, ‖A (v j)‖ ^ 2 ≤ budget)
    {m : ℕ} (v : Fin m → E) (hv : Orthonormal ℂ v) :
    ∑ j, ‖(A.comp L) (v j)‖ ^ 2 ≤ budget := by
  let C := Submodule.span ℂ (Set.range (fun j : Fin m => L (v j)))
  let : FiniteDimensional ℂ C := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hC (j : Fin m) : C.starProjection (L (v j)) = L (v j) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨j, rfl⟩)
  have h := pressure_compression_energy_le A C L hL hv
  simp_rw [hC] at h
  let b := stdOrthonormalBasis ℂ C
  exact h.trans (hBudget (fun j => (b j : E)) (C.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal))

end FieldProjection

section Localization

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {R ε : ℝ} {i l : Bool} {S : OnInputs a}
  {I : QG.Canonical.BH.IdleLaw.Inverse B a i l R ε}

/-- The finite compression version of the reached auxiliary prebound.
The hit estimate uses the shared label measure; the selected singular space
is a projection on the original field. -/
theorem auxiliary_amplitude_of_integrated_hits (A : Applied S I) (ρ : State x.H)
    (K₀ : x.H.E →L[ℂ] Positive (a := a) (R := R)) (J₀ L : Op x.H)
    (C : Submodule ℂ x.H.E) [FiniteDimensional ℂ C]
    (hK₀ : ‖K₀‖ ≤ 1) (hJ : K₀.comp J₀ = K₀) (hL : ‖L‖ ≤ 1)
    {hit : QG.Canonical.ReleasedColumn.ReleaseIndex → ℝ} (hHit : Integrable hit (sectionMeasure a R))
    (hLocal : ∀ᵐ p ∂sectionMeasure a R,
      ∑ k, ‖K₀ (stdOrthonormalBasis ℂ C k : x.H.E) p‖ ^ 2 ≤ hit p)
    {replace exterior space τ budget : ℝ} (hτ : 0 < τ)
    (hbudget : (∫ p, hit p ∂sectionMeasure a R) ≤ budget)
    (hReplace : Real.sqrt (ρ.read (((positive A) - K₀).adjoint.comp ((positive A) - K₀))).re ≤ replace)
    (hExterior : Real.sqrt (ρ.read ((1 - L).adjoint.comp (1 - L))).re ≤ exterior)
    (hSpace : ‖(J₀ - C.starProjection).comp L‖ ≤ space) :
    ∃ (V : Submodule ℂ x.H.E) (_ : FiniteDimensional ℂ V),
      (Module.finrank ℂ V : ℝ) ≤ budget / τ ^ 2 ∧
      Real.sqrt (ρ.read ((ReachedPressure.auxiliary I).adjoint.comp (ReachedPressure.auxiliary I))).re ≤
        exterior + Real.sqrt (ρ.read V.starProjection).re + (replace + space + τ) := by
  have hb := (integrated_hit_budget K₀ (fun k => (stdOrthonormalBasis ℂ C k : x.H.E))
    hHit hLocal).trans hbudget
  obtain ⟨V, hV, hRank, _, hSmall⟩ := pressure_compressed_threshold_rank K₀ C L hL hτ hb
  have hC : ‖C.starProjection‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => (C.norm_starProjection_apply_le v).trans_eq (one_mul _).symm)
  refine ⟨V, hV, hRank, ?_⟩
  rw [auxiliary_density_positive A ρ]
  exact pressure_localization_density (positive A) K₀ J₀ C.starProjection L V.starProjection ρ
    hK₀ hJ hC hL isStarProjection_starProjection hReplace hExterior hSpace hSmall

/-- The pressure prebound with a finite hit budget and an independent
exterior effect. A restriction on the hard factor can extend by identity
on the remaining coordinates and need only be contractive here. -/
theorem auxiliary_amplitude_of_localized_hits (A : Applied S I) (ρ : State x.H)
    (K₀ : x.H.E →L[ℂ] Positive (a := a) (R := R)) (J₀ P L : Op x.H)
    (hK₀ : ‖K₀‖ ≤ 1) (hJ : K₀.comp J₀ = K₀) (hP : ‖P‖ ≤ 1) (hL : ‖L‖ ≤ 1)
    {replace exterior space τ budget : ℝ} (hτ : 0 < τ)
    (hLocal : ∀ {m} (v : Fin m → x.H.E), Orthonormal ℂ v →
      (∫ p, ∑ k, ‖K₀ (P (v k)) p‖ ^ 2 ∂sectionMeasure a R) ≤ budget)
    (hReplace : Real.sqrt (ρ.read (((positive A) - K₀).adjoint.comp ((positive A) - K₀))).re ≤ replace)
    (hExterior : Real.sqrt (ρ.read ((1 - L).adjoint.comp (1 - L))).re ≤ exterior)
    (hSpace : ‖(J₀ - P).comp L‖ ≤ space) :
    ∃ (V : Submodule ℂ x.H.E) (_ : FiniteDimensional ℂ V),
      (Module.finrank ℂ V : ℝ) ≤ budget / τ ^ 2 ∧
      Real.sqrt (ρ.read ((ReachedPressure.auxiliary I).adjoint.comp (ReachedPressure.auxiliary I))).re ≤
        exterior + Real.sqrt (ρ.read V.starProjection).re + (replace + space + τ) := by
  have hBudget {m : ℕ} (v : Fin m → x.H.E) (hv : Orthonormal ℂ v) :
      ∑ k, ‖(K₀.comp P) (v k)‖ ^ 2 ≤ budget :=
    (integrated_hit_energy (K₀.comp P) v).le.trans (hLocal v hv)
  obtain ⟨V, hV, hRank, hSmall⟩ := field_projection_of_orthonormal_budget
    ((K₀.comp P).comp L) hτ (orthonormal_budget_comp (K₀.comp P) L hL hBudget)
  refine ⟨V, hV, hRank, ?_⟩
  rw [auxiliary_density_positive A ρ]
  exact pressure_localization_density (positive A) K₀ J₀ P L V.starProjection ρ hK₀ hJ hP hL
    isStarProjection_starProjection hReplace hExterior hSpace
    (by simpa only [ContinuousLinearMap.comp_assoc] using hSmall)

/-- The auxiliary amplitude on the original normal mixture with explicit
spectral replacement, localized hit, exterior, and field rank hypotheses. -/
theorem auxiliary_prebound (A : Applied S I) (ρ ω : State x.H)
    (K₀ : x.H.E →L[ℂ] Positive (a := a) (R := R)) (J₀ P L T P_h P_p : Op x.H)
    (obs : Set (Op x.H)) (hK₀ : ‖K₀‖ ≤ 1) (hJ : K₀.comp J₀ = K₀) (hP : ‖P‖ ≤ 1)
    (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    (hTest : (2 : ℂ) • T - 1 ∈ obs)
    (h_h : IsStarProjection P_h) (h_p : IsStarProjection P_p)
    {e eρ eω eRef space τ budget r : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hBudget : budget / τ ^ 2 ≤ n)
    (hLocal : ∀ {m} (v : Fin m → x.H.E), Orthonormal ℂ v →
      (∫ p, ∑ k, ‖K₀ (P (v k)) p‖ ^ 2 ∂sectionMeasure a R) ≤ budget)
    (hCompare : ‖(positive A - K₀).comp (P_h.comp P_p)‖ ≤ e)
    (hρ : |(ρ.read L).re - (ρ.read T).re| ≤ eρ)
    (hω : |(ω.read L).re - (ω.read T).re| ≤ eω)
    (hRef : 1 - (ω.read L).re ≤ eRef)
    (hSpace : ‖(J₀ - P).comp L‖ ≤ space)
    (hReading : ∀ (V : Submodule ℂ x.H.E) [FiniteDimensional ℂ V],
      Module.finrank ℂ V ≤ n → (ρ.read V.starProjection).re ≤ r) :
    Real.sqrt (ρ.read ((ReachedPressure.auxiliary I).adjoint.comp (ReachedPressure.auxiliary I))).re ≤
      Real.sqrt (predual ρ ω obs / 2 + (eρ + eω + eRef)) + Real.sqrt r +
        (e + 2 * Real.sqrt ((ρ.read (1 - P_h)).re + (ρ.read (1 - P_p)).re) + space + τ) := by
  have hReplace := replacement_of_spectral_cuts ρ (positive A) K₀ P_h P_p h_h h_p
    (positive_norm_le A) hK₀ hCompare
  have hExterior := exterior_loss_of_test ρ ω obs L T hL₀ hL₁ hT₀ hT₁ hTest hρ hω hRef
  have hL := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hL₀).mpr hL₁
  obtain ⟨V, hV, hRank, hOut⟩ :=
    auxiliary_amplitude_of_localized_hits A ρ K₀ J₀ P L hK₀ hJ hP hL hτ hLocal
      hReplace hExterior hSpace
  have hVr : Module.finrank ℂ V ≤ n := by exact_mod_cast hRank.trans hBudget
  exact hOut.trans (by gcongr; exact hReading V hVr)

/-- The threshold exp(−ξR²/8) spends a quarter of the rank exponent on converting the
squared hit budget to the dimension of the field cut. -/
theorem pressure_exponential_rank_budget {baseline ξ R budget : ℝ}
    (hBudget : budget ≤ Real.exp (baseline + (3/4) * ξ * R^2)) :
    budget / (Real.exp (-ξ * R^2 / 8)) ^ 2 ≤ ⌈Real.exp (baseline + ξ * R^2)⌉₊ := by
  calc
    _ ≤ Real.exp (baseline + (3/4) * ξ * R^2) / (Real.exp (-ξ * R^2 / 8)) ^ 2 :=
      div_le_div_of_nonneg_right hBudget (sq_nonneg _)
    _ = Real.exp (baseline + ξ * R^2) := by
      rw [show Real.exp (-ξ * R^2 / 8) ^ 2 =
        Real.exp (-ξ * R^2 / 8) * Real.exp (-ξ * R^2 / 8) from pow_two _,
        ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := Nat.le_ceil _

end Localization

end QG.Scalar.Binding.ReachedAuxiliaryBounds
