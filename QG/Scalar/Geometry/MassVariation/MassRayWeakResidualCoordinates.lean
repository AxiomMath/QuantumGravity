import QG.Scalar.Geometry.MassVariation.MassRayStrongPhysicalLoad

/-! The exact order-zero weak residual is continuous in the unweighted
physical value and rate spaces used by the saddle estimate. -/

noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

open private boundedFieldToLpTop from QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition
open private HasSmoothLpRepresentative.mul HasSmoothLpRepresentative.sum holder_two_three from
  QG.Scalar.Geometry.MassVariation.MassRayStrongLoadProducts
open private HasSmoothLpRepresentative.add HasSmoothLpRepresentative.const_smul from
  QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad
open private densityJet_first_value densityJet_first_gradient from QG.Scalar.Geometry.MassVariation.RateExpansionFirst

private local instance weakResidualThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private local instance weakResidualSixFifths : Fact (1 ≤ (6/5 : ℝ≥0∞)) :=
  loadExponent_ge_one (.inl (false, none))

@[reducible] private local instance weakResidualCoordinateNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance weakResidualCoordinateInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- On a fixed positive determinant band, the weak residual has a
completed parameter map built from the bounded continuous ADM values and
the physical Lebesgue L² and L³ rates. The comparison requires only these
order-zero representatives. -/
theorem canonicalWeakResidual_of_value_coordinates
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U S : Set X} {n : ℕ}
    (c : Constants) (y : X → Amp) (a : X → Aux)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hdet : ∀ z ∈ S, ∀ x,
      m ≤ (baseDensityValues c (y z) (a z) x).metric.det ∧
        (baseDensityValues c (y z) (a z) x).metric.det ≤ M)
    (hV : HasSmoothBoundedRepresentative n U S
      (fun z x => (baseDensityValues c (y z) (a z) x).coords))
    (h₂ : ∀ i, HasSmoothLpRepresentative n U S 2 (fun z x => (baseDensityRates c (y z) (a z) x).entry i))
    (h₃ : ∀ i, HasSmoothLpRepresentative n U S 3 (fun z x => (baseDensityRates c (y z) (a z) x).entry i)) :
    ∃ F : X → WeakAuxiliary, ContDiffOn ℝ n F U ∧
      (∀ z ∈ S, ∀ v : TestAux, compactAux v →
        ⟪F z, includeWeakAux v⟫_ℝ = weakVariation c (y z) (a z) (testAux v)) ∧
      (∀ z ∈ S, Energy.Stationary c (y z) 0 (a z) → SmoothEnergy (y z) → F z = 0) := by
  classical
  obtain ⟨V,hV,rV⟩ := hV
  let D (i : RateIndex) (z : X) (x : Space3) := (baseDensityRates c (y z) (a z) x).entry i
  let H (z : X) (x : Space3) := baseDensityValues c (y z) (a z) x
  let F (i : AuxiliaryJet) (z : X) := canonicalLoadCoefficient c (y z) (a z) i
  have hpos (z : X) (hz : z ∈ S) (x : Space3) : 0 < (H z x).metric.det := hm.trans_le (hdet z hz x).1
  have hcoords (E : DensityValues) : DensityValues.ofCoords E.coords = E := by cases E; rfl
  have hCoef (G : DensityValues → ℝ)
      (hG : ∃ f : ValueCoordinates → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
        ∀ v, m ≤ (DensityValues.ofCoords v).metric.det →
          (DensityValues.ofCoords v).metric.det ≤ M → f v = G (DensityValues.ofCoords v)) :
      HasSmoothLpRepresentative n U S ∞ (fun z x => G (H z x)) := by
    obtain ⟨f, hf, hfe⟩ := hG
    let B (z : X) := boundedComposition f (hf 0).continuous (V z)
    have hB : ContDiffOn ℝ n B U :=
      (boundedComposition_contDiff (A := Space3) hf n).comp_contDiffOn hV
    refine ⟨fun z => boundedFieldToLpTop (B z), boundedFieldToLpTop.contDiff.comp_contDiffOn hB,
      fun z hz => ?_⟩
    refine (B z).memLp_top.coeFn_toLp.trans (.of_forall fun x => ?_)
    change B z x = G (H z x)
    simp only [B, boundedComposition_apply, congrFun (rV z hz) x]
    have hh := hdet z hz x
    simpa only [H, hcoords] using
      hfe ((H z x).coords) (by simpa only [H, hcoords] using hh.1)
        (by simpa only [H, hcoords] using hh.2)
  have hCoeff (i j : RateIndex) := hCoef (fun E => rateEntry c E i j)
    (rateEntry_smooth_extension c i j hm hM)
  have hVar (l : AuxiliarySlot) (i j : RateIndex) := hCoef (fun E => rateEntryVariation c E l i j)
    (rateEntryVariation_smooth_extension c l i j hm hM)
  have hF (i : AuxiliaryJet) : HasSmoothLpRepresentative n U S (loadExponent i) (F i) := by
    rcases i with l | l
    · let _ := holder_two_three
      have p (i j : RateIndex) : HasSmoothLpRepresentative n U S (6/5)
          (fun z x => rateEntryVariation c (H z x) l i j * D i z x * D j z x) :=
        HasSmoothLpRepresentative.mul
          (HasSmoothLpRepresentative.mul (r := 2) (hVar l i j) (h₂ i)) (h₃ j)
      refine (HasSmoothLpRepresentative.sum fun i => HasSmoothLpRepresentative.sum fun j => p i j).congr_on
        (fun z hz => ?_)
      exact funext fun x => (densityJet_first_value c _ _ (hpos z hz x) l).symm
    · have p (i j : RateIndex) : HasSmoothLpRepresentative n U S 2
          (fun z x => rateEntry c (H z x) i j *
            (rateGradientEntry l i * D j z x + D i z x * rateGradientEntry l j)) := by
        have h := HasSmoothLpRepresentative.mul (r := 2) (hCoeff i j)
          (HasSmoothLpRepresentative.add
            (HasSmoothLpRepresentative.const_smul (rateGradientEntry l i) (h₂ j))
            (HasSmoothLpRepresentative.const_smul (rateGradientEntry l j) (h₂ i)))
        refine h.congr_on fun z _ => ?_
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      refine (HasSmoothLpRepresentative.sum fun i => HasSmoothLpRepresentative.sum fun j => p i j).congr_on
        (fun z hz => ?_)
      exact funext fun x => (densityJet_first_gradient c _ _ (hpos z hz x) l).symm
  choose P hP rP using hF
  have hPair (z : X) (hz : z ∈ S) :
      ∀ i, MemLp (F i z) (loadExponent i) volume := fun i => (Lp.memLp _).ae_eq (rP i z hz)
  have hLoad (z : X) (hz : z ∈ S) : (fun i => P i z) = canonicalAuxiliaryLoad c (y z) (a z) (hPair z hz) := by
    funext i
    exact Lp.ext ((rP i z hz).trans (MemLp.coeFn_toLp (hPair z hz i)).symm)
  refine ⟨fun z => weakAuxiliaryLoad (fun i => P i z),
    weakAuxiliaryLoad.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hP),
    fun z hz v hv => ?_, fun z hz hs hy => ?_⟩
  · change ⟪weakAuxiliaryLoad (fun i => P i z), includeWeakAux v⟫_ℝ = _
    rw [hLoad z hz]
    exact canonicalAuxiliaryLoad_test c (y z) (a z) (hPair z hz) v hv
  · change weakAuxiliaryLoad (fun i => P i z) = 0
    rw [hLoad z hz]
    exact canonicalAuxiliaryLoad_eq_zero_of_stationary hs hy (hPair z hz)

/-- The spatial norms on the coordinates of the undifferentiated weak
load. Both Lebesgue copies of each rate represent the same physical rate. -/
abbrev WeakADMCoordinates :=
  (Space3 →ᵇ ValueCoordinates) × (RateIndex → SpatialLp 2) × (RateIndex → SpatialLp 3)

/-- Pointwise values and two Lebesgue representatives of the same rates
for an actual free datum and its auxiliary fields. -/
def RepresentsWeakADMCoordinates (c : Constants) (Z : WeakADMCoordinates) (y : Amp) (a : Aux) : Prop :=
  (∀ x, Z.1 x = (baseDensityValues c y a x).coords) ∧
  (∀ i, ⇑(Z.2.1 i) =ᵐ[volume] fun x => (baseDensityRates c y a x).entry i) ∧
  (∀ i, ⇑(Z.2.2 i) =ᵐ[volume] fun x => (baseDensityRates c y a x).entry i)

/-- A (C^n) weak Riesz residual on the completed ADM coordinate space.
The output is the actual compact first variation for any physical
representative of a point in the stated determinant band. -/
theorem exists_canonicalWeakResidual_coordinates (c : Constants)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (n : ℕ) :
    ∃ F : WeakADMCoordinates → WeakAuxiliary, ContDiff ℝ n F ∧
      ∀ Z y a, RepresentsWeakADMCoordinates c Z y a →
        (∀ x, m ≤ (baseDensityValues c y a x).metric.det ∧
          (baseDensityValues c y a x).metric.det ≤ M) →
        ∀ v : TestAux, compactAux v →
          ⟪F Z, includeWeakAux v⟫_ℝ = weakVariation c y a (testAux v) := by
  classical
  let S : Set WeakADMCoordinates := {Z | ∃ y a, RepresentsWeakADMCoordinates c Z y a ∧
    ∀ x, m ≤ (baseDensityValues c y a x).metric.det ∧ (baseDensityValues c y a x).metric.det ≤ M}
  let y (Z : WeakADMCoordinates) : Amp := if h : Z ∈ S then h.choose else 0
  let a (Z : WeakADMCoordinates) : Aux := if h : Z ∈ S then h.choose_spec.choose else 0
  have hS (Z : WeakADMCoordinates) (hz : Z ∈ S) :
      RepresentsWeakADMCoordinates c Z (y Z) (a Z) ∧
        ∀ x, m ≤ (baseDensityValues c (y Z) (a Z) x).metric.det ∧
          (baseDensityValues c (y Z) (a Z) x).metric.det ≤ M := by
    simpa only [y, a, dite_eq_left hz] using hz.choose_spec.choose_spec
  have hv : HasSmoothBoundedRepresentative n univ S (fun Z x => (baseDensityValues c (y Z) (a Z) x).coords) :=
    ⟨Prod.fst, contDiff_fst.contDiffOn, fun Z hz => funext (hS Z hz).1.1⟩
  have h₂ (i : RateIndex) : HasSmoothLpRepresentative n univ S 2
      (fun Z x => (baseDensityRates c (y Z) (a Z) x).entry i) := by
    have h : ContDiff ℝ n (fun Z : WeakADMCoordinates => Z.2.1 i) :=
      (contDiff_pi.mp contDiff_snd.fst) i
    exact ⟨fun Z => Z.2.1 i, h.contDiffOn, fun Z hz => (hS Z hz).1.2.1 i⟩
  have h₃ (i : RateIndex) : HasSmoothLpRepresentative n univ S 3
      (fun Z x => (baseDensityRates c (y Z) (a Z) x).entry i) := by
    have h : ContDiff ℝ n (fun Z : WeakADMCoordinates => Z.2.2 i) :=
      (contDiff_pi.mp contDiff_snd.snd) i
    exact ⟨fun Z => Z.2.2 i, h.contDiffOn, fun Z hz => (hS Z hz).1.2.2 i⟩
  obtain ⟨F,hF,hpair,_⟩ := canonicalWeakResidual_of_value_coordinates c y a hm hM
    (fun Z hz => (hS Z hz).2) hv h₂ h₃
  refine ⟨F,contDiffOn_univ.mp hF, fun Z Y A hZ hdet v hv => ?_⟩
  have hmem : Z ∈ S := ⟨Y,A,hZ,hdet⟩
  rw [hpair Z hmem v hv]
  unfold weakVariation
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => ((hS Z hmem).1.2.1 i).symm.trans (hZ.2.1 i)] with x hx
  have hval : baseDensityValues c (y Z) (a Z) x = baseDensityValues c Y A x := by
    have h := ((hS Z hmem).1.1 x).symm.trans (hZ.1 x)
    have he (v : DensityValues) : DensityValues.ofCoords v.coords = v := by cases v; rfl
    simpa only [he] using congrArg DensityValues.ofCoords h
  have hRate : baseDensityRates c (y Z) (a Z) x = baseDensityRates c Y A x :=
    DensityRates.entry_injective (funext hx)
  rw [hval,hRate]

end QG.Scalar.Geometry.Dirichlet
