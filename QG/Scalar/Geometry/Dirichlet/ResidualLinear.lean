import QG.Scalar.Geometry.Dirichlet.FlatElliptic
import QG.Scalar.Geometry.Dirichlet.FlatTransverse
import QG.Scalar.Geometry.Dirichlet.FreeTransverse
import QG.Scalar.Geometry.Dirichlet.WeakCritical

/-! The flat derivative of the strong residual on elliptic auxiliary tests. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem fieldRate_projected (c : Constants) (r : RateIndex) (p : Phase) :
    fieldRate c r (freeProjection p, 0) = fieldRate c r (p, 0) := by
  have hp : freeProjection (freeProjection p) = freeProjection p :=
    freeProjection_eq_of_mem (freeProjection_mem p)
  rcases r with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩
  · exact congrArg (fun q => gradientRate k
      (kr i j • slot (false, none) 0 + c.kappa • positionInput (tt i j) q)) hp
  · let A (k l : Axis) : FieldInput →L[ℝ] Rate :=
      gradientRate k ∘L slot (false, some l) ∘L ContinuousLinearMap.snd ℝ Phase (Auxiliary 2)
    let trace : FieldInput →L[ℝ] Rate := ∑ k : Axis, A k k
    have htrace (q : Phase) : trace (q, 0) = trace (0, 0) := by
      simp only [trace, A, sum_apply, ContinuousLinearMap.comp_apply]
      rfl
    change c.kappa⁻¹ • velocityInput (tt i j) (freeProjection (freeProjection p)) +
      A i j (freeProjection p, 0) + A j i (freeProjection p, 0) -
        (2 / 3 * kr i j) • trace (freeProjection p, 0) =
      c.kappa⁻¹ • velocityInput (tt i j) (freeProjection p) + A i j (p, 0) + A j i (p, 0) -
        (2 / 3 * kr i j) • trace (p, 0)
    rw [hp, htrace, htrace p]
    rfl
  · exact congrArg (velocityInput sc) hp
  · exact congrArg (fun q => gradientRate i (positionInput sc q)) hp
  · rfl
  · rfl

/-- The free direction vanishes and the auxiliary direction gives the ordered flat form. -/
theorem residualLinearization (c : Constants) (F : FieldInput → (Auxiliary 2 →L[ℝ] ℝ))
    (h : ∀ z b, fderiv ℝ F 0 z (includeAux 2 b) = ∫ x,
      flatRateForm c (DensityRates.ofEntry (fun i => rateValue (fieldRate c i z) x))
        (ratesOfJet (auxiliaryJetAt (testAux (ellipticAux b)) x))) :
    ∀ x : Phase, ∀ a b : TestAux,
      fderiv ℝ F 0 (x, includeAux 2 a) (includeAux 2 b) = ∑ i : Orders 2,
        hilbertForm c (differentiate (List.ofFn i.2) a) (differentiate (List.ofFn i.2) b) := by
  intro x a b
  let D := fderiv ℝ F 0
  have hz : realizeAux (0 : Auxiliary 2) = 0 := by
    simp [realizeAux]
    rfl
  have hsmooth (y : Amp) (hy : SmoothEnergy y) (q : TestAux) (hq : compactAux q) :
      D (coordinates 2 y, 0) (includeAux 2 q) = 0 := by
    rw [h (coordinates 2 y, 0) q]
    obtain ⟨hqt, hqd, hpt, hpd⟩ := free_transverse hy
    refine (integral_congr_ae ?_).trans
      (flatRateForm_integral_transverse c hy hqt hqd hpt hpd (ellipticAux_compact hq))
    have hr := ae_all_iff.mpr (fieldRate_ae c hy 0)
    filter_upwards [hr] with u hu
    rw [hz] at hu
    rw [show (fun i => rateValue (fieldRate c i (coordinates 2 y, 0)) u) =
      (baseDensityRates c y 0 u).entry from funext hu, DensityRates.ofEntry_entry]
  have hproj (q : TestAux) : D (x, 0) (includeAux 2 q) =
      D (freeProjection x, 0) (includeAux 2 q) := by
    rw [h (x, 0) q, h (freeProjection x, 0) q]
    simp only [fieldRate_projected]
  have hcompact (q : TestAux) (hq : compactAux q) : D (x, 0) (includeAux 2 q) = 0 := by
    let L : Phase →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (includeAux 2 q) ∘L D ∘L
        ContinuousLinearMap.inl ℝ Phase (Auxiliary 2)
    rw [hproj q]
    exact freeProjection_induction L (fun y hy => hsmooth y hy q hq) x
  have hfree : D (x, 0) (includeAux 2 b) = 0 := by
    have he : (fun u => D (x, 0) u) = (fun _ : Auxiliary 2 => 0) :=
      (dense_includeCompactAux 2).equalizer (D (x, 0)).continuous continuous_const
        (funext fun q => hcompact q.val q.property)
    exact congrFun he (includeAux 2 b)
  have haux : D (0, includeAux 2 a) (includeAux 2 b) = hilbertForm c a (ellipticAux b) := by
    rw [h (0, includeAux 2 a) b, hilbertForm_integral]
    apply integral_congr_ae
    filter_upwards [fieldRate_test_ae c a] with u hu
    rw [show (fun i => rateValue (fieldRate c i (0, includeAux 2 a)) u) =
      (ratesOfJet (auxiliaryJetAt (testAux a) u)).entry from funext hu,
      DensityRates.ofEntry_entry, flatRateForm_auxiliaryJets]
  change D (x, includeAux 2 a) (includeAux 2 b) = _
  rw [show (x, includeAux 2 a) = (x, (0 : Auxiliary 2)) + ((0 : Phase), includeAux 2 a) by simp,
    map_add, add_apply, hfree, zero_add, haux, hilbertForm_elliptic]

end QG.Scalar.Geometry.Dirichlet
