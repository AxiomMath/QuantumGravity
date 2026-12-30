import QG.Scalar.Integration.LocalTests.RegisteredNearbyPattern
import QG.Scalar.Integration.LocalTests.RegisteredNearbyForm
import QG.Scalar.Integration.LocalTests.RegisteredNearbyFourier
import QG.Scalar.Integration.LocalTests.RegisteredNearbyLabel
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

/-! The normalized labelled position operation has the same coherent
matrix as the active position compression tensored with the exact
spectator number projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private positionCoord toShell toShell_preserving from QG.Canonical.RadialDelay
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

include hV in
private theorem component_integrable {f : Amp}
    (hI : ∀ a, Integrable (fun k => f k a)) (a : Component) :
    Integrable (fun k => V.indicator f k a) := by
  convert (hI a).indicator hV using 1
  funext k
  by_cases hk : k ∈ V <;> simp [hk]

private theorem nearbyPort_product {f : Amp} (hf : Amplitude f)
    (hI : ∀ a, Integrable (fun k => f k a)) {p q : ℕ} (s : Spins p) (t : Spins q) :
    ∀ᵐ z ∂((volume : Measure (Position p)).prod (volume : Measure (Position q))),
      nearbyPort x hV p q (Fin.append s t) (x.F.expVec f) (positionAppend p q z) =
        positionCoord x s (x.F.expVec (V.indicator f)) z.1 *
          positionCoord x t (x.F.expVec (Vᶜ.indicator f)) z.2 := by
  let F := Fin.append (fun i k => V.indicator f k (s i)) (fun i k => Vᶜ.indicator f k (t i))
  have hF (i : Fin (p+q)) : Integrable (F i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [F, Fin.append_left] using component_integrable hV hI (s j)
    · intro j
      simpa only [F, Fin.append_right] using component_integrable hV.compl hI (t j)
  let a := (Real.sqrt p.factorial : ℂ)⁻¹ * (Real.sqrt q.factorial : ℂ)⁻¹
  let u := nearbyPort x hV p q (Fin.append s t) (x.F.expVec f)
  have hu : (𝓕 u : Lp ℂ 2 (volume : Measure (Position (p+q)))) =ᵐ[volume]
      fun z => a * ∏ i, F i (toShell z i) := by
    refine (nearbyPort_ae x hV p q (Fin.append s t) (x.F.expVec f)).trans ?_
    filter_upwards [(toShell_preserving (p+q)).quasiMeasurePreserving.ae
      (x.F.exponential f hf (p+q))] with z hz
    refine Eq.trans ?_ (nearbyLabel V s t f (toShell z))
    by_cases h : toShell z ∈ trialActivePattern V (trialAnnularPattern p q)
    · rw [indicator_of_mem h, indicator_of_mem h, hz]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hFront : Amplitude (V.indicator f) := by
    simpa only [compl_compl] using amplitude_offBand hV.compl hf
  have hLeft := nearbyCoord_coherent x s hFront (component_integrable hV hI)
  have hRight := nearbyCoord_coherent x t (amplitude_offBand hV hf) (component_integrable hV.compl hI)
  filter_upwards [(positionAppend_preserving p q).quasiMeasurePreserving.ae
    (nearbyFourier_product u a F hF hu),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Position q)))).ae hLeft,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Position p)))).ae hRight]
    with z hAll hA hB
  change u (positionAppend p q z) = _
  rw [hAll, hA, hB, Fin.prod_univ_add, positionAppend_shell]
  simp only [F, Fin.append_left, Fin.append_right, a]
  ring

theorem nearbyPattern_coherent (g : Bump) (D : ℝ) (p q : ℕ) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v)
    (hui : ∀ a, Integrable (fun k => u k a)) (hvi : ∀ a, Integrable (fun k => v k a)) :
    ⟪x.F.expVec u, nearbyPattern x hV g D p q (x.F.expVec v)⟫_ℂ =
      ⟪x.F.expVec (V.indicator u), nearbySector x g p D (x.F.expVec (V.indicator v))⟫_ℂ *
      ⟪x.F.expVec (Vᶜ.indicator u), x.F.number.P {(q : ℝ)} (x.F.expVec (Vᶜ.indicator v))⟫_ℂ := by
  simp only [nearbyPattern, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
    ContinuousLinearMap.adjoint_inner_right]
  exact nearbyProduct_form x g D (fun i => nearbyPort x hV p q i (x.F.expVec u))
    (fun i => nearbyPort x hV p q i (x.F.expVec v)) _ _ _ _
    (nearbyPort_product x hV hu hui) (nearbyPort_product x hV hv hvi)

end QG.Scalar.Integration.RegisteredNearby
