import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenPair
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenPhase
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

/-! The phase on the exterior factor cancels in both signed averages. -/

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private countSpectralPhase countConjugation countAverage_integrable
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private wickVertexDyadic_spectralPhase_inverse
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {V : Set Space3} {hV : MeasurableSet V}
  {D : ℝ} {T : Op completedHilbert}

private theorem signed_matrix (x y u v w z : completedHilbert.E)
    (h : ⟪x,T y⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,T z⟫_ℂ)
    (hRev : ⟪y,T x⟫_ℂ = ⟪w,u⟫_ℂ * ⟪z,T v⟫_ℂ) :
    ⟪x,(T + T.adjoint) y⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,(T + T.adjoint) z⟫_ℂ := by
  rw [add_apply, inner_add_right, add_apply, inner_add_right, mul_add,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, h]
  congr 1
  simpa only [map_mul, inner_conj_symm] using congrArg conj hRev

theorem NewtonHiddenPair.signed (h : NewtonHiddenPair c hV D T) :
    NewtonHiddenPair c hV D (T + T.adjoint) := by
  intro u v w z hu hv hw hz k l hk hl hvD hzD hx hy
  exact signed_matrix (T := T) _ _ u v w z (h hu hv hw hz hk hl hvD hzD hx hy)
    (h hw hz hu hv hl hk hzD hvD hy hx)

private theorem count_average_pair (A : Spectrum completedHilbert) (s : ℝ)
    (T : Op completedHilbert) {ψ : ℝ → ℂ} (hψ : Integrable ψ) (v z : completedHilbert.E) :
    ⟪v, relativeEntry_countAverage A s T hψ z⟫_ℂ =
      ∫ t, ψ t * ⟪countSpectralPhase A (-t/s) v, T (countSpectralPhase A (-t/s) z)⟫_ℂ := by
  have hi := (((innerSL ℂ v).restrictScalars ℝ).integral_comp_comm
    (countAverage_integrable A s T hψ z)).symm
  refine hi.trans (integral_congr_ae (ae_of_all _ ?_))
  intro t
  change ⟪v, ψ t • countConjugation A s T z t⟫_ℂ =
    ψ t * ⟪countSpectralPhase A (-t/s) v, T (countSpectralPhase A (-t/s) z)⟫_ℂ
  rw [inner_smul_right, countConjugation, neg_div, wickVertexDyadic_spectralPhase_inverse,
    wickVertexDyadic_spectralPhase_inverse]
  rw [← (countSpectralPhase A (t/s)).inner_map_map
    ((countSpectralPhase A (t/s)).symm v), LinearIsometryEquiv.apply_symm_apply]

private theorem count_average_factor (A : Spectrum completedHilbert) (s : ℝ)
    (T : Op completedHilbert) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (x y v z : completedHilbert.E) (a : ℂ)
    (h : ∀ t, let P := countSpectralPhase A t
      ⟪P x,T (P y)⟫_ℂ = a * ⟪P v,T (P z)⟫_ℂ) :
    ⟪x,relativeEntry_countAverage A s T hψ y⟫_ℂ =
      a * ⟪v,relativeEntry_countAverage A s T hψ z⟫_ℂ := by
  rw [count_average_pair, count_average_pair, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [h, mul_left_comm]

/-- Both averages preserve the spectator pairing on exactly the same clip.
The outside time phase can depend on the two full spectator vectors. -/
theorem NewtonHiddenPair.average (h : NewtonHiddenPair c hV D T)
    (A : Spectrum completedHilbert)
    (hA : A = (base c).F.energy ∨
      A = (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors)
    (s : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    NewtonHiddenPair c hV D (relativeEntry_countAverage A s T hψ) := by
  intro u v w z hu hv hw hz k l hk hl hvD hzD hx hy
  let E := (base c).F.energy.P (Iic D)
  let N := (base c).F.number
  refine count_average_factor A s T hψ (join hV hu hv) (join hV hw hz) v z ⟪u,w⟫_ℂ ?_
  intro t
  let P : Unitary (base c).H (base c).H := countSpectralPhase A t
  change ⟪P (join hV hu hv), T (P (join hV hw hz))⟫_ℂ = ⟪u,w⟫_ℂ * ⟪P v,T (P z)⟫_ℂ
  have count {a : (base c).H.E} {n : ℕ} (ha : N.P {(n : ℝ)} a = a) :
      N.P {(n : ℝ)} (P a) = P a :=
    ((newton_hidden_phase_project c A hA t a).1 n).trans (congrArg P ha)
  have energy {a : (base c).H.E} (ha : E a = a) : E (P a) = P a :=
    ((newton_hidden_phase_project c A hA t a).2 _ measurableSet_Iic).trans (congrArg P ha)
  obtain ⟨hu',hv',hx'⟩ := newton_hidden_phase_join c A hA hV t hu hv
  obtain ⟨hw',hz',hy'⟩ := newton_hidden_phase_join c A hA hV t hw hz
  change P (join hV hu hv) = join hV hu' hv' at hx'
  change P (join hV hw hz) = join hV hw' hz' at hy'
  rw [hx', hy']
  calc
    _ = ⟪P u,P w⟫_ℂ * ⟪P v,T (P z)⟫_ℂ :=
      h hu' hv' hw' hz' (count hk) (count hl) (energy hvD) (energy hzD)
        (by rw [← hx']; exact energy hx) (by rw [← hy']; exact energy hy)
    _ = _ := by rw [P.inner_map_map]

end QG.Scalar.Fields
