import QG.Scalar.Fields.Newton.Readings.HighEnergyEndpoint
import QG.Scalar.Fields.Newton.Readings.HighTangentTest
import QG.Scalar.Fields.Newton.Readings.HighTangentPrefix
import QG.Scalar.Fields.Newton.Readings.HighSymplecticEstimate

/-! The signed tangent estimate on physical amplitudes from the symmetrizer on ordinary
energy, `sp:II:dy:commutator`. -/

noncomputable section

open Filter Set
open MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Canonical.BH.RegularFlow
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem high_differential_prefix {t r : ℝ} {R : ℝ → ValidAmp → Amp}
    (h : BroadDifferential (uIcc 0 t) R) (hr : r ∈ uIcc 0 t) :
    BroadDifferential (uIcc 0 r) R := by
  have hSub : uIcc 0 r ⊆ uIcc 0 t := uIcc_subset_uIcc_left hr
  refine ⟨?_,fun s hs => h.symmetry s (hSub hs)⟩
  intro x hx
  let clamp : ℝ → uIcc 0 r := projIcc (min 0 r) (max 0 r) min_le_max
  let z (s : ℝ) := x (clamp s)
  have he (s : ℝ) (hs : s ∈ uIcc 0 r) : z s = x s :=
    congrArg x (congrArg Subtype.val (projIcc_of_mem _ hs))
  have hc : Continuous (fun s => ampLp (z s).val) :=
    hx.comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc : Continuous clamp)) (fun s => (clamp s).2)
  have hR := h.curve z hc.continuousOn
  refine ⟨fun s hs => ?_,fun s hs m => ?_,(hR.continuous.mono hSub).congr ?_,
    fun m => ((hR.continuousWeighted m).mono hSub).congr ?_⟩
  · rw [← he s hs]
    exact hR.valid s (hSub hs)
  · rw [← he s hs]
    exact hR.weighted s (hSub hs) m
  · intro s hs
    simp only [he s hs]
  · intro s hs
    simp only [he s hs]

/-- The inverse has a uniform bound. Its change on any one smooth
energy label only uses the variation on the freely rotated label. -/
theorem high_tangent_control (c : Constants) {t : ℝ} {p rate : ℝ → ℝ}
    {R : ℝ → ValidAmp → Amp} {K : ℝ → amplitudeSpace →L[ℝ] amplitudeSpace}
    {S : ℝ → Amp → Amp} (hp : ∀ s ∈ uIcc 0 t, HasDerivAt p (rate s) s)
    (hR : BroadDifferential (uIcc 0 t) R)
    (hK : ∀ s ∈ uIcc 0 t, ∀ x : ValidAmp, (K s (amplitudePoint x.2)).1 =
      ampLp ((-1 / c.hbar : ℝ) • highFlightDirection (p s) (R s) x))
    (hS : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (S s x))
    (hEq : ∀ s ∈ uIcc 0 t, ∀ x, ∀ hx : AmpCore c x, QG.Scalar.Laboratory.newtonSignedLabel c (S s x) =ᵐ[volume]
      rate s • QG.Scalar.Laboratory.newtonSignedLabel c x + R s ⟨toAmp c x, hx.2⟩)
    {δ : ℝ} (hd : 0 ≤ δ) (hSize : 4 * |t| * δ ≤ 1)
    (hNear : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x →
      normAmp (S s x - x) ≤ 1 / 4 * normAmp x)
    (hSym : ∀ s ∈ uIcc 0 t, ∀ x y, SmoothEnergy x → SmoothEnergy y →
      (pairAmp (S s x) y).re = (pairAmp x (S s y)).re)
    (hD : ∀ s ∈ uIcc 0 t, ∀ z : ℝ → Amp, (∀ q, SmoothEnergy (z q)) →
      let v := vectorField (S s (z s))
      HasDerivAt (fun q => ampLp (z q)) (ampLp v) s →
        ∃ w : Amp, Amplitude w ∧ normAmp w ≤ δ * normAmp (z s) ∧
          HasDerivAt (fun q => ampLp (S q (z q))) (ampLp (S s v) + ampLp w) s)
    (hSkew : ∀ s ∈ uIcc 0 t, ∀ u v, (⟪u, K s v⟫_ℂ).im = (⟪v, K s u⟫_ℂ).im)
    {T : amplitudeSpace ≃L[ℝ] amplitudeSpace}
    (hT : ∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v t = T u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ s ∈ uIcc 0 t, ‖K s‖ ≤ M)
    (hCont : ∀ u, ContinuousOn (fun s => K s u) (uIcc 0 t)) :
    ‖T.symm.toContinuousLinearMap‖ ≤ 2 ∧
      ∀ y, ∀ hy : AmpCore c y, ∀ ε ≥ (0:ℝ),
        (∀ s ∈ uIcc 0 t, let z := freeFlight (p s) y
          xNorm 1 (S s z - rate s • z) ≤ ε) →
        ‖T.symm (amplitudePoint hy.2) - amplitudePoint hy.2‖ ≤
          |t| * 2 * (|-1/c.hbar| * Real.sqrt c.hbar * ε) := by
  have hPrefix (r : ℝ) (hr : r ∈ uIcc 0 t) (U : amplitudeSpace ≃L[ℝ] amplitudeSpace)
      (hU : ∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v r = U u ∧
        ∀ s ∈ uIcc 0 r, HasDerivAt v (K s (v s)) s) :
      ‖U.toContinuousLinearMap‖ ≤ 2 := by
    have hSub : uIcc 0 r ⊆ uIcc 0 t := uIcc_subset_uIcc_left hr
    have hAbs : |r| ≤ |t| := by
      rcases mem_uIcc.mp hr with ⟨hr₀,hrt⟩ | ⟨htr,hr₀⟩
      · exact (abs_of_nonneg hr₀).le.trans (hrt.trans (le_abs_self _))
      · exact (abs_of_nonpos hr₀).le.trans ((neg_le_neg htr).trans (neg_le_abs _))
    have hSize' : 4 * |r| * δ ≤ 1 := le_trans (by gcongr) hSize
    exact high_energy_endpoint c (fun s hs => hp s (hSub hs)) (high_differential_prefix hR hr)
      (fun s hs => hK s (hSub hs)) (fun s hs => hS s (hSub hs)) (fun s hs => hEq s (hSub hs))
      hd hSize' (fun s hs => hNear s (hSub hs)) (fun s hs => hSym s (hSub hs))
      (fun s hs => hD s (hSub hs)) (fun s hs => hSkew s (hSub hs)) hU
  have hPaths (x : amplitudeSpace) : ∃ v : ℝ → amplitudeSpace, v 0 = x ∧ v t = T x ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s ∧ ‖v s‖ ≤ 2 * ‖x‖ := by
    obtain ⟨v,hv₀,hvt,hv⟩ := hT x
    refine ⟨v,hv₀,hvt,fun s hs => ⟨hv s hs,?_⟩⟩
    simpa only [hv₀] using high_tangent_prefix hM hBound hCont hPrefix hv s hs
  have hCancel (s : ℝ) (hs : s ∈ uIcc 0 t) (x y : amplitudeSpace) :
      (⟪K s x,y⟫_ℂ).im + (⟪x,K s y⟫_ℂ).im = 0 := by
    have hFlip : (⟪K s x,y⟫_ℂ).im = -(⟪y,K s x⟫_ℂ).im :=
      inner_im_symm (𝕜 := ℂ) (K s x) y
    rw [hFlip,hSkew s hs,neg_add_cancel]
  have hTest := fun {u : amplitudeSpace} {d : ℝ} (hd : 0 ≤ d)
      (h : ∀ s ∈ uIcc 0 t, ‖K s u‖ ≤ d) =>
    high_symplectic_estimate (by norm_num : (0:ℝ) ≤ 2) hd (broad_tangent_symplectic hT hSkew)
      hCancel hPaths h
  refine ⟨(hTest (u := 0) le_rfl (fun _ _ => by simp)).1,?_⟩
  intro y hy ε hε hSmall
  refine (hTest (u := amplitudePoint hy.2) (by positivity) ?_).2
  intro s hs
  let z := freeFlight (p s) y
  obtain ⟨hz,he,_⟩ := high_flight_core c (p s) hy
  have hRz := hEq s hs z hz
  have hInput : (⟨toAmp c z,hz.2⟩ : ValidAmp) =
      ⟨freeFlight (p s) (toAmp c y),freeFlight_valid _ hy.2⟩ := Subtype.ext he
  rw [hInput] at hRz
  change ‖(K s (amplitudePoint hy.2)).1‖ ≤ _
  rw [hK s hs ⟨_,hy.2⟩]
  exact high_tangent_test c (x := ⟨_,hy.2⟩) (hz.1 1) (hS s hs z hz.1 1) hRz (hSmall s hs)

end QG.Scalar.Fields
