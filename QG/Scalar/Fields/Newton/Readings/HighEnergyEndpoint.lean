import QG.Scalar.Fields.Newton.Readings.HighEnergyOrbit
import QG.Scalar.Fields.Newton.Readings.HighEnergyRate
import QG.Scalar.Fields.Newton.Readings.HighEnergyTransfer
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentControl

/-! A uniform endpoint bound from the symmetrized energy on the lifted orbit. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The energy estimate in both directions bounds the full symplectic tangent map. -/
theorem high_energy_endpoint (c : Constants) {t : ℝ} {p rate : ℝ → ℝ}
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
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s) :
    ‖T.toContinuousLinearMap‖ ≤ 2 := by
  have hLift {v : ℝ → amplitudeSpace} (hv : ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s)
      {r s : ℝ} (hr : r ∈ uIcc 0 t) (hs : s ∈ uIcc 0 t)
      {y : Amp} (hy : AmpCore c y) (hi : v r = amplitudePoint hy.2) :
      ∃ z : Amp, ∃ hz : AmpCore c z, v s = amplitudePoint hz.2 ∧ normAmp z ≤ 2 * normAmp y := by
    obtain ⟨z, hz, hAnchor, hOrbit⟩ := high_energy_orbit c hr hp hR hK hS hEq hv hy hi
    let q (u : ℝ) := freeFlight (p u) (z u)
    have hq (u : ℝ) : SmoothEnergy (q u) := (high_flight_core c (p u) (hz u)).1.1
    have hColumn (u : ℝ) (hu : u ∈ uIcc 0 t) :
        let v := vectorField (S u (q u))
        HasDerivAt (fun a => ampLp (q a)) (ampLp v) u ∧
          ∃ w : Amp, Amplitude w ∧ normAmp w ≤ δ * normAmp (q u) ∧
            HasDerivAt (fun a => ampLp (S a (q a))) (ampLp (S u v) + ampLp w) u :=
      ⟨(hOrbit u hu).2, hD u hu q hq (hOrbit u hu).2⟩
    have hBound := high_energy_rate hd hSize hq hS hNear hSym hColumn r s hr hs
    have hNorm (u : ℝ) : normAmp (q u) = normAmp (z u) :=
      (high_flight_core c (p u) (hz u)).2.2
    rw [hNorm s, hNorm r, hAnchor] at hBound
    exact ⟨z s, hz s, (hOrbit s hs).1, hBound⟩
  refine high_energy_transfer c (C := 2) (by norm_num) (broad_tangent_symplectic hT hSkew) ?_ ?_
  · intro y hy
    obtain ⟨v, hStart, hEnd, hv⟩ := hT (amplitudePoint hy.2)
    obtain ⟨z, hz, he, hNorm⟩ := hLift hv left_mem_uIcc right_mem_uIcc hy hStart
    exact ⟨z, hz, hEnd.symm.trans he, hNorm⟩
  · intro y hy
    obtain ⟨v, hStart, hEnd, hv⟩ := hT (T.symm (amplitudePoint hy.2))
    rw [T.apply_symm_apply] at hEnd
    obtain ⟨z, hz, he, hNorm⟩ := hLift hv right_mem_uIcc left_mem_uIcc hy hEnd
    exact ⟨z, hz, hStart.symm.trans he, hNorm⟩

end QG.Scalar.Fields
