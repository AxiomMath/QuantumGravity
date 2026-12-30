import QG.Scalar.Fields.Flight.Screen.FlightFrameRows

/-! Test the inverse correction rows on a single screened series. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set MeasureTheory ScalarModel Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped Matrix SchwartzMap

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Phase" => Space3 × Space3
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "Env" => 𝓢(Space3, ℂ)

/-- The local row estimate uses the polynomial envelopes, their Fourier
reading, and the screened amplitude at a single position and momentum. -/
def PilotGrazingLocalRows (n : ℕ) (S : ℕ × ℕ → ℝ) (l d M : ℝ) (k : ℕ)
    (order : ℕ → ℕ) (T : ℕ → ℝ) (y p : Space3) (a : List (Factor)) : Prop :=
  ∀ (Z : Mat) (q : ℕ → Component → Poly) (g : ℕ → Component → Env) (f : Component → Env),
    q 0 sc = 0 →
    (∀ i ≤ n, ∀ b, (∀ x : Space3, g i b x = pilotGrazingEval Z (q i b) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i b) ≤ S j) →
    (∀ b x, f b x = pilotGrazingSeries l y p Z q n b x) →
    (∀ b z, faceFlatComplexFourier (f b) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i b) (l⁻¹ • (z-l^2 • p))) →
    ∀ m : amplitudeSpace, Amplitude (frameRep m.val) →
    (∀ᵐ z ∂volume, frameRep m.val z = radialMeshFibreProjection z (fun b => faceFlatComplexFourier (f b) z)) →
    FlightFrameRows 8 l d M k order T y p a m f

/-- Read the local row estimate at an interior date of the series evolution
and enlarge the price without changing the two rows. -/
theorem PilotGrazingLocalRows.at_date {l Δ K : ℝ} {n r : ℕ} {S : ℕ × ℕ → ℝ}
    {y p : ℝ → Space3} {F : ℝ → Phase → ℂ} {G : ℝ → Component → Component → Phase → ℂ}
    {Z : ℝ → Mat} {z : Amp} {u : ℕ → Component → Poly} {f₀ : Component → Env}
    {q : ℝ → ℕ → Component → Poly} {m w : ℝ → amplitudeSpace}
    {t d M E : ℝ} {k : ℕ} {order : ℕ → ℕ} {T : ℕ → ℝ} {a : List (Factor)}
    (h : PilotGrazingLocalRows (2*r) S l d M k order T (y t) (p t) a)
    (ev : PilotGrazingSeriesEvolution l Δ K n r S y p F G Z z u f₀ q m w)
    (ht : |t| < Δ) (hM : M ≤ E) :
    ∀ f : Component → Env, (∀ j x, f j x = pilotGrazingSeries l (y t) (p t) (Z t) (q t) (2*r) j x) →
      FlightFrameRows 8 l d E k order T (y t) (p t) a (m t) f := by
  intro f hf
  have hDate : t ∈ Ioo (-Δ) Δ := abs_lt.mp ht
  obtain ⟨_,_,g,f',_,_,_,hg,hf',hFourier,_,hm,_,hProjected,_,_,_⟩ := ev.2.2 t hDate
  have hEq : f = f' := by
    funext b
    apply SchwartzMap.ext
    intro x
    exact (hf b x).trans (hf' b x).symm
  subst f'
  obtain ⟨R,D,v,hR,hD,hFit,hRead⟩ :=
    h (Z t) (q t) g f (ev.2.1 t (Ioo_subset_Icc_self hDate)) hg hf hFourier (m t) hm hProjected
  refine ⟨R,D,v,hR,hD,hFit.trans ?_,hRead⟩
  exact mul_le_mul_of_nonneg_right hM ((show Even ((8 : ℕ) + 2) by decide).pow_nonneg _)

end QG.Scalar.Measurements.Stations
