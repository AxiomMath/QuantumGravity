import QG.Cutoffs.Before

/-! The true shifted law and its displaced vacuum on one untruncated
site. This construction precedes any use of the regulator at infinity. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ} {hh : 0 < hbar} {B : Resolution g s}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {P : Expansion (g+s)}

/-- Graph of the subtracted energy on the displaced vacuum. -/
def DisplacedImages {ι : Type} (l : Filter ι) (A : ι → ScalarModel.Oscillator H hbar g s)
    (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) : Prop :=
  ∀ z, ∃ y : ι → H.E, ∃ w,
    (∀ᶠ i in l, Graph (A i).dyn.energy.operator (disp hh B U z (A i).dyn.S.vacuum) (y i)) ∧
    Tendsto y l (𝓝 w)

structure EntireModel (B : Resolution g s) (R : RadialTests hh U P)
    (r : CorePoly (g+s)) (A : ScalarModel.Oscillator H hbar g s) : Prop where
  axes : A.B = B
  coord : A.coord = U
  graph : HermiteClosure hh U (P.action hh U) A.raw
  domain : A.raw.domain = R.model.domain
  compact : IsCompactOperator (resolvent A)
  phase : Oriented A.dyn (core hh U r)
  displaced : ∀ z, A.dyn.displaced z ∈ A.raw.domain

variable {ι : Type} {l : Filter ι} [l.NeBot] {A : ι → ScalarModel.Oscillator H hbar g s}
    {κ Δ : ℝ} {r : CorePoly (g+s)} {v : H.E} {b : ℝ}

theorem DisplacedImages.mem (hd : DisplacedImages l A hh B U)
    {L : CorePoly (g+s) →ₗ[ℂ] H.E} {T : PartialOp H}
    (h : OnPolynomials l A hh U L) (hc : HermiteClosure hh U L T)
    (hs : IsSelfAdjoint T) (hv : Tendsto (fun i => (A i).dyn.S.vacuum) l (𝓝 v))
    (hb : Tendsto (fun i => (A i).bottom) l (𝓝 b)) (z : Label) :
    disp hh B U z v ∈ T.domain := by
  obtain ⟨_,_,hg,hy⟩ := hd z
  have hx := ((disp hh B U z).continuous.tendsto _).comp hv
  exact (h.closedLimit hc hs (hg.mono fun i hi => ((A i).shifted _ _).mp hi)
    hx (hy.add (hb.smul hx))).choose

/-- Compare the core first, then recover the actual minimum and its
shifted PVM. The finite floors and the trial fix the phase uniquely. -/
theorem RadialTests.install (R : RadialTests hh U P) (hn : 0 < g+s)
    (h : OnPolynomials l A hh U (P.action hh U))
    (ht : ∀ᶠ i in l, Trial (A i) (core hh U r) κ Δ ∧ Oriented (A i).dyn (core hh U r))
    (hv : Tendsto (fun i => (A i).dyn.S.vacuum) l (𝓝 v))
    (hd : DisplacedImages l A hh B U) :
    ∃ M, EntireModel B R r M := by
  obtain ⟨T,hdom,hs,hc,_,_,_,hk,hi⟩ := R.close hn
  obtain ⟨b,hb⟩ := h.bottom (ht.mono fun _ h => h.1) hv
  have hg : Graph T v (b • v) :=
    h.closedLimit hc hs (.of_forall fun i => (A i).attained) hv (hb.smul hv)
  have hl := h.lower hc hb
  have hunit : ‖v‖ = 1 := tendsto_nhds_unique hv.norm
    (tendsto_const_nhds.congr fun _ => (vacuumNorm _).symm)
  obtain ⟨F,hF,_,_⟩ := spectrumOfCompact hs hi hk
  let E := addSpectrum F (-b)
  have hp : E.nonnegative := (subtractNonnegative F b).mpr (by rwa [hF])
  have he (x y : H.E) : Graph E.operator x y ↔ Graph T x (y + b • x) := by
    have e := addSpectrumGraph F (-b) x (y + b • x)
    rwa [neg_smul, add_neg_cancel_right, hF] at e
  have hdisp := hd.mem h hc hs hv hb
  let M := Oscillator.install hh B U E hp v hunit T b hs
    (fun x => hl _ _ ⟨x.property,rfl⟩) hg he hdisp
  exact ⟨M,rfl,rfl,hc,hdom,oscillatorCompact M hi hk,
    h.orientation (B := M) (ht.mono fun _ h => h.1) hv hc rfl (ht.mono fun _ h => h.2) hb,
    hdisp⟩

end QG.Cutoffs
