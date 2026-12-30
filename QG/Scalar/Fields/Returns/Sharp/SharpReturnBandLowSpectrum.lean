import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEnclosure
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLowSpectrum

/-! Low true spectrum of the exact first-kick remainder, using the
constructed band-count truncations as tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Recognition QG.Spectral QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- At fixed kick label, the cutoff used in the low-spectrum estimate is
uniform in the packet family and in its incident scale. Only the actual
late-block annihilation and the homogeneous principal comparison are used
after the support and energy enclosure of the count truncation. -/
theorem sharpReturn_true_lowSpectrum_of_bandCount (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ s : ℝ} (hδ : 0 < δ)
    (hsδ : s < δ) (hsSmall : s < δ^2/2) (hsOne : s ≤ 1)
    {V : Set Space3} (hV : MeasurableSet V)
    (hVband : ∀ k ∈ V, frequency c k ∈ Icc δ 1) {g : Amp} (hg : Amplitude g)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) (hgTT : ∀ᵐ k ∂volume, g k sc = 0)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l atTop) (v : ι → x.H.E)
    (hB : x.D.energy.nonnegative) {q r C d : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hslack : q < 5*r/3) (hC : 0 ≤ C) (hd : 0 < d)
    (hCompare : ∀ u z, Graph (x.F.energy.power q) u z →
      x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖))
    (hRows : ∀ᶠ i in l, ‖v i‖ = 1 ∧
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        (∀ j, frequency c (k j) ≤ s) ∧ d*(a i)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    (hLate : ∀ u : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n u k σ ≠ 0 →
        sharpSpectator c δ k σ ∧ ∀ j, frequency c (k j) ≤ 1) → ∀ j, D.Q j u = 0) :
    let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
    let β := Real.exp (-(normAmp g)^2/2)
    Tendsto (fun i => ‖x.D.energy.P (Iic (2*(c.mass*a i)))
      (x.J (S.displacement g (v i) - (β : ℂ) • v i))‖) l (𝓝 0) := by
  let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
  let β := Real.exp (-(normAmp g)^2/2)
  let ξ (i : ι) := S.displacement g (v i) - (β : ℂ) • v i
  change Tendsto (fun i => ‖x.D.energy.P (Iic (2*(c.mass*a i))) (x.J (ξ i))‖) l (𝓝 0)
  apply sharpReturn_true_lowSpectrum_of_enclosure hAssigned A E hδ ha (fun i => x.J (ξ i))
    hB hq hr hslack hC hd hCompare
  intro ε hε
  obtain ⟨N,hN⟩ := sharpReturn_bandCount_enclosure c S hV hsδ hsSmall hsOne hVband hg hgV hgTT hε
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [hRows] with i hi
  let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (N:ℝ)) (S.displacement g (v i))
  obtain ⟨hError,hNorm,hSupport⟩ := hN (d := d*(a i)^(5/3 : ℝ)) hi.1 hi.2
  have he : ‖x.J (ξ i) - x.J y‖ = ‖ξ i - y‖ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
  refine ⟨y,hNorm,he.trans_le hError.le, hLate y (fun n => ?_),fun n => ?_⟩
  · exact (hSupport n).mono fun _ hk σ hn => ⟨(hk σ hn).1,(hk σ hn).2.1⟩
  · exact (hSupport n).mono fun _ hk σ hn => ⟨(hk σ hn).1,(hk σ hn).2.1,(hk σ hn).2.2.1⟩

end QG.Scalar.Fields
