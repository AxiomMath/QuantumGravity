import QG.Scalar.Fields.Returns.Sharp.SharpReturnAnnularTable
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalModeSupport
import QG.Scalar.Fields.Returns.Sharp.SharpEmissionEnclosure
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSlack

/-! The finite-count closing test has an annular leg of either spin.
At large incident occupation it excludes the assigned rows and every
vacancy; the full old late heads carry a separate placement hypothesis. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson
open QG.Canonical.BindingRanges Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {T : QG.Canonical.BH.IdleLaw.Table B}
  {M : Body.Assignment f p} {D : QG.Canonical.BH.IdleLaw.Placement M T}
  {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- A high-occupation soft packet containing an annular leg avoids the
table and every vacancy, including when the annular leg is scalar.
The old late heads must be excluded in their placed coordinates. -/
theorem sharpReturn_annular_finalMap_eq_stopped (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ {v : x.H.E},
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        N ≤ (n:ℝ) ∧ (∃ j, δ ≤ frequency c (k j)) ∧ (∀ j, frequency c (k j) ≤ 1)) →
      (∀ j, D.Q j v = 0) →
      f.finalMap v = f.stopped v ∧ f.stopped v = f.particle (f.regular (f.placement v)) := by
  obtain ⟨N,hN⟩ := sharpReturn_annularTable_annihilation M (e := 1) hδ
  refine ⟨max N 7,fun {v} hv hLate => ?_⟩
  have hP := hN (fun n => (hv n).mono fun _ h σ hn => by
    obtain ⟨hc,⟨j,hj⟩,he⟩ := h σ hn
    exact ⟨(le_max_left _ _).trans hc,j,hj,he j⟩)
  have hcount (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → 6 < n :=
    (hv n).mono fun _ h σ hn => by
      have hc : (7:ℝ) ≤ (n:ℝ) := (le_max_right _ _).trans (h σ hn).1
      exact_mod_cast (show (6:ℝ) < (n:ℝ) from (by norm_num : (6:ℝ) < 7).trans_le hc)
  obtain ⟨hb,ho,he,hr⟩ := final_factors_fixed_of_table_vacancy A E hP
    (inner_eq_zero_of_vacancy_count hcount)
    (fun n => (hv n).mono fun _ h σ hn => (h σ hn).2.2) hLate
  simp only [Factors.finalMap, Factors.stopped, LinearIsometryEquiv.trans_apply,
    he, ho, hr, hb, and_self]

/-- The same finite annular-count projection retains the full frequency
and free-energy bounds and gives the three principal factors on the
physical spectral coordinate, conditional on the old late heads. -/
theorem sharpReturn_localKick_annular_enclosure (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ {V : Set Space3} (hV : MeasurableSet V)
      (_hVband : ∀ k ∈ V, frequency c k ∈ Icc δ 1) (U : Unitary x.H x.H),
      let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
      (∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) → ∀ v,
        U (S.displacement g v) = S.displacement g (U v)) →
      ∀ {v : x.H.E} {d r : ℝ} (K : ℕ),
        (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
          (∀ j, k j ∉ V ∧ frequency c (k j) ≤ 1) ∧
            (n:ℝ) ∈ Icc N r ∧ d ≤ (freeTotal c.hbar k).1) →
      let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ)) (U v)
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n y k σ ≠ 0 →
        (n:ℝ) ∈ Icc N (r+K) ∧ (∃ j, δ ≤ frequency c (k j)) ∧
        (∀ j, frequency c (k j) ≤ 1) ∧ d ≤ (freeTotal c.hbar k).1) ∧
      ((∀ j, D.Q j y = 0) →
        x.energyMap (x.J y) = f.radial (f.regular (f.placement y))) := by
  obtain ⟨N,hN⟩ := sharpReturn_annular_finalMap_eq_stopped A E hδ
  refine ⟨N,?_⟩
  intro V hV hVband U S hU v d r K hv y
  have hCount := sharpReturn_localKick_count_enclosure S hV U hU
    (fun n => (hv n).mono fun _ h σ hn => ⟨fun j => ((h σ hn).1 j).1,(h σ hn).2.1⟩) K
  have hFreq := sharpReturn_localKick_frequency_energy c S hV
    (fun k hk => (hVband k hk).2) U hU
    (fun n => (hv n).mono fun _ h σ hn => ⟨(h σ hn).1,(h σ hn).2.2⟩) K
  have hOut (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, x.F.wave n y k σ ≠ 0 →
      (n:ℝ) ∈ Icc N (r+K) ∧ (∃ j, δ ≤ frequency c (k j)) ∧
      (∀ j, frequency c (k j) ≤ 1) ∧ d ≤ (freeTotal c.hbar k).1 := by
    filter_upwards [hCount n,hFreq n] with k hc hf σ hn
    obtain ⟨⟨j,hj⟩,hnr⟩ := hc σ hn
    exact ⟨hnr,⟨j,(hVband (k j) hj).1⟩,(hf σ hn).1,(hf σ hn).2⟩
  refine ⟨hOut, fun hLate => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN (fun n => (hOut n).mono fun _ h σ hn =>
    ⟨(h σ hn).1.1,(h σ hn).2.1,(h σ hn).2.2.1⟩) hLate
  rw [hAssigned.1,hAssigned.2.1,h₁,h₂,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- On the exact bounded-annular-count closing test, the principal
homogeneous comparison gives the inverse true-energy price. The old
late-head premise remains on that same projected packet. -/
theorem sharpReturn_localKick_annular_inversePower (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ {V : Set Space3} (hV : MeasurableSet V)
      (_hVband : ∀ k ∈ V, frequency c k ∈ Icc δ 1) (U : Unitary x.H x.H),
      let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
      (∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) → ∀ v,
        U (S.displacement g v) = S.displacement g (U v)) →
      ∀ {v : x.H.E} {a d R q r C : ℝ} (K : ℕ), 0 < a → 0 < d → 0 ≤ q → 0 ≤ r → 0 ≤ C →
        (∀ u z, Graph (x.F.energy.power q) u z →
          x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖)) →
        (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
          (∀ j, k j ∉ V ∧ frequency c (k j) ≤ 1) ∧
          (n:ℝ) ∈ Icc N R ∧ d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) →
      let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ)) (U v)
      (∀ j, D.Q j y = 0) →
      x.D.energy.graphBound (-q) (x.J y) (C*d^(-r)*a^(-(5*r/3))*‖y‖) := by
  obtain ⟨N,hN⟩ := sharpReturn_localKick_annular_enclosure hAssigned A E hδ
  refine ⟨N,?_⟩
  intro V hV hVband U S hU v a d R q r C K ha hd hq hr hC hCompare hv y hLate
  obtain ⟨hOut,hMap⟩ := hN hV hVband U hU K hv
  have hTransport : Transported x.D.energy x.F.energy x.energyMap := by
    intro X hX u
    rw [x.C.energy X hX, x.F.totalEnergy X hX]
    exact x.Q.charges _ (measurable_fst hX) u
  let W := (f.placement.trans f.regular).trans f.radial
  have hW : W y = x.energyMap (x.J y) := (hMap hLate).symm
  obtain ⟨z,hz,hzn⟩ := sharp_physical_inversePower_price_of_loss
    x.F.energy (QG.Boson.freeOrbit x.F c.quantum).positive W hr hq hC ha hd hCompare
      (fun n => (hOut n).mono fun _ h σ hn => (h σ hn).2.2.2)
  refine ⟨x.energyMap.symm z,?_ ,by simpa only [LinearIsometryEquiv.norm_map] using hzn⟩
  apply (transportPower hTransport (-q) _ _).mpr
  rw [← hW,LinearIsometryEquiv.apply_symm_apply]
  exact hz

end QG.Scalar.Fields
