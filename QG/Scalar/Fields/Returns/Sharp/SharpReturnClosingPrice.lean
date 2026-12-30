import QG.Scalar.Fields.Returns.Sharp.SharpReturnClosingRows
import QG.Scalar.Fields.Returns.Sharp.SharpReturnAnnularEnclosure
import QG.Scalar.Fields.Returns.Sharp.SharpLateClockSupport
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! Price the bounded annular projection of the actual closing kick, using
the inverse-placement support of the full old late-clock range. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Recognition QG.Spectral QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {T : QG.Canonical.BH.IdleLaw.Table B}
  {M : Body.Assignment f p} {D : QG.Canonical.BH.IdleLaw.Placement M T}
  {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- The same packet that meets the finite-count closing test pays the
principal inverse energy price. The full late-clock support is on the
inverse placement of the old block, with the binding applied separately. -/
theorem sharpReturn_closing_price_of_support (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ fraction d : ℝ}
    (hδ : 0 < δ) (hfrac : 0 < fraction) (hd : 0 < d)
    (hLate : LateClockSourceSupport B.clock fraction)
    {q r C : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCompare : ∀ u z, Graph (x.F.energy.power q) u z →
      x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖)) :
    ∃ N : ℝ, ∀ {v : x.H.E} {a : ℝ}, 0 < a → 1 < fraction * (d*a^(5/3 : ℝ)/c.mass) →
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        N ≤ (n:ℝ) ∧ (∃ j, δ ≤ frequency c (k j)) ∧
        (∀ j, frequency c (k j) ≤ 1) ∧ d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) →
      x.D.energy.graphBound (-q) (x.J v) (C*d^(-r)*a^(-(5*r/3))*‖v‖) := by
  obtain ⟨Ntable,hTable⟩ := sharpReturn_annularTable_annihilation M (e := 1) hδ
  obtain ⟨Nmap,hMap⟩ := sharpReturn_annular_finalMap_eq_stopped A E hδ
  refine ⟨max (max Ntable Nmap) 7, fun {v a} ha hgap hv => ?_⟩
  have hP := hTable (v := v) (fun n => (hv n).mono fun k h σ hs => by
    obtain ⟨hn,⟨j,hj⟩,hcap,_⟩ := h σ hs
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hn),j,hj,hcap j⟩)
  have hCount (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → 6 < n :=
    (hv n).mono fun _ h σ hs => by
      have hn : (7:ℝ) ≤ (n:ℝ) := (le_max_right _ _).trans (h σ hs).1
      exact_mod_cast (show (6:ℝ) < (n:ℝ) from (by norm_num : (6:ℝ) < 7).trans_le hn)
  have hBinding := (binding_fixed_of_table_vacancy A hP (inner_eq_zero_of_vacancy_count hCount)).1
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hZero : ∀ j, D.Q j v = 0 := by
    apply sharp_late_zero_of_source_support hfrac hgap hLate hBinding
    intro n
    filter_upwards [hv n] with k h σ hs
    have he := freeTotal_div_mass c k
    change (freeTotal c.hbar k).1 / c.mass = Body.energy c k at he
    rw [← he]
    exact ⟨(div_le_div_iff_of_pos_right hm).mpr (h σ hs).2.2.2, (h σ hs).2.2.1⟩
  obtain ⟨h₁,h₂⟩ := hMap (fun n => (hv n).mono fun _ h σ hs =>
    ⟨(le_max_right _ _).trans ((le_max_left _ _).trans (h σ hs).1), (h σ hs).2.1, (h σ hs).2.2.1⟩) hZero
  let W := (f.placement.trans f.regular).trans f.radial
  have hW : W v = x.energyMap (x.J v) := by
    rw [hAssigned.1,hAssigned.2.1,h₁,h₂]
    simp only [W,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  have hTransport : Transported x.D.energy x.F.energy x.energyMap := by
    intro X hX u
    rw [x.C.energy X hX, x.F.totalEnergy X hX]
    exact x.Q.charges _ (measurable_fst hX) u
  obtain ⟨z,hz,hzn⟩ := sharp_physical_inversePower_price_of_loss
    x.F.energy (QG.Boson.freeOrbit x.F c.quantum).positive W hr hq hC ha hd hCompare
      (fun n => (hv n).mono fun _ h σ hs => (h σ hs).2.2.2)
  refine ⟨x.energyMap.symm z,?_,by simpa only [LinearIsometryEquiv.norm_map] using hzn⟩
  apply (transportPower hTransport (-q) _ _).mpr
  rw [← hW,LinearIsometryEquiv.apply_symm_apply]
  exact hz

/-- Choose the normalized no-hard sequence in the actual compressed bins
before choosing the closing pulse. Its positive finite annular count has
a uniform lower norm and the inverse energy price on the same vector. -/
theorem sharpReturn_normalized_closing_inversePrice (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L)
    (shear : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    {fraction : ℝ} (hfrac : 0 < fraction) (hLate : LateClockSourceSupport B.clock fraction)
    {q r C : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCompare : ∀ u z, Graph (x.F.energy.power q) u z →
      x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖)) :
    ∃ e > (0:ℝ), ∃ d > (0:ℝ), ∃ v : ℕ → x.H.E,
      (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
        ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
        M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i) ∧
      (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
        ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
          n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) ∧
      ∀ (z : Label), commutingShift z = 0 → Annular (amplitude c.hbar z) →
        0 < normAmp (amplitude c.hbar z) → (∀ k, e ≤ ‖k‖ → amplitude c.hbar z k = 0) →
        (Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z))) →
      ∀ {scale : ℝ}, 1 ≤ scale → ∀ {strength : ℝ}, strength ≠ 0 →
      ∀ {I : Set ℝ}, IsCompact I → I.Nonempty → I ⊆ Ioi 0 →
      ∃ a₀ > (0:ℝ),
        let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
        ∃ hV : MeasurableSet V, ∃ K : ℕ, ∃ μ > (0:ℝ),
          SharpReturnAnnularTests S w z scale strength I V hV K μ ∧
          (∀ᶠ i : ℕ in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
            S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V) ∧
          let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
          ∀ᶠ i : ℕ in atTop, ∀ t ∈ I,
            let y := Q (x.J.symm (sharpReturnSecond w z scale strength t (x.J (v i))))
            let a : ℝ := (i:ℝ)^4
            μ ≤ ‖y‖ ∧
              x.D.energy.graphBound (-q) (x.J y) (C*d^(-r)*a^(-(5*r/3))*‖y‖) := by
  obtain ⟨e,he,d,hd,v,hIncident,hBounds,hClosing⟩ := sharpReturn_incident_and_closing_rows shear S basis hx w M
  refine ⟨e,he,d,hd,v,hIncident,hBounds,?_⟩
  intro z hz hAnn hnonzero hLabel hflight scale hscale strength hstrength I hI hne hpos
  obtain ⟨a₀,ha₀,hV,K,μ,hμ,hTests,hExterior,hRows⟩ :=
    hClosing z hz hAnn hnonzero hLabel hflight hscale hstrength hI hne hpos
  refine ⟨a₀,ha₀,hV,K,μ,hμ,hTests,hExterior,?_⟩
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨N,hPrice⟩ := sharpReturn_closing_price_of_support hAssigned A E
    (mul_pos hLength ha₀) hfrac hd hLate hq hr hC hCompare
  let a (i : ℕ) : ℝ := (i:ℝ)^4
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hEnergy : Tendsto (fun i => a i^(5/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (5/3:ℝ))).comp ha
  have hCap : ∀ᶠ i : ℕ in atTop, 1 < fraction * (d*a i^(5/3 : ℝ)/c.mass) := by
    filter_upwards [hEnergy.eventually_gt_atTop (c.mass/(fraction*d))] with i hi
    rw [show fraction * (d*a i^(5/3 : ℝ)/c.mass) =
      (a i^(5/3 : ℝ)*(fraction*d))/c.mass by ring]
    exact (lt_div_iff₀ hm).mpr (by simpa only [one_mul] using
      (div_lt_iff₀ (mul_pos hfrac hd)).mp hi)
  have hOcc : ∀ᶠ i : ℕ in atTop, N ≤ ((i^8+i^8+3 : ℕ):ℝ) := by
    have h := (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.eventually_ge_atTop N] with i hi
    push_cast
    change N ≤ (i:ℝ)^8 at hi
    linarith only [hi, show 0 ≤ (i:ℝ)^8 by positivity]
  dsimp only at hRows ⊢
  filter_upwards [hRows,ha.eventually_gt_atTop (0:ℝ),hCap,hOcc] with i hi hPos hGap hN t ht
  obtain ⟨hNormOut,hSupport⟩ := hi t ht
  refine ⟨hNormOut,hPrice hPos hGap ?_⟩
  intro n
  filter_upwards [hSupport n] with k hk σ hs
  obtain ⟨hn,hk⟩ := hk σ hs
  exact ⟨hN.trans hn.1,hk⟩

end QG.Scalar.Fields
