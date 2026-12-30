import QG.Scalar.Dynamics.Radiation.Counting.SharpReturns
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardPairing

/-! The unshifted Volume II row and its two finite-annulus companions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson QG.Spectral QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

private theorem sharpGuard_inverse_price (U : Unitary x.H x.H)
    {r q C d a : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hC : 0 ≤ C) (hd : 0 < d) (ha : 0 < a)
    (hU : ∀ u z, Graph (x.F.energy.power q) u z →
      x.F.energy.graphBound r (U.symm u) (C*‖z‖))
    {v : x.H.E} (hRead : x.energyMap (x.J v) = U v)
    (hEnergy : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) :
    x.D.energy.graphBound (-q) (x.J v) (C*d^(-r)*a^(-(5*r/3))*‖v‖) := by
  obtain ⟨u, hu, hNorm⟩ := sharp_physical_inversePower_price_of_loss x.F.energy
    (freeOrbit x.F c.quantum).positive U hr hq hC ha hd hU hEnergy
  refine ⟨x.energyMap.symm u, ?_, by simpa only [LinearIsometryEquiv.norm_map] using hNorm⟩
  apply (transportPower (sharpReturn_energy_transport x) (-q) _ _).mpr
  rw [hRead, LinearIsometryEquiv.apply_symm_apply]
  exact hu

private theorem sharpGuard_first_low
    (S : Sectors x.H) (hWave : x.F.wave = S.wave)
    (U : Unitary x.H x.H) (v : ℕ → x.H.E)
    {V : Set Space3} (hV : MeasurableSet V) {δ : ℝ} (hδ : 0 < δ)
    (hBand : ∀ k ∈ V, frequency c k ∈ Icc δ 1)
    {g : Amp} (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0)
    (hgTT : ∀ᵐ k ∂volume, g k sc = 0)
    {r C d : ℝ} (hr : 0 ≤ r) (hslack : 1 < 5*r/3) (hC : 0 ≤ C) (hd : 0 < d)
    (hU : ∀ u z, Graph (x.F.energy.power 1) u z →
      x.F.energy.graphBound r (U.symm u) (C*‖z‖))
    (hNorm : ∀ᶠ i in atTop, ‖v i‖ = 1)
    (hSoft : ∀ s > (0:ℝ), ∀ᶠ i : ℕ in atTop,
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 → ∀ j, frequency c (k j) ≤ s)
    (hEnergy : ∀ᶠ i : ℕ in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
      d*((i:ℝ)^4)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    (hRead : ∀ K : ℕ, let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
      ∀ᶠ i : ℕ in atTop, let y := Q (S.displacement g (v i))
        x.energyMap (x.J y) = U y) :
    let β := Real.exp (-(normAmp g)^2/2)
    Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4)))
      (x.J (S.displacement g (v i) - (β : ℂ) • v i))‖) atTop (𝓝 0) := by
  let β := Real.exp (-(normAmp g)^2/2)
  let ξ (i : ℕ) := x.J (S.displacement g (v i) - (β : ℂ) • v i)
  let a (i : ℕ) : ℝ := (i:ℝ)^4
  let s := min (δ/2) (min (δ^2/4) 1)
  have hs : 0 < s := lt_min (half_pos hδ) (lt_min (by positivity) one_pos)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsSmall : s < δ^2/2 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by
    nlinarith [sq_pos_of_pos hδ]))
  have hsOne : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hScale := (tendsto_const_mul_atTop_of_pos hm).mpr ha
  change Tendsto (fun i => ‖x.D.energy.P (Iic (2*(c.mass*a i))) (ξ i)‖) atTop (𝓝 0)
  apply sharpReturn_lowPart_tendsto_zero_of_approx x.D.energy
    (sharpReturn_trueEnergy_nonnegative x) hScale zero_le_one hslack ξ
  intro ε hε
  obtain ⟨K, hK⟩ := sharpReturn_bandCount_enclosure c S hV hsδ hsSmall hsOne hBand hg hgV hgTT hε
  refine ⟨C*d^(-r)*c.mass^(5*r/3), by positivity, ?_⟩
  filter_upwards [hNorm, hSoft s hs, hEnergy, hRead K, ha.eventually (eventually_gt_atTop (0:ℝ))]
    with i hi hs₀ hEi hRi hai
  let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ)) (S.displacement g (v i))
  obtain ⟨hErr, hNormY, hSupport⟩ := hK (d := d*(a i)^(5/3 : ℝ)) hi fun n => by
    filter_upwards [hs₀ n, hEi n] with k hk he σ hn
    exact ⟨hk σ hn, he σ hn⟩
  obtain ⟨u, hu, hNu⟩ := sharpGuard_inverse_price U hr zero_le_one hC hd hai hU hRi
    (fun n => by rw [hWave]; exact (hSupport n).mono fun _ h σ hn => (h σ hn).2.2.1)
  refine ⟨x.J y, u, ?_, hu, hNu.trans ?_⟩
  · simpa only [ξ, ← map_sub, LinearIsometryEquiv.norm_map] using hErr.le
  have hCancel : c.mass^(5*r/3) * c.mass^(-(5*r/3)) = 1 := by
    rw [← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero]
  calc
    _ ≤ C*d^(-r)*(a i)^(-(5*r/3)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hNormY
        (show 0 ≤ C*d^(-r)*(a i)^(-(5*r/3)) by positivity)
    _ = C*d^(-r)*c.mass^(5*r/3)*(c.mass*a i)^(-(5*r/3)) := by
      rw [Real.mul_rpow hm.le hai.le]
      calc
        _ = C*d^(-r)*(c.mass^(5*r/3)*c.mass^(-(5*r/3)))*(a i)^(-(5*r/3)) := by
          rw [hCancel, mul_one]
        _ = _ := by ring

private theorem sharpGuard_incident_price
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (v : ℕ → x.H.E)
    {n : ℕ} {p p' growth : ℝ} (hp : 0 ≤ p) (hp' : p ≤ p')
    (hUnscaled : ∃ C ≥ (0:ℝ), ∀ᶠ i : ℕ in atTop,
      x.F.energy.graphBound p' (x.J (v i)) (C*((i:ℝ)^4)^growth)) :
    ∃ C ≥ (0:ℝ), ∀ᶠ i : ℕ in atTop,
      x.F.energy.graphBound p ((x.F.scaling (sharpScale n)).symm (x.J (v i)))
        (C*((i:ℝ)^4)^growth) := by
  obtain ⟨C, hC, hC'⟩ := hUnscaled
  let K := (max 1 (sharpScale n))^p
  have hK : 0 ≤ K := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hScale : 0 < sharpScale n := by unfold sharpScale; positivity
  refine ⟨K*C, mul_nonneg hK hC, hC'.mono fun i ⟨z, hz, hNorm⟩ => ?_⟩
  obtain ⟨u, hu, hNormU⟩ := powerMono (freeOrbit x.F c.quantum).positive hp' hz
  have h := sharpReturn_inverseScaling_power c S hScale hp (hF ▸ hu)
  obtain ⟨y, hy, hNormY⟩ := h
  refine ⟨y, ?_, hNormY.trans ?_⟩
  · rw [hF]
    exact hy
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hNormU.trans hNorm) hK

/-- The finite-annulus companions of the same unshifted row. On their actual
spectral projections the full identification is the indicated principal map.
The first statement holds at every fixed count cutoff. -/
def SharpGuardAnnularTests (S : Sectors x.H) (w : Field x) (z : Label)
    (U : Unitary x.H x.H) (v : ℕ → x.H.E) : Prop :=
  ∀ (large : Bool) (n : ℕ) {l u : ℝ}, 0 < l → l < u →
    ∃ δ > (0:ℝ), ∃ (V : Set Space3) (hV : MeasurableSet V) (K : ℕ) (μ : ℝ), 0 < μ ∧
      let L := sharpScale n
      let b := sharpStrength large n
      let g := (L*b) • dilate L (amplitude c.hbar z)
      let P := ((sharpBandCount V hV).spectral S).P
      (∀ k ∈ V, frequency c k ∈ Icc δ 1) ∧
      (∀ᵐ k ∂volume, k ∉ V → g k = 0) ∧
      SharpReturnAnnularTests S w z L b (Icc l u) V hV K μ ∧
      (∀ M : ℕ, ∀ᶠ i : ℕ in atTop,
        let y := P (Ioc 0 (M:ℝ)) (S.displacement g (v i))
        x.energyMap (x.J y) = U y) ∧
      (∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc l u,
        let y := P (Ioc 0 (K:ℝ)) (x.J.symm (sharpReturnSecond w z L b t (x.J (v i))))
        x.energyMap (x.J y) = U y)

/-- The two necessity clauses from the unshifted Volume II guard row, the
free-strip and incident graph tests, and the unchanged annular companions.
Neither count regime requires an installed clock system or a binding link. -/
theorem sharpReturns_of_guardRows_with_slack (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    (z : Label) (hZero : commutingShift z = 0)
    (hAnn : Annular (amplitude c.hbar z)) (hTensor : TensorOnly (amplitude c.hbar z))
    (U : Unitary x.H x.H) (hPrincipal : SmallGraphLoss x.F.energy U.symm)
    (hOutgoing : SharpOutgoingComparison x)
    (v : ℕ → x.H.E) (hRows : SharpGuardRows v) {d : ℝ} (hd : 0 < d)
    (hShapes : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
        n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    (hUnscaled : ∀ p ≥ (0:ℝ), ∀ η > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ i : ℕ in atTop,
      x.F.energy.graphBound p (x.J (v i)) (C*((i:ℝ)^4)^(p+η)))
    (hBands : SharpGuardAnnularTests S w z U v)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0) :
    Canonical.SharpReturns w e := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hWave : x.F.wave = S.wave := by rw [hF]; rfl
  have hTrue := sharpReturn_trueEnergy_nonnegative x
  have hFree := (freeOrbit x.F c.quantum).positive
  let a (i : ℕ) : ℝ := (i:ℝ)^4
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hShrink : Tendsto (fun i => 2*(a i)^(-1/4 : ℝ)) atTop (𝓝 0) := by
    have hPow := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp ha).const_mul (2:ℝ)
    simpa only [Function.comp_apply, mul_zero, neg_div] using hPow
  have hSoft (s : ℝ) (hs : 0 < s) : ∀ᶠ i : ℕ in atTop,
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 → ∀ j, frequency c (k j) ≤ s := by
    filter_upwards [hShapes, hShrink.eventually_lt_const hs] with i hi hsi n
    exact (hi n).mono fun _ hk σ hn j => ((hk σ hn).2.1 j).trans hsi.le
  apply sharpReturns_of_fixedDuration w e S hF (s := s)
  intro large p j hp hMargin
  obtain ⟨ε, hε, hr, hCut, hSlack, hCutSlack⟩ := sharpReturn_exists_graphSlack hp hMargin
  let r := j-ε
  let q := r+ε/2
  have hq : 0 ≤ q := add_nonneg hr (half_pos hε).le
  have hj : 0 ≤ j := by linarith
  have hqj : q+ε/2 = j := by dsimp [q, r]; ring
  obtain ⟨C₁, hC₁, hInv₁⟩ := hPrincipal (1-ε) hCut ε hε
  obtain ⟨C₂, hC₂, hInv₂⟩ := hPrincipal r hr (ε/2) (half_pos hε)
  let F₁ := sharpOutputEnergy x large
  have hF₁ : F₁.nonnegative := by cases large <;> assumption
  refine ⟨z, hAnn, ?_⟩
  apply returnSharp_fixedDuration x.F.energy hFree hp (fun _ : ℕ => F₁) (fun _ => j)
    hs hne hpos (fun n t => sharpPhysicalExit w z hAnn large n t)
    (fun n v => (sharpPhysicalExit_continuous w z hAnn large n v).comp continuous_subtype_val)
  intro n N
  apply sharpReturn_dense_graphTests_of_intervals x.F.energy F₁ hs
    (sharpPhysicalExit w z hAnn large n) p j N
  intro l u hlu hSub
  have hl : 0 < l := hpos (hSub ⟨le_rfl, hlu.le⟩)
  obtain ⟨δ, hδ, V, hV, K, μ, hμ, hBand, hgV, hTests, hRead₁, hRead₂⟩ := hBands large n hl hlu
  have hScale : 0 < sharpScale n := by unfold sharpScale; positivity
  let g := (sharpScale n*sharpStrength large n) • dilate (sharpScale n) (amplitude c.hbar z)
  let β := Real.exp (-(normAmp g)^2/2)
  let ξ (i : ℕ) := x.J (S.displacement g (v i) - (β : ℂ) • v i)
  have hg : Amplitude g := line_valid (dilate_valid hScale hAnn.1) _
  have hgTT : ∀ᵐ k ∂volume, g k sc = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      hScale.ne').ae hTensor] with k hk
    simp [g, dilate, hk]
  have hFirst : ∀ᶠ i in atTop, w.W g (x.J (v i)) = (β : ℂ) • x.J (v i) + ξ i :=
    Eventually.of_forall fun i => by
      rw [sharpReturn_firstKick_eq_ordinary shear S basis hx w z hZero hScale]
      simp only [ξ, g, map_sub, map_smul]
      abel
  have hLow := sharpGuard_first_low S hWave U v hV hδ hBand hg hgV hgTT hCut hCutSlack hC₁ hd
    (by simpa only [sub_add_cancel] using hInv₁) (hRows.mono fun _ hi => hi.1)
    hSoft (hShapes.mono fun _ hi n => (hi n).mono fun _ h σ hn => (h σ hn).2.2) hRead₁
  have hExterior : ∀ᶠ i in atTop,
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V :=
    (hSoft (δ/2) (half_pos hδ)).mono fun _ hi n => (hi n).mono fun _ hk σ hn j hj => by
      exact (half_lt_self hδ).not_ge ((hBand _ hj).1.trans (hk σ hn j))
  have hInput : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
        (∀ j, k j ∉ V ∧ frequency c (k j) ≤ 1) ∧ n = i^8+i^8+3 ∧
        d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
    filter_upwards [hExterior, hSoft 1 one_pos, hShapes] with i he hf hh
    dsimp only
    intro n
    filter_upwards [he n, hf n, hh n] with k he hf hh σ hn
    exact ⟨fun j => ⟨he σ hn j, hf σ hn j⟩, (hh σ hn).1, (hh σ hn).2.2⟩
  have hClose := sharpReturn_closing_rows_of_annularTests S w z (sharpScale n) (sharpStrength large n)
    hV K hTests hBand v (hRows.mono fun _ hi => hi.1) hInput
  let P := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
  have hPrice : ∀ᶠ i in atTop, ∀ t ∈ Icc l u,
      let y := P (x.J.symm (sharpReturnSecond w z (sharpScale n) (sharpStrength large n) t (x.J (v i))))
      x.D.energy.graphBound (-q) (x.J y) ((C₂*d^(-r))*((i:ℝ)^4)^(-(5*r/3))*‖y‖) := by
    filter_upwards [hClose, hRead₂, ha.eventually (eventually_gt_atTop (0:ℝ))] with i hi hRead hai t ht
    exact sharpGuard_inverse_price U hr hq hC₂ hd hai hInv₂ (hRead t ht)
      (fun n => by rw [hWave]; exact ((hi t ht).2 n).mono fun _ h σ hn => (h σ hn).2.2.2)
  obtain ⟨C, _, hIn⟩ := sharpGuard_incident_price S hF v (n := n) hp
    le_rfl (hUnscaled p hp ε hε)
  have hOutput : ∃ G ≥ (0:ℝ), ∀ y z, Graph (F₁.power j) y z →
      x.D.energy.graphBound q (if large then y else x.F.scaling (sharpScale n) y) (G*‖z‖) := by
    cases large
    · obtain ⟨G, hG, hCompare⟩ := hOutgoing n q hq (ε/2) (half_pos hε)
      refine ⟨G, hG, fun y z hz => ?_⟩
      change Graph (x.F.energy.power j) y z at hz
      exact hCompare y z (by simpa only [hqj] using hz)
    · refine ⟨1, zero_le_one, fun y z hz => ?_⟩
      have hqj' : q ≤ j := by linarith
      simpa only [Bool.true_eq, ite_true, one_mul] using powerMono hTrue hqj' hz
  obtain ⟨G, hG, hGCompare⟩ := hOutput
  exact sharpReturn_graphTest_of_guardRows S w z hAnn large n N hlu hScale hV K hμ hTests
    v ξ (Real.exp_pos _) hRows hExterior hFirst hLow hSlack hj (D := C₂*d^(-r))
    (by positivity) hG hTrue hF₁ hGCompare hIn hPrice

/-- The guard-row result with an incident comparison at its own order. -/
theorem sharpReturns_of_guardRows (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    (z : Label) (hZero : commutingShift z = 0)
    (hAnn : Annular (amplitude c.hbar z)) (hTensor : TensorOnly (amplitude c.hbar z))
    (U : Unitary x.H x.H) (hPrincipal : SmallGraphLoss x.F.energy U.symm)
    (hOutgoing : SharpOutgoingComparison x)
    (v : ℕ → x.H.E) (hRows : SharpGuardRows v) {d : ℝ} (hd : 0 < d)
    (hShapes : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
        n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    (hUnscaled : ∀ p ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ i : ℕ in atTop,
      x.F.energy.graphBound p (x.J (v i)) (C*((i:ℝ)^4)^p))
    (hBands : SharpGuardAnnularTests S w z U v)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0) :
    Canonical.SharpReturns w e := by
  apply sharpReturns_of_guardRows_with_slack w e S shear basis hx z hZero hAnn hTensor
    U hPrincipal hOutgoing v hRows hd hShapes ?_ hBands hs hne hpos
  intro p hp η hη
  obtain ⟨C, hC, hBound⟩ := hUnscaled (p+η) (add_nonneg hp hη.le)
  refine ⟨C, hC, hBound.mono fun _ ⟨u, hu, hn⟩ => ?_⟩
  obtain ⟨y, hy, hyn⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (le_add_of_nonneg_right hη.le) hu
  exact ⟨y, hy, hyn.trans hn⟩

end QG.Scalar.Dynamics.Radiation
