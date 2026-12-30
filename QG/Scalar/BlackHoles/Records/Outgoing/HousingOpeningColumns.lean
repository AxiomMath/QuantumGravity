import QG.Scalar.BlackHoles.Records.Outgoing.HousingOpeningOccupation
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightActiveOpening
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError

/-! Common housing soft columns for the physical transported aperture wave. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Boson Recognition Witness
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open QG.Canonical.BH.Driven QG.Canonical.CompactModes QG.Canonical.RelayBank
open private axisOccupation_at axisOccupation_off from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private pure_occupation_band from QG.Scalar.BlackHoles.Records.Outgoing.HousingOpeningOccupation
open private radialLp_norm_one from QG.Scalar.BlackHoles.Records.OpticalTransport.ActiveOpeningTransport
open private radialLp_smul from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningPacketCapture
open private openingRadialWave_band from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningColumnComparison

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {u v : t.Port} {q y δ : ℝ}
  {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ}

private theorem openingRadialWave_scale_unique (A : Opening x H L v q y δ)
    {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hu : unitWave (openingRadialWave A a)) (hu' : unitWave (openingRadialWave A a')) :
    a = a' := by
  let w := ∑ j, waveGram (A.basis j) (projected L v q) • A.basis j
  have hw : positiveBand w := by
    simpa only [openingRadialWave, one_smul] using openingRadialWave_band A 1
  have hnorm {e : ℝ} (he : 0 < e) (he' : unitWave (openingRadialWave A e)) :
      e * ‖radialLp hw‖ = 1 := by
    have heqWave : openingRadialWave A e = (e : ℂ) • w := by
      change e • w = (e : ℂ) • w
      funext k
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    have hU : unitWave ((e : ℂ) • w) := heqWave ▸ he'
    have heq := radialLp_norm_one hU
    rw [radialLp_smul (e : ℂ) hw hU.1, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg he.le] at heq
    exact heq
  have h := hnorm ha hu
  have h' := hnorm ha' hu'
  have hne : ‖radialLp hw‖ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  exact mul_right_cancel₀ hne (h.trans h'.symm)

private theorem housingOpeningLow_nWave (A : Opening x H L v q y δ) (hR : 0 < R)
    {g : Wave} {ε : ℝ} (W : TransportedOpeningColumns A g ε) (n : ℕ) :
    nWave x H (t.lineAt v) (openingRadialWave A W.scale) n
      (x.J (housingOpeningLow A hR W.remainder W.vacuum A.active n : x.H.E)) := by
  have ha' : A.axis A.active =ᵐ[volume] dilate c.length
      (mode H (t.lineAt v) (openingRadialWave A W.scale)) := by
    obtain ⟨b, hb, haxis⟩ := A.packet
    have hex : A.axis A.active =ᵐ[volume] dilate c.length
        (mode H (t.lineAt v) (openingRadialWave A b)) := by
      refine haxis.trans (ae_of_all _ fun k => funext fun i => ?_)
      simp only [openingRadialWave, Pi.smul_apply, Complex.real_smul, dilate, mode]
      ring
    have hlen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
    have hbu : unitWave (openingRadialWave A b) := by
      refine ⟨openingRadialWave_band A b, ?_⟩
      have hp := realFrame_pair_congr hex hex
      rw [dilate_pair hlen, QG.Scalar.Evaporation.mode_pair, ite_eq_left rfl] at hp
      exact hp.symm.trans (by simp [(A.orthogonal A.active A.active).2])
    rwa [openingRadialWave_scale_unique A hb W.scale_pos hbu W.activeUnit] at hex
  have hz := compactOccupation_axis_wave A.installed W.remainder W.vacuum A.active n
  unfold nWave ordinary
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hz.1, ?_⟩
  have hall (j : Fin n) : ∀ᵐ k : Shell n ∂volume, A.axis A.active (k j) =
      dilate c.length (mode H (t.lineAt v) (openingRadialWave A W.scale)) (k j) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae ha'
  filter_upwards [hz.2, ae_all_iff.mpr hall] with k hk hj σ
  change x.F.wave n (A.control.put.symm
    (A.frame.V (axisOccupation A.active n) W.remainder)) k σ = _
  rw [hk]
  exact Finset.prod_congr rfl (fun j _ => congrFun (hj j) (σ j))

/-- The transported comparison stays inside the original low housing
frequency band since its radial coefficient carries the original slit. -/
theorem normalizedCutTransport_housing_frequency (L : Route t) (hR : 0 < R)
    (b : ℝ) {g : Wave} (hg : positiveBand g) (j : ModeIndex) :
    ∀ k : Space3, 3 * bandwidth R < frequency c k →
      dilate c.length (mode H j (normalizedCutTransport L hR b hg)) k = 0 := by
  intro k hk
  have hlen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hnorm : ‖c.length • k‖ = frequency c k := by
    rw [norm_smul, Real.norm_of_nonneg hlen.le, frequency]
  have hη : L.slit.η ‖c.length • k‖ = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hk.not_ge (hnorm ▸ (L.slit.band.2.2.2 h).2))
  funext σ
  simp [dilate, mode, normalizedCutTransport, opticalCutSpectrum, hη]

/-- A low-band transported occupation below the physical number cut
lifts into the soft factor of the given housing. -/
theorem housingSoft_nWave_exists (J : HousingTensor G) {g : Wave} {j : ModeIndex}
    (hg : positiveBand g)
    (hband : ∀ᵐ k : Space3 ∂volume, 3 * bandwidth R < frequency c k →
      dilate c.length (mode H j g) k = 0)
    {n : ℕ} (hn : n ≤ 2 * guard d R) :
    ∃ w : J.modes.E, nWave x H j g n (x.J (J.softIso w)) := by
  obtain ⟨w, hw⟩ := nWave_exists x H j hg n
  have hw' : x.F.wave n (ordinary x w) =ᵐ[volume]
      productSector (fun _ : Fin n => dilate c.length (mode H j g)) :=
    hw.2.mono fun _ hk => funext hk
  have hs : soft x R d.ζ (ordinary x w) := by
    intro m
    by_cases hm : m = n
    · subst m
      filter_upwards [pure_occupation_band hw.1 hw' hband n] with k hk hbad
      exact hk (hbad.resolve_left (Nat.not_lt.mpr hn))
    · filter_upwards [hw.1 m hm] with k hk
      exact fun _ => hk
  have hmem : ordinary x w ∈ range J.softIso := by
    rw [J.softSpace]
    exact hs
  obtain ⟨w', hw'⟩ := hmem
  refine ⟨w', ?_⟩
  rwa [hw', ordinary, LinearIsometryEquiv.apply_symm_apply]

/-- The specified transported occupation determines the housing soft
vector, including the unchanged occupation on a closed guard. -/
theorem housingSoft_nWave_unique (J : HousingTensor G) {g : Wave} {j : ModeIndex}
    {n : ℕ} {w w' : J.modes.E}
    (hw : nWave x H j g n (x.J (J.softIso w)))
    (hw' : nWave x H j g n (x.J (J.softIso w'))) : w = w' := by
  unfold nWave ordinary at hw hw'
  simp only [LinearIsometryEquiv.symm_apply_apply] at hw hw'
  apply J.softIso.injective
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [hw.2, hw'.2] with k hk hk'
    exact funext fun σ => (hk σ).trans (hk' σ).symm
  · exact (hw.1 m hm).trans (hw'.1 m hm).symm

theorem housingSoftVacuum_nWave (J : HousingTensor G) (g : Wave) (j : ModeIndex) :
    nWave x H j g 0 (x.J (J.softIso J.softVacuum)) := by
  unfold nWave ordinary
  rw [LinearIsometryEquiv.symm_apply_apply, J.vacuum, show x.o = x.F.o from x.Q.vacuum]
  refine ⟨fun _ hm => vacuum_positive x.F hm, ?_⟩
  filter_upwards [x.F.exponential 0 zero_amplitude 0] with k hk σ
  change x.F.wave 0 (x.F.expVec 0) k σ = _
  rw [hk]
  simp [exponentialSector]

/-- The high factor of one literal row, independent of the soft state
and of all register labels carried by the flight pulse. -/
def housingContactHigh (J : HousingTensor G) (u : t.Port) {a label : ℕ}
    (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label) :
    (housingHighFock x R).E :=
  let r := contactRowLevel u ha hl k
  housingBodyToHighFock x R J.bodyIso J.disjoint (J.level r.1 (ket r.2))

private theorem housingContactHigh_norm (J : HousingTensor G) (u : t.Port) {a label : ℕ}
    (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label) :
    ‖housingContactHigh J u ha hl k‖ = 1 := by
  unfold housingContactHigh
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact (EuclideanSpace.basisFun _ ℂ).norm_eq_one _

private theorem housingContactField_pair (J : HousingTensor G) (u : t.Port) {a label : ℕ}
    (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (w : J.modes.E) (low : (housingLowFock x R).E) (hw : J.softIso w = (low : x.H.E)) :
    contactBlockField J u ha hl w k =
      x.J ((housingFrequencySplit x R).pair (housingContactHigh J u ha hl k) low) := by
  let r := contactRowLevel u ha hl k
  change x.J (G.V r.1.val (ket r.2) (J.softIso w)) = _
  rw [← J.identified]
  congr 1
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro m
  refine (J.tensor (J.level r.1 (ket r.2)) w m).trans ?_
  rw [hw]
  exact (housingFrequencySplit_wave x R (housingContactHigh J u ha hl k) low m).symm

/-- The ordinary field used in the compact number-graph cost. It uses
the original high row and the exact active opening occupation. -/
def housingContactOpeningOrdinary (A : Opening x H L v q y δ) (hR : 0 < R)
    {g : Wave} {ε : ℝ} (W : TransportedOpeningColumns A g ε)
    (J : HousingTensor G) (u : t.Port) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (n : ℕ) (k : ContactBlockIndex u a label) : x.H.E :=
  (housingFrequencySplit x R).pair (housingContactHigh J u ha hl k)
    (housingOpeningLow A hR W.remainder W.vacuum A.active n)

theorem housingContactOpeningOrdinary_zero (A : Opening x H L v q y δ) (hR : 0 < R)
    {g : Wave} {ε : ℝ} (W : TransportedOpeningColumns A g ε)
    (J : HousingTensor G) (u : t.Port) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label) :
    let r := contactRowLevel u ha hl k
    housingContactOpeningOrdinary A hR W J u ha hl 0 k = G.V r.1.val (ket r.2) x.o := by
  dsimp only
  have haxis : axisOccupation A.active 0 = 0 := by
    funext i
    by_cases hi : i = A.active
    · subst i
      exact axisOccupation_at A.active 0
    · exact axisOccupation_off hi 0
  unfold housingContactOpeningOrdinary
  rw [← housingOpeningOccupation_pair, haxis, housingOpeningRemainder_zero A hR,
    LinearIsometryEquiv.symm_apply_apply, housingTensor_vacuum_field]
  rfl

private theorem housingFrequencySplit_pure (h : (housingHighFock x R).E)
    (l : (housingLowFock x R).E) {a b : ℕ}
    (hh : ∀ m, m ≠ a → x.F.wave m (h : x.H.E) =ᵐ[volume] 0)
    (hl : ∀ m, m ≠ b → x.F.wave m (l : x.H.E) =ᵐ[volume] 0) :
    ∀ m, m ≠ a + b → x.F.wave m ((housingFrequencySplit x R).pair h l) =ᵐ[volume] 0 := by
  intro m hm
  have hparts (j : Fin (m + 1)) (π : Equiv.Perm (Fin m)) : ∀ᵐ k : Shell m ∂volume,
      let e := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
      let z := shellParts e π k
      (j.val ≠ a → x.F.wave j.val (h : x.H.E) z.1 = 0) ∧
      (m - j.val ≠ b → x.F.wave (m - j.val) (l : x.H.E) z.2 = 0) := by
    let e := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    let P := (shellParts_preserving e π).quasiMeasurePreserving
    have hleft : ∀ᵐ k : Shell j.val ∂volume, j.val ≠ a → x.F.wave j.val (h : x.H.E) k = 0 := by
      by_cases hj : j.val = a
      · exact ae_of_all _ fun _ hn => (hn hj).elim
      · exact (hh _ hj).mono fun _ hw _ => hw
    have hright : ∀ᵐ k : Shell (m - j.val) ∂volume,
        m - j.val ≠ b → x.F.wave (m - j.val) (l : x.H.E) k = 0 := by
      by_cases hj : m - j.val = b
      · exact ae_of_all _ fun _ hn => (hn hj).elim
      · exact (hl _ hj).mono fun _ hw _ => hw
    exact (P.ae (Measure.quasiMeasurePreserving_fst.ae hleft)).and
      (P.ae (Measure.quasiMeasurePreserving_snd.ae hright))
  filter_upwards [housingFrequencySplit_wave x R h l m,
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hparts j)] with k hk hprod
  rw [hk]
  funext σ
  unfold tensorWave
  apply Finset.sum_eq_zero
  intro j _
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => ?_)
  by_cases hj : j.val = a
  · have hb : m - j.val ≠ b := by
      have hle := Nat.le_of_lt_succ j.isLt
      omega
    exact mul_eq_zero_of_right _ (congrFun ((hprod j π).2 hb) _)
  · exact mul_eq_zero_of_left (congrFun ((hprod j π).1 hj) _) _

/-- On the installed grid, adding the pure active occupation adds exactly
its degree to the high row's number-graph weight. -/
theorem housingGridContactOpening_numberGraph
    {first : ℕ} {mass : LevelIndex d R s₀ → ℕ} {windows : LevelIndex d R s₀ → Set ℝ}
    (grid : HousingGridFamily x p first mass windows)
    (hgrid : ∀ (s : Fin (s₀ + 1)) u w, G.V s.val u (housingSoftIso x R d.ζ w) =
      housingGridPair grid.column grid.orthonormal s u w)
    (A : Opening x H L v q y δ) (hR : 0 < R) {g : Wave} {ε : ℝ}
    (W : TransportedOpeningColumns A g ε) (J : HousingTensor G) (u : t.Port)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (n : ℕ)
    (k : ContactBlockIndex u a label) :
    let r := contactRowLevel u ha hl k
    numberGraph x (housingContactOpeningOrdinary A hR W J u ha hl n k)
      (Real.sqrt ((1 + ((seedSize (mass r) true + 3 + n : ℕ) : ℝ)) ^ 3)) := by
  dsimp only
  let r := contactRowLevel u ha hl k
  let h := housingContactHigh J u ha hl k
  let l := housingOpeningLow A hR W.remainder W.vacuum A.active n
  have he : (h : x.H.E) = (grid.column r : x.H.E) := by
    change J.bodyIso (J.level r.1 (ket r.2)) = _
    rw [← housingTensor_vacuum_field J, housingGrid_vacuum_field grid hgrid]
  have hhigh (m : ℕ) (hm : m ≠ seedSize (mass r) true + 3) :
      x.F.wave m (h : x.H.E) =ᵐ[volume] 0 := he ▸ grid.zero r m hm
  have hlow : ∀ m, m ≠ n → x.F.wave m (l : x.H.E) =ᵐ[volume] 0 :=
    (compactOccupation_axis_wave A.installed W.remainder W.vacuum A.active n).1
  have hnorm : ‖l‖ = 1 := by
    change ‖A.control.put.symm (A.frame.V (axisOccupation A.active n) W.remainder)‖ = 1
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, W.norm_remainder]
    have hv := congrArg Complex.re (vacuum_unit x.F)
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hv
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hv.trans (one_pow 2).symm)
  have hw : ‖(housingFrequencySplit x R).pair h l‖ = 1 := by
    rw [pairNorm, hnorm, mul_one, housingContactHigh_norm]
  simpa only [housingContactOpeningOrdinary, hw, mul_one] using
    compactOccupation_numberGraph (housingFrequencySplit_pure h l hhigh hlow)

/-- A housed comparison column is within the original compact graph
cost plus the transported radial error times the occupation. The exact
chart uses the same high-dependent remainder at every occupation. -/
theorem housingContactOpening_error (A : Opening x H L v q y δ) (hR : 0 < R)
    {g : Wave} {ε : ℝ} (W : TransportedOpeningColumns A g ε)
    (J : HousingTensor G) (u : t.Port) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (w : J.modes.E) (n : ℕ) (hw : nWave x H (t.lineAt v) g n (x.J (J.softIso w)))
    (k : ContactBlockIndex u a label) (K : ℝ)
    (hK : numberGraph x (housingContactOpeningOrdinary A hR W J u ha hl n k) K) :
    ‖A.frame.V (axisOccupation A.active n)
      (housingOpeningRemainder A (housingContactHigh J u ha hl k)) -
      contactBlockField J u ha hl w k‖ ≤ δ * K + (n : ℝ) * ε := by
  let h := housingContactHigh J u ha hl k
  let low := housingOpeningLow A hR W.remainder W.vacuum A.active n
  let exactField := housingContactOpeningOrdinary A hR W J u ha hl n k
  let column := A.frame.V (axisOccupation A.active n) (housingOpeningRemainder A h)
  have hc : column = A.control.put exactField := by
    change column = A.control.put ((housingFrequencySplit x R).pair h low)
    rw [← housingOpeningOccupation_pair A hR W.remainder W.vacuum A.active n h,
      LinearIsometryEquiv.apply_symm_apply]
  have hcompact : ‖column - x.J exactField‖ ≤ δ * K := by
    rw [hc]
    change ‖x.J (A.control.V exactField) - x.J exactField‖ ≤ _
    rw [← x.J.map_sub, x.J.norm_map]
    exact (A.control.close exactField K hK).1
  have hcut : J.softIso w ∈ range (housingSoftIso x R d.ζ) := by
    rw [housingSoftIso_range]
    have hw : J.softIso w ∈ range J.softIso := mem_range_self w
    rwa [J.softSpace] at hw
  obtain ⟨wCut, hwCut⟩ := hcut
  let wLow := housingCutToLowFock x R d.ζ wCut
  have hwLow : (wLow : x.H.E) = J.softIso w := hwCut
  have hfield := housingContactField_pair J u ha hl k w wLow hwLow.symm
  have hradial : ‖x.J exactField - contactBlockField J u ha hl w k‖ ≤ (n : ℝ) * ε := by
    rw [hfield, ← x.J.map_sub, x.J.norm_map]
    let A₁ := pairWith (swapLegs (housingFrequencySplit x R)) h
    change ‖A₁ low - A₁ wLow‖ ≤ _
    rw [← A₁.map_sub]
    change ‖(swapLegs (housingFrequencySplit x R)).pair (low - wLow) h‖ ≤ _
    rw [pairNorm, housingContactHigh_norm, mul_one]
    change ‖(low : x.H.E) - (wLow : x.H.E)‖ ≤ _
    rw [hwLow, ← x.J.norm_map, x.J.map_sub]
    exact (nWave_sub_norm_le_radial (housingOpeningLow_nWave A hR W n) hw
      W.activeUnit W.comparisonUnit).trans (mul_le_mul_of_nonneg_left W.radialError (Nat.cast_nonneg n))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (x.J exactField) _).trans (add_le_add hcompact hradial)

end QG.Scalar.Records
