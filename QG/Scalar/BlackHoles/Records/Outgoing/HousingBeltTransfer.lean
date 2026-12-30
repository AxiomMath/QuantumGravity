import QG.Scalar.BlackHoles.Records.Outgoing.HousingOccupationSupport
import QG.Scalar.BlackHoles.Records.Outgoing.HousingGridBands
import QG.Scalar.BlackHoles.Records.Outgoing.HousingGridInstall
import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightOptical
import QG.Scalar.BlackHoles.Records.Outgoing.OrdinaryOccupationVacuum
import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveContactResidual
import QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

/-! Support and compact-placement estimates for the housing-side belt vacuum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.Null QG.Boson Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.CompactModes QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
  {t : Schedule F d R s₀} {route : Route t} {H : Harmonics} {δ : ℝ}

open private housingSectors housingFrequencyBand_measurable
  from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

/-- Every actual belt axis is supported in the ordinary housing low band
after the prescribed dilation by the Planck length. -/
theorem belt_axis_housing_frequency (i : BeltIndex route) :
    ∀ᵐ k : Space3 ∂volume, 3 * bandwidth R < frequency c k →
      dilate c.length (mode H i.1.val (route.light.V (ket i.2))) k = 0 := by
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  refine ae_of_all _ fun k hk => ?_
  have hnormeq : ‖c.length • k‖ = frequency c k := by
    rw [norm_smul, Real.norm_of_nonneg hl.le, frequency]
  have hw : route.light.V (ket i.2) ‖c.length • k‖ = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm =>
      hk.not_ge (hnormeq ▸ (optics_radial_support route.light (ket i.2) hm).2)
  funext j
  simp only [dilate, mode, hw, zero_mul, zero_div, mul_zero, Pi.zero_apply]

/-- Every vector of the completed ordinary housing high factor is in the
ordinary zero chart of the actual installed belt. -/
theorem housingHighFock_belt_vacuum (B : Belt x H route δ)
    (v : (housingHighFock x R).E) :
    (v : x.H.E) ∈ B.control.put.symm '' range (B.frame.V 0) := by
  let I := (QG.Scalar.Fields.sharpOffBand (housingSectors x)
    (housingFrequencyBand (c := c) R)).subtypeL
  let Z := B.control.put.symm.toLinearIsometry.comp (B.frame.V 0)
  have hZ : IsClosed (range Z) := Z.isometry.isClosedEmbedding.isClosed_range
  let U := Z.toLinearMap.range
  have hcoh (f : ValidAmp) : I (housingHighCoherent x R f) ∈ U := by
    change (housingHighCoherent x R f : x.H.E) ∈ U
    rw [(housingFrequencySplit_coherent x R f f).1]
    let g := (housingFrequencyBand (c := c) R)ᶜ.indicator (f : Amp)
    have hg : Amplitude g := amplitude_offBand (housingFrequencyBand_measurable R) f.property
    have ha (i : BeltIndex route) :
        pairAmp (dilate c.length (mode H i.1.val (route.light.V (ket i.2)))) g = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [belt_axis_housing_frequency (H := H) i] with k hk
      by_cases h : k ∈ housingFrequencyBand (c := c) R
      · have hz : g k = 0 := indicator_of_notMem (notMem_compl_iff.mpr h) _
        simp [hz]
      · have hz := hk (lt_of_not_ge h)
        simp [hz]
    obtain ⟨w, ⟨u, rfl⟩, hw⟩ := ordinaryOccupation_vacuum_of_coherent B.installed hg ha
    exact ⟨u, hw⟩
  have hs : Submodule.span ℂ (range (housingHighCoherent x R)) ≤ U.comap I.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact hcoh f
  have hv : v ∈ U.comap I.toLinearMap := by
    apply closure_minimal hs (hZ.preimage I.continuous)
    exact ((totalSpan _).mp (housingHighCoherent_total x R) v)
  obtain ⟨u, hu⟩ := hv
  exact ⟨B.frame.V 0 u, mem_range_self _, hu⟩

private theorem housingFrequencySplit_lowVacuum
    (v : (housingHighFock x R).E) :
    (housingFrequencySplit x R).pair v (housingLowCoherent x R ⟨0, zero_amplitude⟩) =
      (v : x.H.E) := by
  let I := (QG.Scalar.Fields.sharpOffBand (housingSectors x)
    (housingFrequencyBand (c := c) R)).subtypeL
  let T := pairWith (housingFrequencySplit x R) (housingLowCoherent x R ⟨0, zero_amplitude⟩)
  have he : T = I := by
    apply onTotal (housingHighCoherent_total x R)
    intro f
    change (housingFrequencySplit x R).pair _ _ = (housingHighCoherent x R f : x.H.E)
    rw [(housingFrequencySplit_coherent x R f ⟨0, zero_amplitude⟩).2.2,
      (housingFrequencySplit_coherent x R f ⟨0, zero_amplitude⟩).1]
    simp only [indicator_zero', add_zero]
  exact DFunLike.congr_fun he v

section Housing

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ}

/-- In ordinary coordinates adjoining the actual housing soft vacuum leaves
the high body vector unchanged. -/
theorem housingTensor_vacuum_field (J : HousingTensor G) (s : Fin (s₀ + 1))
    (u : (Level d R s.val).E) :
    G.V s.val u x.o = J.bodyIso (J.level s u) := by
  let v := housingBodyToHighFock x R J.bodyIso J.disjoint (J.level s u)
  let w := housingLowCoherent x R ⟨0, zero_amplitude⟩
  have hw : (w : x.H.E) = x.o := by
    rw [(housingFrequencySplit_coherent x R ⟨0, zero_amplitude⟩ ⟨0, zero_amplitude⟩).2.1,
      indicator_zero']
    exact x.Q.vacuum.symm
  have hprod : J.product (J.split.pair (J.level s u) J.softVacuum) =
      (housingFrequencySplit x R).pair v w := by
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro n
    refine (J.tensor (J.level s u) J.softVacuum n).trans ?_
    rw [J.vacuum, ← hw]
    exact (housingFrequencySplit_wave x R v w n).symm
  rw [← J.vacuum, ← J.identified, hprod, housingFrequencySplit_lowVacuum]
  rfl

/-- The ordinary field of each actual vacuum-soft housing column is in
the ordinary zero chart of the installed belt. -/
theorem housingTensor_belt_vacuum (B : Belt x H route δ) (J : HousingTensor G)
    (s : Fin (s₀ + 1)) (u : (Level d R s.val).E) :
    G.V s.val u x.o ∈ B.control.put.symm '' range (B.frame.V 0) := by
  rw [housingTensor_vacuum_field]
  exact housingHighFock_belt_vacuum B (housingBodyToHighFock x R J.bodyIso J.disjoint (J.level s u))

end Housing

/-- An ordinary state in the belt's zero chart has a physical image in that
chart after the installed compact conjugation. The original dressed
column lies within the applicable number-graph error of this image. -/
theorem housing_belt_zero_chart_transfer (B : Belt x H route δ) {v : x.H.E} {N : ℝ}
    (hN : numberGraph x v N)
    (hv : v ∈ (B.control.put.symm '' range (B.frame.V 0))) :
    ∃ y : B.frame.rem.E, B.frame.V 0 y = B.control.put v ∧
      ‖x.J v - B.frame.V 0 y‖ ≤ δ * N := by
  obtain ⟨w, ⟨y, hy⟩, hw⟩ := hv
  have h := B.control.put.apply_symm_apply w
  rw [hw, ← hy] at h
  refine ⟨y, h.symm, ?_⟩
  rw [h.symm]
  change ‖x.J v - x.J (B.control.V v)‖ ≤ δ * N
  rw [← map_sub, x.J.norm_map, norm_sub_rev]
  exact (B.control.close v N hN).1

/-- The installed optical nonscalar action on the original dressed column
is bounded by the graph-weighted compact placement defect. -/
theorem housing_belt_generator_transfer (B : Belt x H route δ) {v : x.H.E} {N : ℝ}
    (hN : numberGraph x v N) (hv : v ∈ B.control.put.symm '' range (B.frame.V 0))
    (q : ℝ) :
    ‖cappedBeltGenerator B q (x.J v)‖ ≤
      ((guard d R : ℝ) * ‖B.generator q‖) * (δ * N) := by
  obtain ⟨y, _, hy⟩ := housing_belt_zero_chart_transfer B hN hv
  have hz : cappedBeltGenerator B q (B.frame.V 0 y) = 0 := by
    rw [cappedBeltGenerator_apply]
    simp [QG.Canonical.RelayBank.lifted]
  calc
    _ = ‖cappedBeltGenerator B q (x.J v - B.frame.V 0 y)‖ := by rw [map_sub, hz, sub_zero]
    _ ≤ ‖cappedBeltGenerator B q‖ * ‖x.J v - B.frame.V 0 y‖ :=
      (cappedBeltGenerator B q).le_opNorm _
    _ ≤ _ := mul_le_mul (cappedBeltGenerator_norm_le B q) hy
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

section Optical

variable {E : Base x d R} {T : Ports E t} {P : PortBank T}

/-- Extend the installed armed optical action from all chart columns to
an arbitrary physical field with the same stock and rotor factors. -/
theorem belt_optical_onStock_product (B : Belt x H route δ)
    (optical : ℝ → Op E.kit.H) (q cost scale : ℝ)
    (hopt : B.onStock P optical q cost scale) (b : Bool) (n : PortOccupations t)
    (z : P.spectators.E) (y : E.frame.body.E) (v : x.H.E) :
    let put := fun w => placed E w (P.sector true b n z) y
    optical q (put v) = scale • put (cappedBeltGenerator B q v + cost • v) := by
  let put := pairWith (transportSplit E.kit.split E.placed.symm)
    (E.extras.pair (P.sector true b n z) y)
  have hp (w : x.H.E) : put w = placed E w (P.sector true b n z) y := by
    change E.placed.symm.symm (E.kit.split.pair w _) = _
    simp [placed]
  let L := (optical q).comp put
  let K := scale • put.comp (cappedBeltGenerator B q + cost • (1 : Op x.H))
  have he (w : x.H.E) : K w = scale • put (cappedBeltGenerator B q w + cost • w) := rfl
  have hspan : Submodule.span ℂ (⋃ a, range (B.frame.V a)) ≤ (L - K).ker := by
    apply Submodule.span_le.mpr
    rintro _ hw
    obtain ⟨a, u, rfl⟩ := mem_iUnion.mp hw
    change L (B.frame.V a u) - K (B.frame.V a u) = 0
    rw [sub_eq_zero, he, cappedBeltGenerator_apply]
    exact hopt b n z y a u
  have hmem : v ∈ (L - K).ker := closure_minimal hspan (L - K).isClosed_ker
    (B.frame.total.closure_eq ▸ mem_univ v)
  have hEq : L v = K v := sub_eq_zero.mp hmem
  change optical q (put v) = K v at hEq
  simpa only [he, hp] using hEq

/-- Exact scalar action on the compactly conjugated column and a nonscalar
defect bound on the original dressed column, with both spectators retained. -/
theorem housing_belt_optical_transfer (B : Belt x H route δ)
    (optical : ℝ → Op E.kit.H) (q cost scale : ℝ)
    (hopt : B.onStock P optical q cost scale) (b : Bool) (n : PortOccupations t)
    (z : P.spectators.E) (y : E.frame.body.E) {v : x.H.E} {N : ℝ}
    (hN : numberGraph x v N) (hv : v ∈ B.control.put.symm '' range (B.frame.V 0)) :
    let put := fun w => placed E w (P.sector true b n z) y
    optical q (put (B.control.put v)) = (scale * cost) • put (B.control.put v) ∧
      ‖optical q (put (x.J v)) - (scale * cost) • put (x.J v)‖ ≤
        (|scale| * ((guard d R : ℝ) * ‖B.generator q‖) * (δ * N)) * (‖z‖ * ‖y‖) := by
  let put := pairWith (transportSplit E.kit.split E.placed.symm)
    (E.extras.pair (P.sector true b n z) y)
  have hp (w : x.H.E) : put w = placed E w (P.sector true b n z) y := by
    change E.placed.symm.symm (E.kit.split.pair w _) = _
    simp [placed]
  obtain ⟨w, hw, _⟩ := housing_belt_zero_chart_transfer B hN hv
  have hz : cappedBeltGenerator B q (B.control.put v) = 0 := by
    rw [← hw, cappedBeltGenerator_apply]
    simp [QG.Canonical.RelayBank.lifted]
  have hact u : optical q (put u) =
      scale • put (cappedBeltGenerator B q u) + (scale * cost) • put u := by
    rw [show optical q (put u) = scale • put (cappedBeltGenerator B q u + cost • u) from
      belt_optical_onStock_product B optical q cost scale hopt b n z y u,
      map_add, show put (cost • u) = cost • put u from (put.restrictScalars ℝ).map_smul cost u,
      smul_add, smul_smul]
  dsimp only
  simp only [← hp]
  constructor
  · rw [hact, hz, map_zero, smul_zero, zero_add]
  · rw [hact, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
    have hnorm (u : x.H.E) : ‖put u‖ = ‖u‖ * (‖z‖ * ‖y‖) := by
      change ‖(transportSplit E.kit.split E.placed.symm).pair u
        (E.extras.pair (P.sector true b n z) y)‖ = _
      rw [pairNorm, pairNorm, (P.sector true b n).norm_map]
    rw [hnorm]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (housing_belt_generator_transfer B hN hv q) (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end Optical

section Grid

open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open private housingGridPair_ket from QG.Scalar.BlackHoles.Records.Outgoing.HousingGridInstall

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ} {first : ℕ}
  {m : LevelIndex d R s₀ → ℕ} {U : LevelIndex d R s₀ → Set ℝ}

/-- The actual chosen housed digit with ordinary soft vacuum is the literal
high grid column. The grid identification is the one supplied upon installation. -/
theorem housingGrid_vacuum_field (grid : HousingGridFamily x p first m U)
    (hgrid : ∀ (s : Fin (s₀ + 1)) u w, G.V s.val u (housingSoftIso x R d.ζ w) =
      housingGridPair grid.column grid.orthonormal s u w) (r : LevelIndex d R s₀) :
    G.V r.1.val (ket r.2) x.o = (grid.column r : x.H.E) := by
  let w := housingSoftVacuum x R d.ζ
  have hlow : housingCutToLowFock x R d.ζ w = housingLowCoherent x R ⟨0, zero_amplitude⟩ := by
    apply Subtype.ext
    rw [housingCutToLowFock_val, housingSoftIso_vacuum,
      (housingFrequencySplit_coherent x R ⟨0, zero_amplitude⟩ ⟨0, zero_amplitude⟩).2.1,
      indicator_zero']
    exact x.Q.vacuum
  rw [← housingSoftIso_vacuum x R d.ζ, hgrid, housingGridPair_ket, hlow, housingFrequencySplit_lowVacuum]

variable {E : Base x d R} {T : Ports E t} {J : HousingTensor G} {P : PortBank T}

/-- For every row reached during the selected emit from the vacuum-soft
column, the physical optical defect has the exact chosen grid graph weight. -/
theorem bodyContactRow_vacuum_optical_transfer (B : Belt x H route δ)
    (grid : HousingGridFamily x p first m U)
    (hgrid : ∀ (s : Fin (s₀ + 1)) u w, G.V s.val u (housingSoftIso x R d.ζ w) =
      housingGridPair grid.column grid.orthonormal s u w)
    (u : t.Port) (j : JointColumn J P) (r : LevelIndex d R s₀) (hj : j.armed = true)
    (hv : j.soft = J.softVacuum) (ha : r.1.val + t.freq u * j.number u 0 ≤ s₀)
    (optical : ℝ → Op E.kit.H) (q cost scale : ℝ) (hopt : B.onStock P optical q cost scale) :
    ∀ k, let row := bodyContactRow u j r ha k
      let r' := contactRowLevel u ha
        (contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) r.2.isLt).1 k
      let v := (grid.column r' : x.H.E)
      let N := Real.sqrt ((1 + ((seedSize (m r') true + 3 : ℕ) : ℝ))^3) * ‖v‖
      let image := placed E (B.control.put v)
        (P.sector true (loanUp d R row.level) row.number row.rest) row.rotor
      B.control.put v ∈ range (B.frame.V 0) ∧
        ‖row.field - B.control.put v‖ ≤ δ * N ∧
        optical q image = (scale * cost) • image ∧
        ‖optical q row.vector - (scale * cost) • row.vector‖ ≤
          (|scale| * ((guard d R : ℝ) * ‖B.generator q‖) * (δ * N)) * (‖row.rest‖ * ‖row.rotor‖) := by
  dsimp only
  intro k
  let row := bodyContactRow u j r ha k
  let r' := contactRowLevel u ha
    (contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) r.2.isLt).1 k
  let v : x.H.E := grid.column r'
  have hrow : row.field = x.J v := by
    change x.J (G.V r'.1.val (ket r'.2) (J.softIso j.soft)) = _
    rw [hv, J.vacuum, housingGrid_vacuum_field grid hgrid]
  have hN := compactOccupation_numberGraph (grid.zero r')
  have hz := housingHighFock_belt_vacuum B (grid.column r')
  obtain ⟨a, hcol, herr⟩ := housing_belt_zero_chart_transfer B hN hz
  refine ⟨⟨a, hcol⟩, ?_, ?_⟩
  · rw [hrow, ← hcol]
    exact herr
  · have hvec : row.vector = placed E (x.J v)
        (P.sector true (loanUp d R row.level) row.number row.rest) row.rotor := by
      change placed E row.field (P.sector row.armed (loanUp d R row.level) row.number row.rest)
        row.rotor = _
      rw [hrow, show row.armed = true from hj]
    rw [hvec]
    exact housing_belt_optical_transfer B optical q cost scale hopt (loanUp d R row.level)
      row.number row.rest row.rotor hN hz

end Grid

section CoherentEmit

open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open private norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff
open private write_at from QG.Scalar.BlackHoles.Records.Outgoing.SampledContactGate

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ} {first : ℕ}
  {m : LevelIndex d R s₀ → ℕ} {U : LevelIndex d R s₀ → Set ℝ}
  {E : Base x d R} {T : Ports E t} {J : HousingTensor G} {P : PortBank T}

/-- The nonscalar optical action on the original coherent emit trajectory
has the uniform grid graph bound. The distinct contact occupations make
the errors orthogonal for arbitrary complex superposition coefficients. -/
theorem bodyContactOrdinary_vacuum_optical_bound (B : Belt x H route δ)
    (grid : HousingGridFamily x p first m U)
    (hgrid : ∀ (s : Fin (s₀ + 1)) u w, G.V s.val u (housingSoftIso x R d.ζ w) =
      housingGridPair grid.column grid.orthonormal s u w)
    (weight : ℝ) (hweight : ∀ r, Real.sqrt ((1 + ((seedSize (m r) true + 3 : ℕ) : ℝ))^3) ≤ weight)
    (hR : 0 < R) (u : t.Port) (draw : Draw t) (j : JointColumn J P) (r : LevelIndex d R s₀)
    (hr : j.level = some r) (hj : j.armed = true) (hv : j.soft = J.softVacuum)
    (ha : r.1.val + t.freq u * j.number u 0 ≤ s₀) (s ρ : ℝ)
    (optical : ℝ → Op E.kit.H) (q cost scale : ℝ) (hopt : B.onStock P optical q cost scale) :
    let v := bodyContactOrdinary hR u draw j (s, ρ)
    ‖optical q v - (scale * cost) • v‖ ≤
      (|scale| * ((guard d R : ℝ) * ‖B.generator q‖) * (δ * weight)) * ‖v‖ := by
  dsimp only
  let row := bodyContactRow u j r ha
  let K := |scale| * ((guard d R : ℝ) * ‖B.generator q‖) * (δ * weight)
  let Q := optical q - (scale * cost) • (1 : Op E.kit.H)
  have hδ : 0 ≤ δ := by
    have hN := compactOccupation_numberGraph (grid.zero r)
    have hc := (B.control.close _ _ hN).1
    have hn : 0 < Real.sqrt ((1 + ((seedSize (m r) true + 3 : ℕ) : ℝ))^3) *
        ‖(grid.column r : x.H.E)‖ := by
      rw [show ‖(grid.column r : x.H.E)‖ = 1 from grid.orthonormal.1 r]
      positivity
    by_contra! hh
    exact (not_lt_of_ge ((norm_nonneg _).trans hc)) (mul_neg_of_neg_of_pos hh hn)
  have hw : 0 ≤ weight := (Real.sqrt_nonneg _).trans (hweight r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hrow k : ‖Q (row k).vector‖ ≤ K * ‖(row k).vector‖ := by
    let r' := contactRowLevel u ha
      (contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) r.2.isLt).1 k
    let v : x.H.E := grid.column r'
    have hf : (row k).field = x.J v := by
      change x.J (G.V r'.1.val (ket r'.2) (J.softIso j.soft)) = _
      rw [hv, J.vacuum, housingGrid_vacuum_field grid hgrid]
    have hnorm : ‖(row k).vector‖ = ‖v‖ * (‖(row k).rest‖ * ‖(row k).rotor‖) := by
      rw [JointColumn.vector, E.placed.norm_map, pairNorm, pairNorm, hf, x.J.norm_map,
        (P.sector _ _ _).norm_map]
    have hh := (bodyContactRow_vacuum_optical_transfer B grid hgrid u j r hj hv ha
      optical q cost scale hopt k).2.2.2
    refine hh.trans ?_
    change (|scale| * ((guard d R : ℝ) * ‖B.generator q‖) *
        (δ * (Real.sqrt ((1 + ((seedSize (m r') true + 3 : ℕ) : ℝ))^3) * ‖v‖))) *
          (‖(row k).rest‖ * ‖(row k).rotor‖) ≤ _
    rw [hnorm]
    dsimp only [K]
    simp only [mul_assoc]
    gcongr
    exact hweight r'
  have hform k : Q (row k).vector = placed E
      (scale • cappedBeltGenerator B q (row k).field)
      (P.sector true (loanUp d R (row k).level) (row k).number (row k).rest) (row k).rotor := by
    let b := loanUp d R (row k).level
    let n := (row k).number
    let z := (row k).rest
    let y := (row k).rotor
    let put := pairWith (transportSplit E.kit.split E.placed.symm) (E.extras.pair (P.sector true b n z) y)
    have hp (w : x.H.E) : put w = placed E w (P.sector true b n z) y := by
      change E.placed.symm.symm (E.kit.split.pair w _) = _
      simp [placed]
    have hvec : (row k).vector = put (row k).field := by
      rw [hp, JointColumn.vector, show (row k).armed = true from hj]
      rfl
    let v := (row k).field
    have hS := belt_optical_onStock_product B optical q cost scale hopt b n z y v
    dsimp only at hS
    simp only [← hp] at hS
    change Q (row k).vector = placed E (scale • cappedBeltGenerator B q v) (P.sector true b n z) y
    rw [hvec, ← hp]
    change optical q (put v) - (scale * cost) • put v = _
    rw [hS, map_add, show put (cost • v) = cost • put v from (put.restrictScalars ℝ).map_smul _ _,
      smul_add, smul_smul, add_sub_cancel_right]
    exact ((put.restrictScalars ℝ).map_smul scale (cappedBeltGenerator B q v)).symm
  have horth : Pairwise fun k l => ⟪Q (row k).vector, Q (row l).vector⟫_ℂ = 0 := by
    intro k l hkl
    have hn : (row k).number ≠ (row l).number := by
      intro he
      apply hkl
      apply Fin.ext
      simpa only [row, bodyContactRow, write_at] using congrFun (congrFun he u) 0
    rw [hform, hform]
    simp only [placed, E.placed.inner_map_map, E.kit.split.inner, E.extras.inner]
    rw [P.separated _ _ _ _ _ _ _ _ (fun he => hn (congrArg (fun a : Bool × Bool × PortOccupations t => a.2.2) he)),
      zero_mul, mul_zero]
  obtain ⟨α, _, _, hexp, _, hover⟩ := bodyContactOrdinary_finite_block hR u draw j r hr hj ha
  change ‖Q (bodyContactOrdinary hR u draw j (s, ρ))‖ ≤ _
  rw [hexp, map_sum]
  simp only [map_smul]
  apply le_of_sq_le_sq _ (mul_nonneg hK (norm_nonneg _))
  have hsm {v : _ → E.kit.H.E} (horth : Pairwise fun k l => ⟪v k, v l⟫_ℂ = 0) :
      Pairwise fun k l => ⟪α k (s, ρ) • v k, α l (s, ρ) • v l⟫_ℂ = 0 := by
    intro k l hkl
    rw [inner_smul_left, inner_smul_right, horth hkl, mul_zero, mul_zero]
  rw [norm_sum_sq _ _ (hsm horth), mul_pow, norm_sum_sq _ _ (hsm hover), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul, norm_smul, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hrow k) (norm_nonneg _)

end CoherentEmit

section Relay

variable {w : ScalarModel.Field x} {J : ℝ} {f : Factors x} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {K : QG.Canonical.BH.System w f J F}
  {A : QG.Canonical.BH.Occupation K} {i : Bool} {h : R ≥ A.first} {ε C : ℝ}

open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)

/-- The preceding coherent estimate with the actual run's belt, scalar,
ramp, and installed optical command at the physical date `s + ρ`. -/
theorem run_bodyContact_vacuum_optical_bound {Q : Plan M A i h d ε C δ} {draw : Q.Settings}
    (V : Run Q draw) {first : ℕ} {m : LevelIndex d R Q.start → ℕ} {U : LevelIndex d R Q.start → Set ℝ}
    (grid : HousingGridFamily x p first m U)
    (hgrid : ∀ (s : Fin (Q.start + 1)) u w, Q.level.V s.val u (housingSoftIso x R d.ζ w) =
      housingGridPair grid.column grid.orthonormal s u w)
    (weight : ℝ) (hweight : ∀ r, Real.sqrt ((1 + ((seedSize (m r) true + 3 : ℕ) : ℝ))^3) ≤ weight)
    (hR : 0 < R) (u : Q.timing.Port) (j : JointColumn V.commands.housing V.commands.portBank)
    (r : LevelIndex d R Q.start) (hr : j.level = some r) (hj : j.armed = true)
    (hv : j.soft = V.commands.housing.softVacuum)
    (ha : r.1.val + Q.timing.freq u * j.number u 0 ≤ Q.start) (s ρ : ℝ) :
    let B := V.pulses.joint.belt
    let q := s + ρ
    let cost := V.pulses.joint.scalar * guard d R * bandwidth R
    let scale := V.pulses.joint.ramp q
    let v := bodyContactOrdinary hR u draw j (s, ρ)
    ‖V.commands.opticalPart q v - (scale * cost) • v‖ ≤
      (scale * ((guard d R : ℝ) * ‖B.generator q‖) * (δ * weight)) * ‖v‖ := by
  dsimp only
  have he := bodyContactOrdinary_vacuum_optical_bound V.pulses.joint.belt grid hgrid weight hweight
    hR u draw j r hr hj hv ha s ρ V.commands.opticalPart (s + ρ) _ _ (V.pulses.joint.adjusted (s + ρ))
  simpa only [abs_of_nonneg (V.pulses.joint.switch.2.1 (s + ρ)).1] using he

/-- An installed relay generator keeps the same field and rotor factors.
This identity applies also to an earlier relay during the chosen emit. -/
theorem run_relay_op_preserves_field {Q : Plan M A i h d ε C δ} {draw : Q.Settings}
    (V : Run Q draw) (u : Q.timing.Port) (j : Fin (relays d R)) (q : ℝ)
    (a b : Bool) (n : PortOccupations Q.timing) (z : V.commands.portBank.spectators.E)
    (y : Q.base.frame.body.E) (v : x.H.E) :
    let g := V.commands.chain u j
    let P := V.commands.portBank
    g.op q (placed Q.base v (P.sector a b n z) y) =
      placed Q.base v ((Real.pi / 2 * g.shape q) •
        (P.sector a b n z - P.sector a b (hop n u j) z)) y := by
  dsimp only
  let g := V.commands.chain u j
  let P := V.commands.portBank
  let U := Q.base.placed.toLinearIsometry.toContinuousLinearMap.comp
    ((pairWith (swapLegs Q.base.kit.split) v).comp (pairWith Q.base.extras y))
  change g.op q (U (P.sector a b n z)) = U (_ • (_ - _))
  rw [(V.pulses.joint.generators u).2.2 j q]
  by_cases hq : q ∈ Icc g.first g.last
  · have he := V.pulses.joint.exchange u j q hq a b n z y v
    change g.applied q (U (P.sector a b n z)) = U (P.sector a b (hop n u j) z) at he
    change (Real.pi / 2 * g.shape q) •
      (U (P.sector a b n z) - g.applied q (U (P.sector a b n z))) = _
    rw [he, show U ((Real.pi / 2 * g.shape q) • (P.sector a b n z - P.sector a b (hop n u j) z)) =
      (Real.pi / 2 * g.shape q) • U (P.sector a b n z - P.sector a b (hop n u j) z) from
        (U.restrictScalars ℝ).map_smul _ _, map_sub]
  · have hzero : g.shape q = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      hq (Ioo_subset_Icc_self (g.envelope.2.2.2 hs))
    change ((Real.pi / 2 * g.shape q) • ((1 : Op Q.base.kit.H) - g.applied q))
      (U (P.sector a b n z)) =
      U ((Real.pi / 2 * g.shape q) • (P.sector a b n z - P.sector a b (hop n u j) z))
    simp only [hzero, mul_zero, zero_smul, map_zero, zero_apply]

end Relay

end QG.Scalar.Records
