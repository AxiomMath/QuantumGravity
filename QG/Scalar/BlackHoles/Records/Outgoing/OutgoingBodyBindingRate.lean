import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph
import QG.Scalar.BlackHoles.Records.Outgoing.HousingWeightedPin
import QG.Scalar.BlackHoles.Records.Outgoing.PrepinEndpoint
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

/-! Preserve the logarithmic mesh rate through the fixed-row binding. The
physical commutator is evaluated on the installed image of the same band. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open QG.Scalar.Binding

namespace QG.Scalar.Records

open private prepinHousingFree from QG.Scalar.BlackHoles.Records.Outgoing.PrepinEndpoint

variable {c : Constants}

/-- The kinetic graph defect on the installed bin image adds to the
logarithmic-bin defect, with the lower endpoint of the source band explicit. -/
theorem fixedPrice_graph_of_installed_bins (x : Realized c)
    (fixed : Op x.H) (compressed : Spectrum x.H) (V : Op x.H) (W : Unitary x.H x.H)
    (hfixed : IsStarProjection fixed)
    (commutes : ∀ S, MeasurableSet S → Commute fixed (compressed.P S))
    (preserves : ∀ i, ∀ k : Fin (BindingMesh.count i), ∀ u : x.H.E,
      fixed u = u → compressed.P (BindingMesh.bin i k) u = u →
      (normalizedOrdinaryKinetic x).P (BindingMesh.bin i k) (V u) = V u)
    (transport : ∀ v : x.H.E, fixed v = v → W (V v) = x.J v)
    {l r η : ℝ} (hl : 0 ≤ l) (hη : 0 ≤ η)
    (physical : ∀ v z : x.H.E, fixed v = v → compressed.P (Icc l r) v = v →
      (normalizedOrdinaryKinetic x).P (BindingMesh.bandHull l r) (V v) = V v →
      Graph (normalizedOrdinaryKinetic x).operator (V v) z →
      ∃ y, Graph (normalizedTrueEnergy x).operator (W (V v)) y ∧ ‖y - W z‖ ≤ η * ‖V v‖)
    {v w : x.H.E} (hv : fixed v = v) (hb : compressed.P (Icc l r) v = v)
    (hw : Graph compressed.operator v w) :
    ∃ y, Graph (housingMassSpectrum x).operator (x.J v) y ∧
      ‖y - x.J w‖ ≤ (Real.exp (1 - l) + η) * ‖V‖ * ‖v‖ := by
  let A := normalizedOrdinaryKinetic x
  let T := V.comp fixed
  have hT : ‖T‖ ≤ ‖V‖ :=
    (ContinuousLinearMap.opNorm_comp_le V fixed).trans
      ((mul_le_mul_of_nonneg_left hfixed.norm_le (norm_nonneg V)).trans_eq (mul_one _))
  have hpres (i : ℕ) (k : Fin (BindingMesh.count i)) (u : x.H.E)
      (hu : compressed.P (BindingMesh.bin i k) u = u) :
      A.P (BindingMesh.bin i k) (T u) = T u := by
    have hp : fixed (fixed u) = fixed u := DFunLike.congr_fun hfixed.isIdempotentElem u
    have he := DFunLike.congr_fun (commutes (BindingMesh.bin i k) measurableSet_Ico).eq.symm u
    change compressed.P (BindingMesh.bin i k) (fixed u) = fixed (compressed.P (BindingMesh.bin i k) u) at he
    rw [hu] at he
    exact preserves i k (fixed u) hp he
  have hwfix : fixed w = w := by
    have he := FixedTableSpectrum.graph_project compressed fixed hfixed.isIdempotentElem commutes hw
    rw [hv] at he
    exact graphUnique he hw
  have hvT : T v = V v := congrArg V hv
  have hwT : T w = V w := congrArg V hwfix
  have hBand := BindingMesh.map_band A compressed T hpres hl hb
  obtain ⟨z, hz, hBind⟩ := BindingMesh.bandGraphTransfer A compressed T hpres hl hb hw
  rw [hvT] at hBand hz
  rw [hwT] at hBind
  obtain ⟨y, hy, hPhys⟩ := physical v z hv hb hBand hz
  rw [transport v hv] at hy
  have hy' : Graph (housingMassSpectrum x).operator (x.J v) y := by
    apply (housingMassSpectrum_graph x _ _).mpr
    have hm : c.mass ≠ 0 := (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)).ne'
    have he : c.mass⁻¹ • c.mass • y = y := by
      rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
    exact (normalizedTrueEnergy_graph x _ _).mp (he.symm ▸ hy)
  refine ⟨y, hy', ?_⟩
  rw [← transport w hwfix]
  have hsplit : y - W (V w) = (y - W z) + W (z - V w) := by rw [map_sub]; abel
  rw [hsplit]
  calc
    _ ≤ ‖y - W z‖ + ‖W (z - V w)‖ := norm_add_le _ _
    _ ≤ η * (‖V‖ * ‖v‖) + Real.exp (1 - l) * ‖V‖ * ‖v‖ := by
      rw [W.norm_map]
      exact add_le_add (hPhys.trans (mul_le_mul_of_nonneg_left (V.le_opNorm v) hη))
        (hBind.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le) (norm_nonneg _)))
    _ = _ := by ring

/-- With the actual final identification, the physical input is an ordinary
kinetic commutator of placement, regularization and the radial map. The
particle map cancels on its exact installed image. -/
theorem fixedPrice_graph_of_ordinary_binding (x : Realized c) (f : Factors x)
    (fixed : Op x.H) (compressed : Spectrum x.H)
    (hfixed : IsStarProjection fixed)
    (commutes : ∀ S, MeasurableSet S → Commute fixed (compressed.P S))
    (identifies : x.J = f.finalMap) (hMap : x.energyMap = f.particle.symm.trans f.radial)
    (unmoved : ∀ v, f.occupied (fixed v) = fixed v ∧ f.finalMap (fixed v) = f.stopped (fixed v))
    (preserves : ∀ i, ∀ k : Fin (BindingMesh.count i), ∀ u : x.H.E,
      fixed u = u → compressed.P (BindingMesh.bin i k) u = u →
      (normalizedOrdinaryKinetic x).P (BindingMesh.bin i k) (f.binding u) = f.binding u)
    {l r η : ℝ} (hl : 0 ≤ l) (hη : 0 ≤ η)
    (ordinary : ∀ v z : x.H.E, fixed v = v → compressed.P (Icc l r) v = v →
      (normalizedOrdinaryKinetic x).P (BindingMesh.bandHull l r) (f.binding v) = f.binding v →
      Graph (normalizedOrdinaryKinetic x).operator (f.binding v) z →
      let U := (f.placement.trans f.regular).trans f.radial
      ∃ y, Graph (normalizedOrdinaryKinetic x).operator (U (f.binding v)) y ∧
        ‖y - U z‖ ≤ η * ‖f.binding v‖)
    {v w : x.H.E} (hv : fixed v = v) (hb : compressed.P (Icc l r) v = v)
    (hw : Graph compressed.operator v w) :
    ∃ y, Graph (housingMassSpectrum x).operator (x.J v) y ∧
      ‖y - x.J w‖ ≤ (Real.exp (1 - l) + η) * ‖v‖ := by
  let V := unitaryOp f.binding
  let W := (f.placement.trans f.regular).trans f.particle
  let U := (f.placement.trans f.regular).trans f.radial
  have hU (z : x.H.E) : x.energyMap (W z) = U z := by
    simp [W, U, hMap]
  have hW (v' : x.H.E) (hv' : fixed v' = v') : W (V v') = x.J v' := by
    have h := unmoved v'
    rw [hv'] at h
    rw [identifies, h.2]
    change f.particle (f.regular (f.placement (f.binding v'))) =
      f.particle (f.regular (f.placement (f.binding (f.occupied v'))))
    rw [h.1]
  have hphys (v' z : x.H.E) (hf : fixed v' = v') (hb' : compressed.P (Icc l r) v' = v')
      (hvb : (normalizedOrdinaryKinetic x).P (BindingMesh.bandHull l r) (V v') = V v')
      (hg : Graph (normalizedOrdinaryKinetic x).operator (V v') z) :
      ∃ y, Graph (normalizedTrueEnergy x).operator (W (V v')) y ∧ ‖y - W z‖ ≤ η * ‖V v'‖ := by
    obtain ⟨y, hy, hyb⟩ := ordinary v' z hf hb' hvb hg
    refine ⟨x.energyMap.symm y, (BindingTrueGraph.normalizedGraph x _ _).mpr ?_, ?_⟩
    · rw [hU, x.energyMap.apply_symm_apply]
      exact hy
    · rwa [← x.energyMap.norm_map, map_sub, x.energyMap.apply_symm_apply, hU]
  obtain ⟨y, hy, he⟩ :=
    fixedPrice_graph_of_installed_bins x fixed compressed V W hfixed commutes preserves hW hl hη hphys hv hb hw
  refine ⟨y, hy, he.trans ?_⟩
  have hV : ‖V‖ ≤ 1 := f.binding.toLinearIsometry.norm_toContinuousLinearMap_le
  gcongr
  exact (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (mul_one _)

/-- The time comparison in the mass-scaled clock. The same fixed band is
invariant under the comparison evolution, so the first-graph rate is
multiplied only by the absolute signed time. -/
theorem fixedPrice_wait_of_graph (x : Realized c) (fixed : Op x.H)
    (compressed : Spectrum x.H) {l r K : ℝ}
    (commutes : ∀ S, MeasurableSet S → Commute fixed (compressed.P S))
    (hcompare : ∀ v z : x.H.E, fixed v = v → compressed.P (Icc l r) v = v →
      Graph compressed.operator v z →
      ∃ y, Graph (housingMassSpectrum x).operator (x.J v) y ∧ ‖y - x.J z‖ ≤ K * ‖v‖)
    {v : x.H.E} (hf : fixed v = v) (hb : compressed.P (Icc l r) v = v) (t : ℝ) :
    ‖x.wait (c.length * t) (x.J v) - x.J (compressed.bounded (forward 1 t) v)‖ ≤
      |t| * (K * ‖v‖) := by
  let waveU (S : Spectrum x.H) (s : ℝ) : Unitary x.H x.H :=
    unitaryPhase S (waveBB s) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hStone (S : Spectrum x.H) : Stone S (waveU S) := stoneOfGroup _ fun _ _ => rfl
  let I := Icc l r
  have hI : MeasurableSet I := measurableSet_Icc
  obtain ⟨n, hn⟩ := exists_nat_ge (max |l| |r|)
  have hsub : I ⊆ band (freq : ℝ → ℂ) n := by
    intro e he
    change ‖freq e‖ ≤ (n : ℝ)
    rw [show freq e = (e : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [he.1, le_abs_self (-l), abs_neg l, le_max_left |l| |r|],
      he.2.trans ((le_abs_self r).trans ((le_max_right |l| |r|).trans hn))⟩
  have hcut : compressed.P (band freq n) v = v := by
    have he := compressed.inter (band freq n) I (bandMeas freqMeas n) hI
    rw [inter_eq_right.mpr hsub] at he
    have he' := DFunLike.congr_fun he v
    change compressed.P I v = compressed.P (band freq n) (compressed.P I v) at he'
    rwa [hb, eq_comm] at he'
  have hw := cutGraph compressed freqMeas v n
  rw [hcut] at hw
  let w := compressed.bounded (cut freq n) v
  have hGap (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      ∃ y, Graph (housingMassSpectrum x).operator (x.J (waveU compressed (-t * s) v)) y ∧
        ‖x.J (waveU compressed (-t * s) w) - y‖ ≤ K * ‖v‖ := by
    let d := -t * s
    let V := waveU compressed d
    have hFD := DFunLike.congr_fun
      (QG.Scalar.Fields.bounded_commutes_of_events compressed fixed commutes (waveBB d)).eq v
    change fixed (V v) = V (fixed v) at hFD
    rw [hf] at hFD
    have hBD := DFunLike.congr_fun (QG.Scalar.Fields.bounded_commutes_of_events compressed
      (compressed.P I) (fun S hS => by
        show compressed.P I * compressed.P S = compressed.P S * compressed.P I
        rw [← compressed.inter _ _ hI hS, ← compressed.inter _ _ hS hI, inter_comm]) (waveBB d)).eq v
    change compressed.P I (V v) = V (compressed.P I v) at hBD
    rw [hb] at hBD
    obtain ⟨y, hy, he⟩ := hcompare (V v) (V w) hFD hBD (boundedPreserves freqMeas (waveBB d) hw)
    refine ⟨y, hy, ?_⟩
    rwa [V.norm_map, norm_sub_rev] at he
  have h := QG.Scalar.Fields.response_stone_wait_comparison (hStone (housingMassSpectrum x))
    (hStone compressed) x.J hw (-t) hGap
  change ‖x.J (compressed.bounded (wave (-t)) v) -
      (housingMassSpectrum x).bounded (wave (-t)) (x.J v)‖ ≤ |-t| * (K * ‖v‖) at h
  simpa only [norm_sub_rev, abs_neg, forwardWave, div_one, prepinHousingFree] using h

end QG.Scalar.Records
