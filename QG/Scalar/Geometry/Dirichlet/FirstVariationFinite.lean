import QG.Scalar.Geometry.Dirichlet.FirstVariationParts

/-! Local finiteness and the compact action difference before stationarity. -/

noncomputable section
open Filter Matrix Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

private theorem slot_zero_near {u : Aux} {x : Space3} (hx : x ∉ auxiliarySupport u)
    (i : AuxiliarySlot) : auxiliarySlot u i =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => hx (mem_iUnion.mpr ⟨i,h⟩)

private theorem spatialDerivative_eq_near {x : Space3} {f g : Function3}
    (h : f =ᶠ[𝓝 x] g) (i : Axis) : partialD f i x = partialD g i x := by
  unfold partialD
  rw [h.fderiv_eq (𝕜 := ℝ)]

theorem baseDensityCoords_eq_outside {c : Constants} {y : Amp} {a v w : Aux} {x : Space3}
    (hx : x ∉ auxiliarySupport v ∪ auxiliarySupport w) (t s : ℝ) :
    let b := a + t • v + s • w
    baseDensityValues c y b x = baseDensityValues c y a x ∧
      baseDensityRates c y b x = baseDensityRates c y a x := by
  intro b
  have hSlot (i : AuxiliarySlot) :
      auxiliarySlot b i =ᶠ[𝓝 x] auxiliarySlot a i := by
    dsimp only [b]
    rw [auxiliarySlot_plane]
    filter_upwards [slot_zero_near (fun h => hx (Or.inl h)) i,
      slot_zero_near (fun h => hx (Or.inr h)) i] with z h₁ h₂
    simp only [Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, smul_zero, add_zero]
  have hu : b.1.1 =ᶠ[𝓝 x] a.1.1 := hSlot (false,none)
  have hY (i : Axis) : b.1.2 i =ᶠ[𝓝 x] a.1.2 i := hSlot (false,some i)
  have hn : b.2.1 =ᶠ[𝓝 x] a.2.1 := hSlot (true,none)
  have hV (i : Axis) : b.2.2 i =ᶠ[𝓝 x] a.2.2 i := hSlot (true,some i)
  have hm : (Energy.data y).metric c (Energy.potentials b) =ᶠ[𝓝 x]
      (Energy.data y).metric c (Energy.potentials a) := by
    filter_upwards [hu] with z hz
    simp only [Fields.metric, Energy.potentials, hz]
  have hp : (Energy.data y).momentum c (Energy.potentials b) x =
      (Energy.data y).momentum c (Energy.potentials a) x := by
    simp only [Fields.momentum, Energy.potentials, fun i j => spatialDerivative_eq_near (hY i) j]
  have hmD (k i j : Axis) :
      entryD ((Energy.data y).metric c (Energy.potentials b)) k i j x =
        entryD ((Energy.data y).metric c (Energy.potentials a)) k i j x :=
    spatialDerivative_eq_near (hm.mono fun _ hz => congrArg (fun M : Mat3 => M i j) hz) k
  constructor
  · simp only [baseDensityValues, densityValues, Energy.multipliers, hm.eq_of_nhds, hn.eq_of_nhds,
      fun i => (hV i).eq_of_nhds]
  · simp only [baseDensityRates, densityRates, Energy.multipliers, hmD, hp,
      fun k => spatialDerivative_eq_near hn k, fun i k => spatialDerivative_eq_near (hV i) k]

private theorem compactChange_integrable {f g : Function3} {K : Set Space3}
    (hK : IsCompact K) (hf : Integrable f) (hg : Continuous g) (he : ∀ x ∉ K, g x = f x) :
    Integrable g := by
  have hgK : Integrable (K.indicator g) volume := (integrable_indicator_iff hK.measurableSet).2 (hg.continuousOn.integrableOn_compact hK)
  refine (hgK.add (hf.indicator hK.measurableSet.compl)).congr (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simp [hx]
  · simpa only [Pi.add_apply, indicator_of_notMem hx, indicator_of_mem (show x ∈ Kᶜ from hx), zero_add]
      using (he x hx).symm

private theorem auxFields_plane_smooth {a v w : Aux}
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) (t s : ℝ) :
    ∀ f ∈ auxFields (a + t • v + s • w), ContDiff ℝ 2 f := by
  intro f hf
  obtain ⟨i,rfl⟩ := mem_auxFields_iff.mp hf
  rw [auxiliarySlot_plane]
  exact ((ha _ (auxiliarySlot_mem a i)).add
    (((hv _ (auxiliarySlot_mem v i)).2 2).const_smul t)).add
      (((hw _ (auxiliarySlot_mem w i)).2 2).const_smul s)

/-- Local finiteness of all defining summands on each compact test plane.
No critical equation for the base point is needed. -/
theorem finite_zeroSource_plane_of_contDiff_two {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, Energy.finite c y 0 (a + p.1 • v + p.2 • w) := by
  let K := auxiliarySupport v ∪ auxiliarySupport w
  have hK : IsCompact K := (auxiliarySupport_compact hv).union (auxiliarySupport_compact hw)
  filter_upwards [Energy.plane_margins hr hv hw] with p hp
  let b := a + p.1 • v + p.2 • w
  obtain ⟨hbulk,hlapse,hshift⟩ := canonicalParts_continuous_of_contDiff_two
    (regularPoint_of_contDiff_two_variations ha hy hv hw p.1 p.2 hp) hy
    (auxFields_plane_smooth ha hv hw p.1 p.2)
  have hE (x : Space3) (hx : x ∉ K) := baseDensityCoords_eq_outside
    (c := c) (y := y) (a := a) hx p.1 p.2
  refine ⟨compactChange_integrable hK hf.1 hbulk (fun x hx => ?_),
    compactChange_integrable hK hf.2.1 hlapse (fun x hx => ?_),
    fun i => compactChange_integrable hK (hf.2.2.1 i) (hshift i) (fun x hx => ?_), ?_⟩
  · simp only [bulk_eq_canonicalPart, (hE x hx).1, (hE x hx).2]
  · simp only [lapse_eq_canonicalPart, (hE x hx).1, (hE x hx).2]
  · simp only [shift_eq_canonicalPart, (hE x hx).1, (hE x hx).2]
  · rw [show Energy.source c y 0 b = 0 from funext fun x => Energy.source_off c y 0 b x rfl]
    exact integrable_zero _ _ _

private theorem firstAuxDensity_hasIntegral {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hf : Energy.finite c y 0 a) :
    Integrable (firstAuxDensity c y a) ∧ Energy.action c y 0 a = ∫ x, firstAuxDensity c y a x := by
  have he (x : Space3) : Energy.density c y 0 a x = firstAuxDensity c y a x := by
    rw [Energy.density_eq_first hr, Energy.source_off c y 0 a x rfl, add_zero]
    rfl
  have h := Energy.integral_density hf
  rw [funext he] at h
  exact ⟨h.1,h.2.symm⟩

/-- Exact compact spatial representation of the action on the plane near zero,
under regularity and finiteness alone. -/
theorem compact_zeroSource_plane_difference_of_contDiff_two {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      Energy.action c y 0 (a + p.1 • v + p.2 • w) - Energy.action c y 0 a =
        ∫ x in auxiliarySupport v ∪ auxiliarySupport w,
          firstAuxDensity c y (a + p.1 • v + p.2 • w) x - firstAuxDensity c y a x := by
  let K := auxiliarySupport v ∪ auxiliarySupport w
  have hK := (auxiliarySupport_compact hv).union (auxiliarySupport_compact hw)
  have hA := firstAuxDensity_hasIntegral hr hf
  filter_upwards [finite_zeroSource_plane_of_contDiff_two hr hy ha hf hv hw, Energy.plane_margins hr hv hw] with p hp hm
  let b := a + p.1 • v + p.2 • w
  have hB := firstAuxDensity_hasIntegral
    (regularPoint_of_contDiff_two_variations ha hy hv hw p.1 p.2 hm) hp
  change Energy.action c y 0 b - Energy.action c y 0 a = _
  rw [hB.2, hA.2, ← integral_sub hB.1 hA.1, ← integral_indicator hK.measurableSet]
  apply integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
  · obtain ⟨hV,hD⟩ := baseDensityCoords_eq_outside (c := c) (y := y) (a := a) hx p.1 p.2
    have he : firstAuxDensity c y b x = firstAuxDensity c y a x := by
      simp only [firstAuxDensity, firstDensity_eq_ratePair]
      change densityRatePair c (baseDensityValues c y b x) (baseDensityRates c y b x) (baseDensityRates c y b x) =
        densityRatePair c (baseDensityValues c y a x) (baseDensityRates c y a x) (baseDensityRates c y a x)
      rw [hV,hD]
    rw [indicator_of_notMem hx, he, sub_self]

theorem finite_zeroSource_plane {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, Energy.finite c y 0 (a + p.1 • v + p.2 • w) :=
  finite_zeroSource_plane_of_contDiff_two hr hy (fun f hf => ha f hf 2) hf hv hw

theorem compact_zeroSource_plane_difference {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      Energy.action c y 0 (a + p.1 • v + p.2 • w) - Energy.action c y 0 a =
        ∫ x in auxiliarySupport v ∪ auxiliarySupport w,
          firstAuxDensity c y (a + p.1 • v + p.2 • w) x - firstAuxDensity c y a x :=
  compact_zeroSource_plane_difference_of_contDiff_two hr hy (fun f hf => ha f hf 2) hf hv hw

end QG.Scalar.Geometry
