import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialADM
import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.ForwardRates.PositionInput
import QG.Scalar.Geometry.Dirichlet.Weighted

/-! Physical end, integrability and metric margins for the canonical carrier witness. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

theorem reconstructedAux_graph_slot_memLp_six {s : ℕ} (hs : 1 ≤ s) (Q t : ℝ)
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) :
    MemLp (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) 6 volume := by
  apply memLp_six_of_decay ((reconstructedAux_graph_slot_contDiff_order Q t z j).of_le
    (by exact_mod_cast hs)) (fun i => reconstructedAux_graph_slot_partialD_memLp_two hs Q t z j i)
  rw [← Metric.cobounded_eq_cocompact]
  exact reconstructedAux_graph_slot_end Q t z j

private theorem densityValueOffset_coords_lt {H : DensityValues} {δ : ℝ} (hδ : 0 < δ)
    (h : ‖densityValueOffset H‖ < δ) : ‖H.coords - ((fun i j => kr i j), 0, 0)‖ < δ := by
  have h := (pi_norm_lt_iff hδ).mp h
  rw [Prod.norm_def, Prod.norm_def]
  exact max_lt ((pi_norm_lt_iff hδ).mpr fun i => (pi_norm_lt_iff hδ).mpr fun j => h (.inl (i,j)))
    (max_lt (by simpa only [Prod.snd_sub, Prod.fst_sub, sub_zero, DensityValues.coords,
          densityValueOffset] using h (.inr (.inl ())))
      ((pi_norm_lt_iff hδ).mpr fun i => by
        simpa only [Prod.snd_sub, sub_zero, DensityValues.coords, densityValueOffset] using h (.inr (.inr i))))

private theorem baseDensityValues_coords_continuous (c : Constants) {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, Continuous f) :
    Continuous (fun x => (baseDensityValues c y a x).coords) := by
  have hu : Continuous a.1.1 := ha _ (auxiliarySlot_mem a (false, none))
  have hn : Continuous a.2.1 := ha _ (auxiliarySlot_mem a (true, none))
  have hV (i : Axis) : Continuous (a.2.2 i) := ha _ (auxiliarySlot_mem a (true, some i))
  have hg (i j : Axis) : Continuous (fun x => spatialMetric c y a x i j) := by
    simp only [spatialMetric, Matrix.of_apply]
    exact ((continuous_const.add hu).mul continuous_const).add
      ((Energy.position_smooth hy (tt i j)).continuous.const_mul c.kappa)
  exact (continuous_pi fun i => continuous_pi fun j => hg i j).prodMk
    (hn.prodMk (continuous_pi hV))

private theorem carrier_margins (c : Constants) :
    ∃ δ > (0 : ℝ), ∀ {y : Amp} {a : Aux}, SmoothEnergy y →
      (∀ x, ‖densityValueOffset (baseDensityValues c y a x)‖ < δ) →
      ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x ∧
        (spatialBlock (liftMetric c y a x + (0 : Space3 → Tensor) x)).PosDef ∧
        (liftMetric c y a x + (0 : Space3 → Tensor) x).det < 0 := by
  obtain ⟨r, hr, hsmall⟩ := small_metric_bounds
  let δ : ℝ := min r (1 / 2)
  have hδ : 0 < δ := lt_min hr (by norm_num)
  refine ⟨δ, hδ, fun {y a} hy h x => ?_⟩
  have hv := (pi_norm_lt_iff hδ).mp (h x)
  have hsym : (spatialMetric c y a x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [spatialMetric, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hy i j).1, show kr i j = kr j i by simp [kr, eq_comm]]
  have hEntry (i j : Axis) : ‖spatialMetric c y a x i j - kr i j‖ < r :=
    (hv (.inl (i,j))).trans_le (min_le_left _ _)
  have hh₀ := (hsmall _ hsym hEntry).1
  have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hg : (spatialMetric c y a x).PosDef := by
    simpa only [sub_add_cancel] using hh₀.add hI
  have hvn : |a.2.1 x| < (1 / 2 : ℝ) := (hv (.inr (.inl ()))).trans_le (min_le_right _ _)
  have hn : 0 < 1 + a.2.1 x := by linarith only [(abs_lt.mp hvn).1]
  exact ⟨hg, hn, zeroSource_margins hg hn⟩

/-- For every admissible finite order, the priced carrier has all physical
Dirichlet bounds, canonical action summands and metric margins on every
phase slice. The same witness satisfies the compact-test weak ADM identity. -/
theorem exists_initialCarrierFourierADM_finite {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ f ∈ auxFields (a t), ContDiff ℝ s f ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
            (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det ∧
            (spatialMetric c y (a t) x).PosDef ∧ 0 < 1 + (a t).2.1 x ∧
            (spatialBlock (liftMetric c y (a t) x + (0 : Space3 → Tensor) x)).PosDef ∧
            (liftMetric c y (a t) x + (0 : Space3 → Tensor) x).det < 0) ∧
          Energy.finite c y 0 (a t) ∧
          ∀ v : Aux, QG.ScalarModel.variation v → weakVariation c y (a t) v = 0 := by
  obtain ⟨δ, hδ, hfinite⟩ := zeroSource_finite_of_values_close c
  obtain ⟨r, hr, hmargins⟩ := carrier_margins c
  obtain ⟨L, hL, h⟩ := exists_initialCarrierFourierADM_of_valueBall hs₁ hs c B hB (min δ r) (lt_min hδ hr)
  refine ⟨L, hL, h.mono fun S hS Q u hu => ?_⟩
  obtain ⟨z, hReal, hnorm, hprice, ht⟩ := hS Q u hu
  refine ⟨z, hReal, hnorm, hprice, fun t => ?_⟩
  obtain ⟨y, hy, hread, hreg, hdet, hV, hD, hweak⟩ := ht t
  have hf := hfinite y _ (baseDensityValues_coords_continuous c hy fun f hf => (hreg f hf).continuous)
    (fun x => densityValueOffset_coords_lt hδ ((hV x).trans_le (min_le_left δ r))) hD
  refine ⟨y, hy, hread, ?_, fun x => ⟨hdet x, hmargins hy (fun p => (hV p).trans_le (min_le_right δ r)) x⟩,
    hf, hweak⟩
  intro f hf
  obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
  exact ⟨hreg _ hf, reconstructedAux_graph_slot_end Q t z i,
    fun j => reconstructedAux_graph_slot_partialD_memLp_two hs₁ Q t z i j,
    reconstructedAux_graph_slot_memLp_six hs₁ Q t z i⟩

end QG.Scalar.Geometry.AuxiliaryPrice
