import QG.Scalar.Integration.SlowRows.RegisteredUpperFit
import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceData
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison
import QG.Scalar.Scattering.Delay.DelayGraphLimits
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

/-! The physical pair reference and the two defects of the installed upper fit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson Recognition QG.Approximation
open QG.Canonical QG.Canonical.RadialDelay QG.Canonical.RadialGroup QG.Canonical.UpperClock
open QG.Scalar.Scattering

open private fitted_reduces_class fitted_contains_classReserve reserveProjection
  projection_absorb_right trialClassCell freeClassCell from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fittedOverlap_source from QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison

section Pair

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} {massFloor high : ℝ}
    (hm : M.B < massFloor) (hh : M.B < high)

local notation "Pb" => PhysicalReferenceData.Pb (physicalReferenceData x M hm hh)

theorem physicalPair_freeCell (j : ℕ) :
    cellProjection x M j * Pb = if j = 0 then Pb else 0 :=
  ReferencePair.Pb_cell_range _ (fun _ => physicalCellReference_firstCell x M hm hh) j

variable (F : Fit d V)

private theorem active_zero_of_pair (v : x.H.E)
    (hp : ∀ n, n ≠ 2 → x.F.wave n v =ᵐ[volume] 0) : F.region.active v = 0 := by
  apply wave_extensionality x.F
  intro n
  have hw := F.region.wave n v
  have hz := Fields.wave_zero (ReferencePair.frameSectors x) n
  by_cases hn : n = 2
  · subst n
    filter_upwards [hw, hz] with k hk hz
    change x.F.wave 2 0 k = 0 at hz
    have hout : k ∉ CellRegion.activeSet c d.windows F.region.profiles
        V.blocks.a F.region.carrierStart V.blocks.trialPower 2 := by
      rintro ⟨i, _, _, _, hcount, _⟩
      omega
    rw [hk, ite_eq_right hout, hz]
  · filter_upwards [hw, hp n hn, hz] with k hk hp hz
    change x.F.wave n v k = 0 at hp
    change x.F.wave n 0 k = 0 at hz
    rw [hk, hp, ite_self, hz]

theorem physicalPair_active_zero : F.region.active * Pb = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact active_zero_of_pair F (Pb v) (ReferencePair.Pb_other _ v)

private theorem fitted_zero_of_pair (v : x.H.E)
    (hp : ∀ n, n ≠ 2 → x.F.wave n v =ᵐ[volume] 0) : F.X v = 0 := by
  apply wave_extensionality x.F
  intro n
  have hw := F.union n v
  rw [active_zero_of_pair F v hp] at hw
  by_cases hn : n = 2
  · subst n
    filter_upwards [hw] with k hk
    have hreserve : ¬ freeReserve c V.blocks k := by
      rintro ⟨j, _, _, h | ⟨m, h, _⟩⟩ <;> omega
    rw [hk, ite_eq_right hreserve]
  · have hz := Fields.wave_zero (ReferencePair.frameSectors x) n
    filter_upwards [hw, hp n hn, hz] with k hk hp hz
    change x.F.wave n v k = 0 at hp
    change x.F.wave n 0 k = 0 at hz
    rw [hk, hp, hz, ite_self]

theorem physicalPair_fitted_zero : F.X * Pb = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact fitted_zero_of_pair F (Pb v) (ReferencePair.Pb_other _ v)

private theorem fit_fixed_of_projector_zero (v : x.H.E) (hv : F.X v = 0) :
    F.map v = v ∧ F.map.symm v = v := by
  have h := F.support v
  rw [hv, sub_zero] at h
  refine ⟨h, ?_⟩
  exact (congrArg F.map.symm h).symm.trans (F.map.symm_apply_apply v)

/-- Both directions fix the physical pair projection before any orbit limit. -/
theorem physicalPair_fit_fixed (v : x.H.E) :
    F.map (Pb v) = Pb v ∧ F.map.symm (Pb v) = Pb v :=
  fit_fixed_of_projector_zero F (Pb v) (DFunLike.congr_fun (physicalPair_fitted_zero hm hh F) v)

theorem physicalPair_fittedCell (j : ℕ) :
    fittedCell F.flat M j * Pb = if j = 0 then Pb else 0 := by
  let A : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  have hA : MeasurableSet A :=
    ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico
  have hfree : (1 - F.region.active) * Pb = Pb := by
    rw [sub_mul, one_mul, physicalPair_active_zero hm hh F, sub_zero]
  calc
    fittedCell F.flat M j * Pb = F.flat.P A * (1 - F.region.active) * Pb := by
      rw [mul_assoc, hfree]
      rfl
    _ = x.F.charge.P A * (1 - F.region.active) * Pb := by rw [F.outside A hA]
    _ = cellProjection x M j * Pb := by
      rw [mul_assoc, hfree, ← free_fittedCell_eq]
      rfl
    _ = _ := physicalPair_freeCell hm hh j

theorem physicalPair_registeredCells_zero (j : ℕ) (r : Option ℕ) :
    upperClassReserve V j r * Pb = 0 ∧
      fittedTrialWithoutReserve F j r * Pb = 0 ∧
      fittedFreeWithoutReserve F j r * Pb = 0 := by
  have hX := physicalPair_fitted_zero hm hh F
  have hR := projection_absorb_right F.projection (reserveProjection V j r)
    (fitted_contains_classReserve F j r)
  have hRP : upperClassReserve V j r * Pb = 0 := by
    rw [← hR, mul_assoc, hX, mul_zero]
  have hC := (fitted_reduces_class F j r).eq
  have hXP : (F.X * upperCountClass x V.blocks j r) * Pb = 0 := by
    rw [hC, mul_assoc, hX, mul_zero]
  refine ⟨hRP, ?_, ?_⟩
  · rw [fittedTrialWithoutReserve, sub_mul, hRP, sub_zero, trialClassCell, mul_assoc,
      physicalPair_fittedCell hm hh F]
    split <;> simp_all only [mul_zero]
  · rw [fittedFreeWithoutReserve, sub_mul, hRP, sub_zero, freeClassCell, mul_assoc,
      physicalPair_freeCell hm hh]
    split <;> simp_all only [mul_zero]

theorem physicalPair_registeredPolar_zero
    (hres : 1 ≤ V.blocks.Eres) (j : ℕ) (r : Option ℕ) (h : TrialCellReserve F j r)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let X := fittedTrialWithoutReserve F j r
    let Z := fittedFreeWithoutReserve F j r
    let hX := fittedTrialWithoutReserve_projection F hres j r h
    let hZ := fittedFreeWithoutReserve_projection F hres j r
    let Q := goodOverlap X Z hX hZ a
    let L := fittedPartial X Z hX hZ a
    Q * Pb = 0 ∧ L * Pb = 0 ∧ L.adjoint * Pb = 0 := by
  intro X Z hX hZ Q L
  obtain ⟨_, hXP, hZP⟩ := physicalPair_registeredCells_zero hm hh F j r
  have hQX := projection_absorb_right hX (goodOverlap_projection X Z hX hZ a)
    (fittedOverlap_source X Z hX hZ ha.1)
  have hQP : Q * Pb = 0 := by
    calc
      _ = (Q * X) * Pb := by rw [hQX]
      _ = _ := by rw [mul_assoc, show X * Pb = 0 from hXP, mul_zero]
  have hLQ : L * Q = L := (fittedPartial_spaces X Z hX hZ ha.1).1
  have hLZ : L.adjoint * Z = L.adjoint := by
    change star L * Z = star L
    have hz : Z * L = L := fittedPartial_final_le X Z hX hZ a
    have hstar : star Z = Z := hZ.1.star_eq
    have hback : star (Z * L) = star L := congrArg star hz
    rw [star_mul, hstar] at hback
    exact hback
  refine ⟨hQP, ?_, ?_⟩
  · calc
      _ = (L * Q) * Pb := by rw [hLQ]
      _ = _ := by rw [mul_assoc, hQP, mul_zero]
  · calc
      _ = (L.adjoint * Z) * Pb := by rw [hLZ]
      _ = _ := by rw [mul_assoc, show Z * Pb = 0 from hZP, mul_zero]

/-- Removing the pair component preserves each full displacement on the original column. -/
theorem physicalPair_fit_displacements (v : x.H.E) :
    F.map v - v = F.map (v - Pb v) - (v - Pb v) ∧
      F.map.symm v - v = F.map.symm (v - Pb v) - (v - Pb v) := by
  obtain ⟨hu, hv⟩ := physicalPair_fit_fixed hm hh F v
  constructor
  · rw [map_sub, hu]
    abel
  · rw [map_sub, hv]
    abel

private theorem physicalPair_firstCell_fixed (v : x.H.E) :
    x.F.energy.P (cellEvent c M 0) (Pb v) = Pb v := by
  have h : cellProjection x M 0 * Pb = Pb := by
    simpa using physicalPair_freeCell (x := x) hm hh 0
  exact DFunLike.congr_fun h v

private theorem physicalPair_cellRange :
    cellEvent c M 0 ⊆ Icc 0 (c.mass * M.edge 1) := by
  rw [cellEvent_eq_Ico, M.first]
  intro e he
  exact ⟨(mul_nonneg (delayMass_pos c).le M.low.le).trans he.1, he.2.le⟩

/-- The physical pair component along either signed free end converges in
each real power graph on its bounded physical energy cell. -/
theorem physicalPair_free_graph_tendsto (out : Bool) (p : ℝ) (v : x.H.E) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p) (Pb (x.F.free t v)) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  have hcap : 0 ≤ c.mass * M.edge 1 :=
    mul_nonneg (delayMass_pos c).le ((M.low.trans (M.first ▸ M.ordered (by omega))).le)
  exact delay_graph_tendsto x.F.energy (cellEvent_measurable c M 0) hcap
    (physicalPair_cellRange (c := c) (M := M)) ((physicalReferenceData x M hm hh).pairDecay out v)
    (fun t => physicalPair_firstCell_fixed hm hh (x.F.free t v))

open private energy_power_free from QG.Scalar.Scattering.Radial.RadialTranslateComposition

/-- The free conjugate of the physical pair projection has the same
graph convergence at each signed end. -/
theorem physicalPair_conjugated_graph_tendsto (out : Bool) (p : ℝ) (v : x.H.E) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p) (x.F.free (-t) (Pb (x.F.free t v))) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  obtain ⟨w, hw, hlim⟩ := physicalPair_free_graph_tendsto hm hh out p v
  refine ⟨fun t => x.F.free (-t) (w t), fun t => energy_power_free x p (-t) (hw t), ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [free_norm] using tendsto_zero_iff_norm_tendsto_zero.mp hlim

/-- The free orbit of a pair column stays in occupation two, so the
forward and inverse free translates of the installed fit are exact. -/
theorem physicalPair_fit_freeTranslate (t : ℝ) (v : x.H.E) :
    freeTranslate x F.map t (Pb v) = Pb v ∧
      freeTranslate x F.map.symm t (Pb v) = Pb v := by
  have hpair (n : ℕ) (hn : n ≠ 2) : x.F.wave n (x.F.free t (Pb v)) =ᵐ[volume] 0 := by
    filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (Pb v),
      ReferencePair.Pb_other (physicalCellReference x M hm hh) v n hn] with k hk hz
    change x.F.wave n (x.F.free t (Pb v)) k = _ at hk
    change x.F.wave n (Pb v) k = 0 at hz
    rw [hk, hz, smul_zero]
    rfl
  obtain ⟨hf, hb⟩ := fit_fixed_of_projector_zero F _ (fitted_zero_of_pair F _ hpair)
  change x.F.free (-t) (F.map (x.F.free t (Pb v))) = Pb v ∧
    x.F.free (-t) (F.map.symm (x.F.free t (Pb v))) = Pb v
  rw [hf, hb]
  simpa only [neg_neg] using
    And.intro (delay_free_cancel x (-t) (Pb v)) (delay_free_cancel x (-t) (Pb v))

/-- The original free-conjugated displacement agrees with its value on the
pair complement, in both directions and at every time. -/
theorem physicalPair_fit_freeTranslate_displacements (t : ℝ) (v : x.H.E) :
    freeTranslate x F.map t v - v =
        freeTranslate x F.map t (v - Pb v) - (v - Pb v) ∧
      freeTranslate x F.map.symm t v - v =
        freeTranslate x F.map.symm t (v - Pb v) - (v - Pb v) := by
  obtain ⟨hf, hb⟩ := physicalPair_fit_freeTranslate hm hh F t v
  constructor
  · rw [map_sub, hf]
    abel
  · rw [map_sub, hb]
    abel

/-- The two installed pair displacements have zero graph output at every time. -/
theorem physicalPair_fit_displacement_graph (p t : ℝ) (v : x.H.E) :
    Graph (x.F.energy.power p) (freeTranslate x F.map t (Pb v) - Pb v) 0 ∧
      Graph (x.F.energy.power p) (freeTranslate x F.map.symm t (Pb v) - Pb v) 0 := by
  obtain ⟨hf, hb⟩ := physicalPair_fit_freeTranslate hm hh F t v
  rw [hf, hb, sub_self]
  have hz : Graph (x.F.energy.power p) 0 0 := ⟨Submodule.zero_mem _, map_zero _⟩
  exact ⟨hz, hz⟩

end Pair

section Completion

/-- The completed forward defect is measured from the trial cell and the
completed inverse defect is measured from the free cell. The adjoint of
the prescribed partial polar also has a full-column estimate. -/
theorem fittedCompletion_defects {H : Hilbert} (U : Unitary H H)
    (X Z : Op H) (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let Q := goodOverlap X Z hX hZ a
    let L := fittedPartial X Z hX hZ a
    unitaryOp U * Q = L →
      ∃ C ≥ (0 : ℝ), ∀ v : H.E,
        ‖U v - v‖ ≤ 2 * ‖v - X v‖ + 2 * C * ‖X v - Z v‖ ∧
        ‖U.symm v - v‖ ≤ 2 * ‖v - Z v‖ + 2 * (C + 1) * ‖X v - Z v‖ ∧
        ‖L.adjoint v - Q v‖ ≤ (C + 1) * ‖X v - Z v‖ := by
  intro Q L hU
  obtain ⟨C, hC, hdef⟩ := fittedPartial_defects_on_full_space X Z hX hZ ha
  refine ⟨C, hC, fun v => ?_⟩
  have hUQ : U (Q v) = L v := DFunLike.congr_fun hU v
  have hQ : ‖X v - Q v‖ ≤ C * ‖X v - Z v‖ := (hdef v).1
  have hL : ‖X v - L v‖ ≤ C * ‖X v - Z v‖ := (hdef v).2
  have hdist (w : H.E) : ‖U w - L v‖ = ‖w - Q v‖ := by
    rw [← hUQ, ← map_sub, U.norm_map]
  have hdistSymm : ‖U.symm v - Q v‖ = ‖v - L v‖ := by
    rw [← hdist, U.apply_symm_apply]
  have hadd (u w z : H.E) : ‖u - z‖ ≤ ‖u - w‖ + ‖w - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle u w z
  have hZQ : ‖Z v - Q v‖ ≤ (C + 1) * ‖X v - Z v‖ := by
    have ht := hadd (Z v) (X v) (Q v)
    rw [norm_sub_rev (Z v) (X v)] at ht
    linarith
  have hZL : ‖Z v - L v‖ ≤ (C + 1) * ‖X v - Z v‖ := by
    have ht := hadd (Z v) (X v) (L v)
    rw [norm_sub_rev (Z v) (X v)] at ht
    linarith
  constructor
  · have ht := hadd (U v) (L v) v
    rw [hdist, norm_sub_rev (L v)] at ht
    linarith [hadd v (X v) (Q v), hadd v (X v) (L v)]
  constructor
  · have ht := hadd (U.symm v) (Q v) v
    rw [hdistSymm, norm_sub_rev (Q v)] at ht
    linarith [hadd v (Z v) (Q v), hadd v (Z v) (L v)]
  have hLZ : L.adjoint * Z = L.adjoint := by
    change star L * Z = star L
    have hZL : Z * L = L := fittedPartial_final_le X Z hX hZ a
    have hs : star (Z * L) = star L := congrArg star hZL
    rw [star_mul, show star Z = Z from hZ.1.star_eq] at hs
    exact hs
  have hLL : L.adjoint * L = Q := fittedPartial_initial X Z hX hZ ha.1
  have hAdj : L.adjoint v - Q v = L.adjoint (Z v - L v) := by
    have h₁ : L.adjoint (Z v) = L.adjoint v := DFunLike.congr_fun hLZ v
    have h₂ : L.adjoint (L v) = Q v := DFunLike.congr_fun hLL v
    rw [map_sub, h₁, h₂]
  have hnorm : ‖L.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact fittedPartial_norm_le X Z hX hZ ha.1
  rw [hAdj]
  have hcontraction : ‖L.adjoint (Z v - L v)‖ ≤ ‖Z v - L v‖ := by
    simpa only [one_mul] using L.adjoint.le_of_opNorm_le hnorm (Z v - L v)
  exact hcontraction.trans hZL

end Completion

section Registered

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {packets : Packets (finalCut F p o)} {A : CollisionData}
    (R : RadialProduct.Data packets A (registeredFactors F p o))

/-- Apply the two polar bounds to the actual installed map on the final
cut, with the physical pair component removed from the test column. -/
theorem registered_upper_reference_defects {massFloor high : ℝ}
    (hm : R.M.B < massFloor) (hh : R.M.B < high)
    (hres : 1 ≤ R.V.blocks.Eres) (j : ℕ) (r : Option ℕ)
    (h : TrialCellReserve R.upper.fit j r) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let X := fittedTrialWithoutReserve R.upper.fit j r
    let Z := fittedFreeWithoutReserve R.upper.fit j r
    let hX := fittedTrialWithoutReserve_projection R.upper.fit hres j r h
    let hZ := fittedFreeWithoutReserve_projection R.upper.fit hres j r
    let Q := goodOverlap X Z hX hZ a
    let L := fittedPartial X Z hX hZ a
    let Pb := (physicalReferenceData (finalCut F p o) R.M hm hh).Pb
    unitaryOp R.upper.fit.map * Q = L →
      ∃ C ≥ (0 : ℝ), ∀ v : (finalCut F p o).H.E,
        let w := v - Pb v
        ‖R.upper.fit.map v - v‖ ≤ 2 * ‖w - X w‖ + 2 * C * ‖X w - Z w‖ ∧
        ‖R.upper.fit.map.symm v - v‖ ≤ 2 * ‖w - Z w‖ + 2 * (C + 1) * ‖X w - Z w‖ ∧
        ‖L.adjoint v - Q v‖ ≤ (C + 1) * ‖X w - Z w‖ := by
  intro X Z hX hZ Q L Pb hU
  obtain ⟨C, hC, hdef⟩ := fittedCompletion_defects R.upper.fit.map X Z hX hZ ha hU
  refine ⟨C, hC, fun v => ?_⟩
  dsimp only
  obtain ⟨hf, hb⟩ := physicalPair_fit_displacements hm hh R.upper.fit v
  obtain ⟨hQP, _, hLP⟩ := physicalPair_registeredPolar_zero hm hh R.upper.fit hres j r h ha
  have hQ : Q (Pb v) = 0 := DFunLike.congr_fun hQP v
  have hL : L.adjoint (Pb v) = 0 := DFunLike.congr_fun hLP v
  obtain ⟨hforward, hback, hadj⟩ := hdef (v - Pb v)
  rw [map_sub, map_sub, hL, hQ, sub_zero, sub_zero] at hadj
  exact ⟨hf.symm ▸ hforward, hb.symm ▸ hback, hadj⟩

end Registered

end QG.Scalar.Integration
