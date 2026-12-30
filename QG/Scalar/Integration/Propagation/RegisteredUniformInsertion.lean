import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionPowers
import QG.Scalar.Scattering.Delay.DelayCanonicalPulse

/-! A common clipped occupation price before choosing the upper frame. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel Canonical LogMass RadialDelay UpperClock Scattering
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
open private flow_run_eq_of_entries from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private totalEntry_value_unique from QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 4096

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

/-- For a fixed design, reserve, time and number order, the ordinary
clipped estimate holds on each energy cell of every upper insertion.
All these insertions reduce the cells and fix the lower energy sector. -/
theorem exists_uniformUpperInsertion {c : Constants} {x : Realized c}
    {p : Packets x} {A : CollisionData} {M : UpperMesh} {ϑ : Cutoff}
    (h : FullCollisionCoreBounds p A) (hr : OrdinaryBandReserve p A)
    (hfr : UpperFrozenReserve p A) (d : Design c M)
    (V : CellReserve.Data h.fullSignedRealization M ϑ) (s : ℝ) (r : ℕ) :
    let y := h.fullSignedRealization
    ∃ C ≥ (1 : ℝ), ∀ U : UpperClock.Data d V,
      (∀ j, Commute (unitaryOp (U.insert.run s)) (cellProjection y M j)) ∧
      (∀ v, U.insert.run s (y.F.energy.P (Iio (c.mass * M.B)) v) =
        y.F.energy.P (Iio (c.mass * M.B)) v) ∧
      ∀ (j L : ℕ) (v : y.H.E), cellProjection y M j v = v →
        ‖radialClip (radialNumber y) 0 L r (U.insert.run s v)‖ ≤
          C * (‖radialClip (radialNumber y) 0 L r v‖ + (1 + M.edge (j+1)) ^ (66*r) * ‖v‖) := by
  intro y
  have hr' : OrdinaryBandReserve h.fullSignedPackets A := by with_unfolding_all exact hr
  have hfr' : UpperFrozenReserve h.fullSignedPackets A := by with_unfolding_all exact hfr
  let T := (delayCanonicalPulse h.fullSignedPackets A d ϑ).total
  have hNorm (U : UpperClock.Data d V) : ‖U.total.op‖ = ‖T.op‖ :=
    congrArg (fun op : Op y.H => ‖op‖) (Carrier.op_unique U.total T)
  let count (U : UpperClock.Data d V) : CompressionCount d V U.frame :=
    fun j => (U.delay j).2.2.2.2.1
  let G (U : UpperClock.Data d V) (j : ℕ) :=
    (upperFullCellGroup (d := d) h (V := V) U.frame (count U) U.total j).U s
  obtain ⟨K, hK, hComm⟩ := radialEntries_commutator r
  have edge_pos (j : ℕ) : 0 < M.edge (j+1) := M.low.trans_le
    (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
  have small (j : ℕ) : ∃ C : ℝ, ∀ (U : UpperClock.Data d V) (L : ℕ) (v : y.H.E),
      let W := radialClip (radialNumber y) 0 L r
      ‖W (G U j v)‖ ≤ C * ‖W v‖ := by
    obtain ⟨B, hB, hEntry⟩ := radialEntries_number (installedBounds h)
      h.fullSignedRealization_generator hr' (mul_pos (planck_pos c) (edge_pos j)).le
    refine ⟨Real.exp (K * B * ‖T.op‖ * |s|), fun U L v => ?_⟩
    rw [← hNorm U]
    exact upperFullCellGroup_clip (d := d) h (V := V) U.frame (count U) U.total j
      (radialClip_selfAdjoint _ _ _ _) (upperClipCompatible_number d V U.frame U.total j L r)
      (mul_nonneg hK hB) (hComm hB hEntry L) s v
  obtain ⟨B, hB, hEntry⟩ := radialEntries_frozen (installedBounds h)
    h.fullSignedRealization_generator hfr'
  let Ctail := Real.exp (K * B * ‖T.op‖ * |s|)
  have hCtail : 0 ≤ Ctail := Real.exp_nonneg _
  have large : ∀ᶠ j : ℕ in atTop, 1 ≤ M.edge (j+1) ∧
      ∀ (U : UpperClock.Data d V) (L : ℕ) (v : y.H.E),
        let u := M.edge (j+1)
        let W := radialClip (upperFrozenSpectral y u) ⌈(1+u)^66⌉₊ L r
        ‖W (G U j v)‖ ≤ Ctail * ‖W v‖ := by
    filter_upwards [upperFrozenCompression_eventually_cell M,
      (M.unbounded.comp (tendsto_add_atTop_nat 1)).eventually hEntry] with j hj he
    refine ⟨(by norm_num : (1 : ℝ) ≤ 16).trans
      (hj.1.trans (M.ordered.monotone (Nat.le_succ j))), ?_⟩
    intro U L v
    dsimp only [Ctail]
    rw [← hNorm U]
    exact upperFullCellGroup_clip (d := d) h (V := V) U.frame (count U) U.total j
      (radialClip_selfAdjoint _ _ _ _)
      (upperClipCompatible_frozen d V U.frame U.total j L r hj.1 hj.2)
      (mul_nonneg hK hB) (hComm hB he L) s v
  obtain ⟨J, hJ⟩ := eventually_atTop.mp large
  choose Ccell hCell using small
  let Cprefix := (Finset.range (J+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩ Ccell
  let C := max 1 (max ((6 : ℝ)^r * Ctail) Cprefix)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun U => ?_⟩
  have hRun : U.insert.run = (upperFullFlow (d := d) h (V := V) U.frame (count U) U.total).run := by
    apply flow_run_eq_of_entries _ _ U.compression
      (upperFullFlow_entries (d := d) h (V := V) U.frame (count U) U.total)
    rintro N u v a b ⟨f, hf, h₁⟩ ⟨g, hg, h₂⟩
    have e : f = g := funext fun j => totalEntry_value_unique (h₁ j) (h₂ j)
    subst g
    exact hf.unique hg
  rw [hRun]
  let Q := (upperFullGroup (d := d) h (V := V) U.frame (count U) U.total).U s
  have agree (j : ℕ) (v : y.H.E) : Q (cellProjection y M j v) = G U j (cellProjection y M j v) :=
    upperFullGroup_on_cell (d := d) h (V := V) U.frame (count U) U.total j s v
  refine ⟨?_, upperFullGroup_fixes_below (d := d) h (V := V) U.frame (count U) U.total s, ?_⟩
  · intro j
    apply ContinuousLinearMap.ext
    intro v
    change Q (cellProjection y M j v) = cellProjection y M j (Q v)
    exact (agree j v).trans
      (upperFullGroup_projection (d := d) h (V := V) U.frame (count U) U.total j s v).symm
  · intro j L v hv
    let w := G U j v
    let W := radialClip (radialNumber y) 0 L r
    have hQv : Q v = w := by simpa only [hv] using agree j v
    change ‖W (Q v)‖ ≤ C * (‖W v‖ + (1 + M.edge (j+1)) ^ (66*r) * ‖v‖)
    rw [hQv]
    have hCost : 0 ≤ (1 + M.edge (j+1)) ^ (66*r) * ‖v‖ := by positivity [edge_pos j]
    by_cases hj : J ≤ j
    · obtain ⟨hu, hFrozen⟩ := hJ j hj
      have hw : cellProjection y M j w = w :=
        (upperFullCellGroup_commutes_cell (d := d) h (V := V) U.frame (count U) U.total j s v).trans
          (congrArg (G U j) hv)
      have hEv := hv ▸ cellProjection_boundedEnergy y M j v
      have hEw := hw ▸ cellProjection_boundedEnergy y M j w
      have hProp := upperFrozenClip_propagate hu L r hCtail hEv hEw (hFrozen U L v)
      have hTail : (6 : ℝ)^r * Ctail ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      exact hProp.trans (mul_le_mul_of_nonneg_right hTail (add_nonneg (norm_nonneg _) hCost))
    · have hmem : j ∈ Finset.range (J+1) := Finset.mem_range.mpr (by omega)
      have hPrefix : Ccell j ≤ C :=
        (Finset.le_sup' Ccell hmem).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (hCell j U L v).trans
        ((mul_le_mul_of_nonneg_right hPrefix (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hCost) (zero_le_one.trans hC)))

end QG.Scalar.Integration
