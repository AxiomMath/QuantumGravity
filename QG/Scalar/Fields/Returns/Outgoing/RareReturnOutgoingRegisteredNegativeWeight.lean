import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionPowers

/-! Negative occupation weights for the original closed upper insertion.
Bounded spectral inversion and adjoint duality use positive propagation at the
opposite time. Dominated convergence removes the upper clipping threshold. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral Canonical LogMass RadialDelay UpperClock

open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
open private flow_run_eq_of_entries from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private totalEntry_value_unique from QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry

variable {H : Hilbert}

private def radialInverseClip (F : Spectral H ℕ) (K L r : ℕ) : Op H :=
  F.bounded (fun k => (radialClipSymbol K L r k)⁻¹)

/-- The reciprocal of the uncapped weight with low-count threshold `K`. -/
def radialNegativeWeight (F : Spectral H ℕ) (K r : ℕ) : Op H :=
  F.bounded (fun k => (((1 + max K k : ℕ) : ℂ)^r)⁻¹)

private theorem inverseClipSymbol_norm_le (K L r k : ℕ) :
    ‖(radialClipSymbol K L r k)⁻¹‖ ≤ 1 := by
  rw [norm_inv, radialClipSymbol_norm]
  apply inv_le_one_of_one_le₀
  apply one_le_pow₀
  exact_mod_cast (show (1 : ℕ) ≤ 1 + max K (min L k) by omega)

private theorem inverseClipSymbol_bb (K L r : ℕ) :
    IsBoundedBorel (fun k => (radialClipSymbol K L r k)⁻¹) :=
  ⟨measurable_of_countable _, 1, inverseClipSymbol_norm_le K L r⟩

private theorem radialInverseClip_selfAdjoint (F : Spectral H ℕ) (K L r : ℕ) :
    IsSelfAdjoint (radialInverseClip F K L r) := by
  change (radialInverseClip F K L r).adjoint = radialInverseClip F K L r
  rw [radialInverseClip, boundedAdj F (inverseClipSymbol_bb K L r)]
  congr 1
  funext k
  simp [radialClipSymbol, Pi.star_apply]

private theorem radialClip_inverse (F : Spectral H ℕ) (K L r : ℕ) (v : H.E) :
    radialClip F K L r (radialInverseClip F K L r v) = v := by
  rw [radialClip, radialInverseClip,
    boundedMul F (radialClipSymbol_bb K L r) (inverseClipSymbol_bb K L r)]
  have hsym : radialClipSymbol K L r * (fun k => (radialClipSymbol K L r k)⁻¹) = 1 := by
    funext k
    change radialClipSymbol K L r k * (radialClipSymbol K L r k)⁻¹ = 1
    apply mul_inv_cancel₀
    unfold radialClipSymbol
    apply pow_ne_zero
    exact_mod_cast (show (1 + max K (min L k) : ℕ) ≠ 0 by omega)
  rw [hsym, boundedOne]

private theorem radialInverseClip_tendsto (F : Spectral H ℕ) (K r : ℕ) (v : H.E) :
    Tendsto (fun L => radialInverseClip F K L r v) atTop (𝓝 (radialNegativeWeight F K r v)) := by
  refine boundedTendsto F (fun L => inverseClipSymbol_bb K L r) ?_ v (C := 1) ?_ ?_
  · refine ⟨measurable_of_countable _, 1, fun k => ?_⟩
    simpa only [radialClipSymbol, min_self] using inverseClipSymbol_norm_le K k r k
  · exact Eventually.of_forall fun L => ae_of_all _ (inverseClipSymbol_norm_le K L r)
  · apply ae_of_all
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with L hL
    simp only [radialClipSymbol, min_eq_right hL]

private theorem radialInverseClip_propagates (G : BoundedInteraction.Group H)
    (F : Spectral H ℕ) (K L r : ℕ) (s : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ v, ‖radialClip F K L r (G.U (-s) v)‖ ≤ C * ‖radialClip F K L r v‖)
    (v : H.E) :
    ‖radialInverseClip F K L r (G.U s v)‖ ≤ C * ‖radialInverseClip F K L r v‖ := by
  let W := radialClip F K L r
  let B := radialInverseClip F K L r
  let T : Op H := W * unitaryOp (G.U (-s)) * B
  have hWB (w : H.E) : W (B w) = w := radialClip_inverse F K L r w
  have hT : ‖T‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro w
    change ‖W (G.U (-s) (B w))‖ ≤ C * ‖w‖
    have hw : ‖W (G.U (-s) (B w))‖ ≤ C * ‖W (B w)‖ := hpos (B w)
    rwa [hWB] at hw
  have hG : (G.U (-s)).symm = G.U s := by
    ext w
    apply (G.U (-s)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, G.neg_apply]
  have hAdj : star T = B * unitaryOp (G.U s) * W := by
    rw [show T = W * unitaryOp (G.U (-s)) * B from rfl, star_mul, star_mul,
      (radialInverseClip_selfAdjoint F K L r).star_eq, (radialClip_selfAdjoint F K L r).star_eq,
      show star (unitaryOp (G.U (-s))) = unitaryOp (G.U (-s)).symm from
        (G.U (-s)).adjoint_eq_symm, hG, mul_assoc]
  have hbound := ((star T).le_opNorm (B v)).trans
    (mul_le_mul_of_nonneg_right ((norm_star T).trans_le hT) (norm_nonneg _))
  rw [hAdj] at hbound
  change ‖B (G.U s (W (B v)))‖ ≤ C * ‖B v‖ at hbound
  rwa [hWB] at hbound

private theorem radialNegativeWeight_propagates (G : BoundedInteraction.Group H)
    (F : Spectral H ℕ) (K r : ℕ) (s : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ L v, ‖radialClip F K L r (G.U (-s) v)‖ ≤ C * ‖radialClip F K L r v‖)
    (v : H.E) :
    ‖radialNegativeWeight F K r (G.U s v)‖ ≤ C * ‖radialNegativeWeight F K r v‖ :=
  le_of_tendsto_of_tendsto (radialInverseClip_tendsto F K r (G.U s v)).norm
    (tendsto_const_nhds.mul (radialInverseClip_tendsto F K r v).norm)
    (Eventually.of_forall fun L => radialInverseClip_propagates G F K L r s hC (hpos L) v)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {M : UpperMesh} {ϑ : Cutoff} {d : Design c M} {width : ℕ → Option ℝ}
variable (h : FullCollisionCoreBounds p A)

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

variable {V : CellReserve.Data h.fullSignedRealization M ϑ}
variable {X : Op h.fullSignedRealization.H}

private theorem upperFullCellGroup_negative_number (hr : OrdinaryBandReserve p A)
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j r : ℕ) :
    let W := radialNegativeWeight (radialNumber h.fullSignedRealization) 0 r
    ∃ C ≥ (0 : ℝ), ∀ (s : ℝ) (v : h.fullSignedRealization.H.E),
      ‖W ((upperFullCellGroup h F hc T j).U s v)‖ ≤ Real.exp (C * |s|) * ‖W v‖ := by
  have hr' : OrdinaryBandReserve h.fullSignedPackets A := by
    with_unfolding_all exact hr
  have hhigh : 0 < M.edge (j+1) := M.low.trans_le
    (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
  obtain ⟨B, hB, hentry⟩ := radialEntries_number (installedBounds h)
    h.fullSignedRealization_generator hr' (mul_pos (planck_pos c) hhigh).le
  obtain ⟨D, hD, hcomm⟩ := radialEntries_commutator r
  refine ⟨D * B * ‖T.op‖, mul_nonneg (mul_nonneg hD hB) (norm_nonneg _), fun s v => ?_⟩
  refine radialNegativeWeight_propagates (upperFullCellGroup h F hc T j)
    (radialNumber h.fullSignedRealization) 0 r s (Real.exp_nonneg _) ?_ v
  intro L w
  simpa only [abs_neg] using
    upperFullCellGroup_clip h F hc T j (radialClip_selfAdjoint _ _ _ _)
      (upperClipCompatible_number d V F T j L r) (mul_nonneg hD hB)
      (hcomm hB hentry L) (-s) w

private theorem upperFullCellGroup_negative_frozen (hfr : UpperFrozenReserve p A)
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop,
      let u := M.edge (j+1)
      let W := radialNegativeWeight (upperFrozenSpectral h.fullSignedRealization u) ⌈(1+u)^66⌉₊ r
      ∀ (s : ℝ) (v : h.fullSignedRealization.H.E),
        ‖W ((upperFullCellGroup h F hc T j).U s v)‖ ≤ Real.exp (C * |s|) * ‖W v‖ := by
  have hfr' : UpperFrozenReserve h.fullSignedPackets A := by
    with_unfolding_all exact hfr
  obtain ⟨B, hB, hentry⟩ := radialEntries_frozen (installedBounds h)
    h.fullSignedRealization_generator hfr'
  obtain ⟨D, hD, hcomm⟩ := radialEntries_commutator r
  refine ⟨D * B * ‖T.op‖, mul_nonneg (mul_nonneg hD hB) (norm_nonneg _), ?_⟩
  filter_upwards [upperFrozenCompression_eventually_cell M,
    (M.unbounded.comp (tendsto_add_atTop_nat 1)).eventually hentry] with j hj he
  dsimp only
  intro s v
  refine radialNegativeWeight_propagates (upperFullCellGroup h F hc T j)
    (upperFrozenSpectral h.fullSignedRealization (M.edge (j+1))) ⌈(1+M.edge (j+1))^66⌉₊ r
    s (Real.exp_nonneg _) ?_ v
  intro L w
  simpa only [abs_neg] using
    upperFullCellGroup_clip h F hc T j (radialClip_selfAdjoint _ _ _ _)
      (upperClipCompatible_frozen d V F T j L r hj.1 hj.2) (mul_nonneg hD hB)
      (hcomm hB he L) (-s) w

private theorem upperInsertion_run_eq_fullFlow (U : UpperClock.Data d V) :
    let hc : CompressionCount d V U.frame := fun j => (U.delay j).2.2.2.2.1
    U.insert.run = (upperFullFlow (d := d) h (V := V) U.frame hc U.total).run := by
  dsimp only
  apply flow_run_eq_of_entries _ _ U.compression
    (upperFullFlow_entries (d := d) h (V := V) U.frame _ U.total)
  rintro N u v a b ⟨f, hf, h₁⟩ ⟨g, hg, h₂⟩
  have he : f = g := funext fun j => totalEntry_value_unique (h₁ j) (h₂ j)
  subst g
  exact hf.unique hg

/-- The installed insertion agrees with the closed group on the original
projected energy cell, at every signed time. -/
theorem upperInsertion_run_on_cell (U : UpperClock.Data d V)
    (j : ℕ) (s : ℝ) (v : h.fullSignedRealization.H.E) :
    let hc : CompressionCount d V U.frame := fun j => (U.delay j).2.2.2.2.1
    let Q := cellProjection h.fullSignedRealization M j
    U.insert.run s (Q v) = (upperFullCellGroup h U.frame hc U.total j).U s (Q v) := by
  dsimp only
  rw [upperInsertion_run_eq_fullFlow h U]
  exact upperFullGroup_on_cell (d := d) h (V := V) U.frame _ U.total j s v

/-- Ordinary negative count powers propagate on each physical cell.
The rate may depend on the cell. -/
theorem upperInsertion_negative_number (hr : OrdinaryBandReserve p A)
    (U : UpperClock.Data d V) (j r : ℕ) :
    let W := radialNegativeWeight (radialNumber h.fullSignedRealization) 0 r
    let Q := cellProjection h.fullSignedRealization M j
    ∃ C ≥ (0 : ℝ), ∀ (s : ℝ) (v : h.fullSignedRealization.H.E),
      ‖W (U.insert.run s (Q v))‖ ≤ Real.exp (C * |s|) * ‖W (Q v)‖ := by
  let hc : CompressionCount d V U.frame := fun i => (U.delay i).2.2.2.2.1
  obtain ⟨C, hC, hprop⟩ := upperFullCellGroup_negative_number h hr U.frame hc U.total j r
  refine ⟨C, hC, fun s v => ?_⟩
  rw [upperInsertion_run_on_cell h U j s v]
  exact hprop s (cellProjection h.fullSignedRealization M j v)

/-- Negative frozen count powers propagate on the upper tail with one rate
for all sufficiently large physical cells and all signed times. -/
theorem upperInsertion_negative_frozen (hfr : UpperFrozenReserve p A)
    (U : UpperClock.Data d V) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop,
      let u := M.edge (j+1)
      let W := radialNegativeWeight (upperFrozenSpectral h.fullSignedRealization u) ⌈(1+u)^66⌉₊ r
      let Q := cellProjection h.fullSignedRealization M j
      ∀ (s : ℝ) (v : h.fullSignedRealization.H.E),
        ‖W (U.insert.run s (Q v))‖ ≤ Real.exp (C * |s|) * ‖W (Q v)‖ := by
  let hc : CompressionCount d V U.frame := fun i => (U.delay i).2.2.2.2.1
  obtain ⟨C, hC, hprop⟩ := upperFullCellGroup_negative_frozen h hfr U.frame hc U.total r
  refine ⟨C, hC, ?_⟩
  filter_upwards [hprop] with j hj
  dsimp only
  intro s v
  rw [upperInsertion_run_on_cell h U j s v]
  exact hj s (cellProjection h.fullSignedRealization M j v)

end QG.Scalar.Scattering
