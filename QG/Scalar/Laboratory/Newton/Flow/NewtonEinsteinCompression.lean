import QG.Scalar.Fields.Newton.Profiles.NewtonBlockAction
import QG.Scalar.Fields.Newton.Profiles.NewtonFlatCost
import QG.Scalar.Scattering.Radial.RadialSelection
import QG.Scalar.Scattering.RegisteredEinsteinTrial

/-! The selected Einstein fit has a uniform centred graph cost on low free cuts. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral

set_option autoImplicit false

/-- A single cost constant for every positive free cutoff and every real
centre. The row hypotheses also apply to the physical collision shell. -/
theorem newton_trial_compression {c : Constants} {x : Realized c}
    {M : Canonical.RadialDelay.UpperMesh} {ϑ : Canonical.LogMass.Cutoff}
    {D : Canonical.RadialDelay.Design c M} {V : Canonical.CellReserve.Data x M ϑ}
    {A : Canonical.CellRegion.Data x D.windows V.blocks.a V.blocks.trialPower}
    {a ζ : ℝ} {C : ℕ → Op x.H} {G : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := D) (V := V) A G)
    (active : ∀ i, C i * A.active = C i)
    (spatial : ∀ i B, MeasurableSet B → Commute (C i) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200)
    (transfer : ∀ i, TrialTransferUp x.F.energy (C i) (Real.sqrt ((2:ℝ)^i))) :
    ∃ B ≥ (0 : ℝ), ∀ {q : ℝ}, 0 < q → ∀ (d : ℝ) (v : x.H.E),
      x.F.energy.P (Iic (2 * q)) v = v →
      ∃ y, Graph (T.joint.mult fun p => ((p.1 - d : ℝ) : ℂ)) v y ∧
        ‖y‖ ≤ B * ‖v‖ + ‖(coarseFreeEnergy x q + G.compression (32 * q)) v - d • v‖ := by
  obtain ⟨B, hB, cost⟩ := Fields.newton_flat_cost T active spatial hζ one_pos
    (by simpa only [one_mul] using transfer) 0
  refine ⟨B, hB, ?_⟩
  intro q hq d v hv
  let w := (coarseFreeEnergy x q + G.compression (32 * q)) v
  have hw : Graph G.operator v w := Fields.newton_block_action x G hq v hv
  have hOne : Graph (x.F.energy.mult fun e => ((((1 + e)^0)⁻¹ : ℝ) : ℂ)) v v := by
    simpa only [pow_zero, inv_one, Complex.ofReal_one, one_smul] using
      graphConst x.F.energy v 1
  obtain ⟨y, hy, hCost⟩ := cost hw hOne
  refine ⟨y - d • v, ?_, ?_⟩
  · have hShift := graphAdd (freqMeas.comp measurable_fst) measurable_const hy
      (graphConst T.joint v (-((d : ℝ) : ℂ)))
    have hSymbol : (freq ∘ (Prod.fst : Four → ℝ)) + (fun _ => -((d : ℝ) : ℂ)) =
        fun p => ((p.1 - d : ℝ) : ℂ) := by
      funext p
      simp only [Pi.add_apply, Function.comp_apply, freq, sub_eq_add_neg,
        Complex.ofReal_add, Complex.ofReal_neg]
    rwa [hSymbol, neg_smul, Complex.coe_smul, ← sub_eq_add_neg] at hShift
  · exact (norm_sub_le_norm_sub_add_norm_sub y w (d • v)).trans
      (add_le_add hCost le_rfl)

/-- Retain the exact stages, shell graph, rounding and fitted equality
for the signed evolution on this same selection. -/
theorem newton_einstein_compression {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b L : ℕ → ℝ} {C₀ : ℝ} (h : HasEinsteinTrial b L C₀ S.fit) :
    let x := S.core.fullSignedRealization
    ∃ (P : EinsteinStages S.fit.region b L C₀)
      (G : TrialShellBounds x.F.energy (P.rows S.design) (c.mass * S.blocks.a)
        (24 * (c.mass / 4800) / c.mass))
      (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := S.design)
        (V := physicalReserveData x S.blocks (trialPhysicalLogCutoff c) S.reserve) S.fit.region G),
      S.fit.flat = T.joint ∧
      ∃ B ≥ (0 : ℝ), ∀ {q : ℝ}, 0 < q → ∀ (d : ℝ) (v : x.H.E),
        x.F.energy.P (Iic (2 * q)) v = v →
        ∃ y, Graph (T.joint.mult fun p => ((p.1 - d : ℝ) : ℂ)) v y ∧
          ‖y‖ ≤ B * ‖v‖ + ‖(coarseFreeEnergy x q + G.compression (32 * q)) v - d • v‖ := by
  intro x
  obtain ⟨P, G, T, hT⟩ := h
  refine ⟨P, G, T, hT, newton_trial_compression T (fun i => (P.support S.design i).1)
    (P.spatial S.design) (EinsteinStages.small c) ?_⟩
  intro i
  exact (P.support S.design i).2.mono (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))

end QG.Scalar.Laboratory
