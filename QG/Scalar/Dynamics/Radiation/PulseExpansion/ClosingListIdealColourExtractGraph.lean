import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Boson.GraphCore

/-! Displacement and extension on the laboratory energy graph. -/

noncomputable section

open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private idealColour_overlap_ne from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslate

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants} {S : Sectors H}

/-- The laboratory graph used by the uncompressed colour prefix. -/
abbrev idealColourEnergyPower (S : Sectors H) (c : Constants) : PartialOp H :=
  (S.fock c.hbar).energy.power 253

/-- Boundedness from the laboratory energy graph to the Hilbert space. -/
def IdealColourGraphBound (S : Sectors H) (c : Constants)
    (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ v : (idealColourEnergyPower S c).domain,
    ‖T v‖ ≤ C * (‖(v : H.E)‖ + ‖idealColourEnergyPower S c v‖)

namespace IdealColourGraphBound

variable {U V : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E}

protected theorem sub (hU : IdealColourGraphBound S c U) (hV : IdealColourGraphBound S c V) :
    IdealColourGraphBound S c (U - V) := by
  obtain ⟨C, hC, hU⟩ := hU
  obtain ⟨D, hD, hV⟩ := hV
  refine ⟨C + D, add_nonneg hC hD, fun v => ?_⟩
  rw [LinearMap.sub_apply, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hU v) (hV v))

protected theorem smul (hU : IdealColourGraphBound S c U) (z : ℂ) :
    IdealColourGraphBound S c (z • U) := by
  obtain ⟨C, hC, hU⟩ := hU
  refine ⟨‖z‖ * C, mul_nonneg (norm_nonneg _) hC, fun v => ?_⟩
  rw [LinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hU v) (norm_nonneg _)

end IdealColourGraphBound

/-- At each real parameter the ordinary displacement preserves the domain
and is bounded on its graph, with only the positive label weight at order 255. -/
theorem idealColourDisplacement_graph (S : Sectors H) (c : Constants) {X : Amp}
    (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)) (t : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ v : (idealColourEnergyPower S c).domain,
      ∃ hd : S.displacement (t • X) (v : H.E) ∈ (idealColourEnergyPower S c).domain,
        ‖idealColourEnergyPower S c ⟨S.displacement (t • X) (v : H.E), hd⟩‖ ≤
          C * (‖(v : H.E)‖ + ‖idealColourEnergyPower S c v‖) := by
  let g := t • X
  let W := softConcentrationWeight c 255
  have hg : Amplitude g := amplitude_smul (t : ℂ) hX
  have hgW : Amplitude (weightAmp W g) := by
    rw [show g = t • X from rfl, weightAmp_real_smul]
    exact amplitude_smul (t : ℂ) hW
  obtain ⟨K, hK, hBall⟩ := softBall_displacement (c := c) S 253
  let R := max 1 (max (1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re)
    (normAmp (weightAmp W g) ^ 2))
  have hR : 1 ≤ R := le_max_left _ _
  have hRad : 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R :=
    (le_max_left _ _).trans (le_max_right 1 _)
  have hNorm : normAmp (weightAmp W g) ≤ Real.sqrt R := by
    apply (Real.le_sqrt (Real.sqrt_nonneg _) (zero_le_one.trans hR)).2
    exact (le_max_right _ _).trans (le_max_right 1 _)
  refine ⟨K * R ^ 253, by positivity [zero_le_one.trans hK, zero_le_one.trans hR], fun v => ?_⟩
  let B := ‖(v : H.E)‖ + ‖idealColourEnergyPower S c v‖
  have hTop : (S.fock c.hbar).energy.graphBound 253 (v : H.E) (B * R ^ 253) := by
    refine ⟨idealColourEnergyPower S c v, ⟨v.property, rfl⟩, ?_⟩
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ B) (one_le_pow₀ hR))
  obtain ⟨z, ⟨hd, hz⟩, hPrice⟩ := (hBall hR hg hRad hgW hNorm
    (le_add_of_nonneg_right (norm_nonneg _)) hTop).1
  refine ⟨hd, ?_⟩
  change ‖(S.fock c.hbar).energy.power (253 : ℕ) ⟨S.displacement g (v : H.E), hd⟩‖ ≤ _
  rw [hz, mul_right_comm K]
  exact hPrice

/-- The displaced graph action uses the actual Weyl unitary and its inverse. -/
def idealColourConjugated (S : Sectors H) (c : Constants)
    (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) {X : Amp}
    (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)) (t : ℝ) :
    (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E :=
  let D := S.displacement (t • X)
  let A := idealColourEnergyPower S c
  D.symm.toLinearMap.comp (T.comp
    (LinearMap.codRestrict A.domain (D.toLinearMap.comp A.domain.subtype)
      (fun v => ((idealColourDisplacement_graph S c hX hW t).choose_spec.2 v).choose)))

/-- The conjugated action can be evaluated with any proof of domain membership. -/
theorem idealColourConjugated_apply (S : Sectors H) (c : Constants)
    (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) {X : Amp}
    (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (t : ℝ) (v : (idealColourEnergyPower S c).domain)
    (hd : S.displacement (t • X) (v : H.E) ∈ (idealColourEnergyPower S c).domain) :
    idealColourConjugated S c T hX hW t v =
      (S.displacement (t • X)).symm (T ⟨S.displacement (t • X) (v : H.E), hd⟩) := rfl

/-- The graph price of the conjugated column at a fixed displacement parameter. -/
theorem idealColourConjugated_graphBound (S : Sectors H) (c : Constants)
    {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} (hT : IdealColourGraphBound S c T)
    {X : Amp} (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (t : ℝ) : IdealColourGraphBound S c (idealColourConjugated S c T hX hW t) := by
  let d := idealColourDisplacement_graph S c hX hW t
  let K := d.choose
  obtain ⟨C, hC, hT⟩ := hT
  refine ⟨C * (1 + K), by positivity [d.choose_spec.1], fun v => ?_⟩
  let D := S.displacement (t • X)
  let A := idealColourEnergyPower S c
  let w : A.domain := ⟨D (v : H.E), (d.choose_spec.2 v).choose⟩
  change ‖D.symm (T w)‖ ≤ _
  rw [D.symm.norm_map, mul_assoc, add_mul, one_mul]
  apply (hT w).trans
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (d.choose_spec.2 v).choose_spec) hC
  change ‖D (v : H.E)‖ ≤ _
  rw [D.norm_map]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The annular energy core extends a linear column with a graph bound into
any closed submodule of the two-coordinate graph space. -/
theorem idealColour_mem_closed_graph (S : Sectors H) (c : Constants)
    {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} (hT : IdealColourGraphBound S c T)
    (M : Submodule ℂ (H.E × H.E)) (hM : IsClosed (M : Set (H.E × H.E)))
    (hTest : ∀ (z : Label) (_ : BoundedLabel c.hbar z)
      (hd : S.expVec (amplitude c.hbar z) ∈ (idealColourEnergyPower S c).domain),
      (S.expVec (amplitude c.hbar z), T ⟨S.expVec (amplitude c.hbar z), hd⟩) ∈ M)
    (v : (idealColourEnergyPower S c).domain) : ((v : H.E), T v) ∈ M := by
  let P := idealColourEnergyPower S c
  let D := M.comap (P.domain.subtype.prod T)
  have hCore : S.AnnularCore c.hbar P := S.energy_power_core c.quantum (by norm_num)
  have hSpan : S.annularSpan c.hbar ≤ D.map P.domain.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    have hd : S.expVec (amplitude c.hbar z) ∈ P.domain :=
      hCore.1 (Submodule.subset_span ⟨z, hz, rfl⟩)
    exact Submodule.mem_map.mpr ⟨⟨_, hd⟩, hTest z hz hd, rfl⟩
  obtain ⟨C, hC, hT⟩ := hT
  apply hM.closure_subset_iff.mpr subset_rfl
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := ε / (2 * C + 1)
  have hDen : 0 < 2 * C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hDen
  obtain ⟨w, hw, hDist⟩ := hCore.2 v δ hδ
  obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp (hSpan hw)
  have hu' : u = w := Subtype.ext he
  subst u
  refine ⟨((w : H.E), T w), (show _ ∈ M from hu), ?_⟩
  have hvw : ‖(v : H.E) - w‖ < δ :=
    (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hDist)
  have hPvw : ‖P v - P w‖ < δ :=
    (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hDist)
  have hW : ‖T v - T w‖ ≤ C * (δ + δ) := by
    have hb := hT (v - w)
    change ‖T (v - w)‖ ≤ C * (‖(v : H.E) - w‖ + ‖P.toFun (v - w)‖) at hb
    rw [map_sub, map_sub] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add hvw.le hPvw.le) hC)
  have hδEq : δ * (2 * C + 1) = ε := div_mul_cancel₀ _ hDen.ne'
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
  change ‖(v : H.E) - w‖ < ε ∧ ‖T v - T w‖ < ε
  constructor
  · exact hvw.trans_le (by nlinarith [mul_nonneg hδ.le hC])
  · exact hW.trans_lt (by nlinarith)

/-- The full set of amplitudes separates columns in the Hilbert space. -/
theorem idealColour_eq_of_coherent_matrix (S : Sectors H) {u v : H.E}
    (h : ∀ {a : Amp}, Amplitude a → ⟪S.expVec a, u⟫_ℂ = ⟪S.expVec a, v⟫_ℂ) : u = v := by
  let f (a : {a : Amp // Amplitude a}) := S.expVec a.val
  have hf : Set.range f = S.expVec '' {a | Amplitude a} := by
    ext x
    exact ⟨fun ⟨a, he⟩ => ⟨a.val, a.property, he⟩, fun ⟨a, ha, he⟩ => ⟨⟨a, ha⟩, he⟩⟩
  have ht : Total f := (totalSpan f).2 (hf.symm ▸ S.expVec_total)
  exact eqByTotal ht fun a => h a.property

/-- Two graph-bounded actions with the same normalized symbol on the annular
ket core and all amplitude bras agree on the entire energy domain. -/
theorem idealColour_graph_eq_of_symbol (S : Sectors H) (c : Constants)
    {U V : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E}
    (hU : IdealColourGraphBound S c U) (hV : IdealColourGraphBound S c V)
    (h : ∀ {a : Amp}, Amplitude a → ∀ (z : Label) (_ : BoundedLabel c.hbar z)
      (hd : S.expVec (amplitude c.hbar z) ∈ (idealColourEnergyPower S c).domain),
      let b := S.expVec (amplitude c.hbar z)
      ⟪S.expVec a, U ⟨b, hd⟩⟫_ℂ / ⟪S.expVec a, b⟫_ℂ =
        ⟪S.expVec a, V ⟨b, hd⟩⟫_ℂ / ⟪S.expVec a, b⟫_ℂ) : U = V := by
  let M : Submodule ℂ (H.E × H.E) := (⊤ : Submodule ℂ H.E).prod ⊥
  have hM : IsClosed (M : Set (H.E × H.E)) := isClosed_univ.prod isClosed_singleton
  ext v
  have hv := idealColour_mem_closed_graph S c (hU.sub hV) M hM (fun z hz hd => by
    have he : U ⟨_, hd⟩ = V ⟨_, hd⟩ := idealColour_eq_of_coherent_matrix S fun ha =>
      (div_left_inj' (idealColour_overlap_ne S ha (amplitude_valid c.quantum z))).mp (h ha z hz hd)
    change _ ∈ (⊤ : Submodule ℂ H.E) ∧ U ⟨_, hd⟩ - V ⟨_, hd⟩ ∈ (⊥ : Submodule ℂ H.E)
    simp [he]) v
  exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hv.2)

end QG.Scalar.Dynamics.Radiation
