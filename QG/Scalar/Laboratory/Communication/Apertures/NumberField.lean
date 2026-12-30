import QG.Scalar.Measurements.Area.Focusing.AreaSourceNumberForms
import QG.Scalar.Fields.Operators.LabelDual
import Mathlib.Analysis.Normed.Operator.Banach

/-! Uniform physical quadrature control on the first shifted number graph. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Spectral Boson.Removal
open QG.Scalar.Fields (screenSpace screen_valid screen_rep)
open private NumberSymbol NumberSymbol.add linear_numberSymbol quadratic_numberSymbol number_nonneg number_power_core
  from QG.Scalar.Measurements.Area.Focusing.AreaSourceNumberForms
open private coherentInputs coherent_inputs_dense config_total from QG.Boson.Removal.Extension

set_option autoImplicit false

private theorem shift_congr_ae {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : shift f = shift g := by
  apply ext_inner_left ℝ
  intro u
  rw [shift_inner u hf, shift_inner u hg, realFrame_pair_congr EventuallyEq.rfl he]

private def screenShift : screenSpace →L[ℝ] realFrameSpace :=
  let L : screenSpace →ₗ[ℝ] realFrameSpace := {
    toFun := fun f => shift (frameRep f)
    map_add' := fun f g => by
      change shift (frameRep (f + g : screenSpace)) = shift (frameRep f) + shift (frameRep g)
      rw [shift_congr_ae (screen_valid (f + g)) (amplitude_add (screen_valid f) (screen_valid g))
        (frameRep_add (f : RealFrameAmbient) g), shift_add (screen_valid f) (screen_valid g)]
    map_smul' := fun s f => by
      change shift (frameRep (s • f : screenSpace)) = s • shift (frameRep f)
      rw [shift_congr_ae (screen_valid (s • f)) (amplitude_smul (s : ℂ) (screen_valid f))
        (frameRep_smul (s : ℂ) (f : RealFrameAmbient)), shift_smul s (screen_valid f)] }
  L.mkContinuous 2 (fun f => by
    change ‖shift (frameRep f)‖ ≤ 2 * ‖(f : RealFrameAmbient)‖
    simpa only [← ampLp_norm (screen_valid f), screen_rep] using shift_bound (screen_valid f))

private def numberEntry {c : Constants} (a : Shear c) (u v : realFrameSpace) :
    screenSpace →L[ℝ] ℂ :=
  let p (r : realFrameSpace) :=
    ((innerSL ℂ (ampLp (configuration r))).restrictScalars ℝ).comp screenSpace.subtypeL
  let d := v - u
  let q := ((ContinuousLinearMap.apply ℝ ℝ d).comp
    ((ContinuousLinearMap.apply ℝ (realFrameSpace →L[ℝ] ℝ) d).comp a.A)).comp screenShift
  let e := Complex.exp (pairAmp (configuration u) (configuration v))
  e • ((-Complex.I) • (p u - Complex.conjCLE.toContinuousLinearMap.comp (p v)) +
    (3 / (c.hbar : ℂ)) • (Complex.ofRealCLM.comp q))

set_option maxHeartbeats 500000 in
private theorem numberEntry_apply {c : Constants} (a : Shear c) (u v : realFrameSpace)
    (f : screenSpace) : numberEntry a u v f =
      a.symbol (frameRep f) u v * Complex.exp (pairAmp (configuration u) (configuration v)) := by
  have hp (r : realFrameSpace) : ⟪ampLp (configuration r), (f : RealFrameAmbient)⟫_ℂ =
      pairAmp (configuration r) (frameRep f) := by
    simpa only [screen_rep] using ampLp_inner (config_valid r) (screen_valid f)
  change Complex.exp (pairAmp (configuration u) (configuration v)) *
    ((-Complex.I) * (⟪ampLp (configuration u), (f : RealFrameAmbient)⟫_ℂ -
      conj ⟪ampLp (configuration v), (f : RealFrameAmbient)⟫_ℂ) +
      (3 / (c.hbar : ℂ)) * (a.A (shift (frameRep f)) (v-u) (v-u) : ℝ)) = _
  simp only [hp, pair_conj, Shear.symbol]
  exact mul_comm _ _

private theorem exists_number_operator {c : Constants} {H : Hilbert} (S : Sectors H)
    (a : Shear c) (b : WhiteBasis) {f : Amp} (hf : Amplitude f) :
    ∃ T : Op H,
      (∀ u v z, graphInverse (S.fock c.hbar).number 1 z = S.expVec (configuration v) →
        ⟪S.expVec (configuration u), T z⟫_ℂ =
          a.symbol f u v * Complex.exp (pairAmp (configuration u) (configuration v))) ∧
      (∀ z, Graph ((Fields.generators a S b f).1.operator)
        (graphInverse (S.fock c.hbar).number 1 z) (T z)) := by
  let N := (S.fock c.hbar).number
  let D := (Fields.generators a S b f).1
  have hSymbol : NumberSymbol S c (a.symbol f) :=
    NumberSymbol.add S (linear_numberSymbol (c := c) S hf) (quadratic_numberSymbol S a f)
  obtain ⟨T, hT⟩ := hSymbol
  refine ⟨T, hT, ?_⟩
  let V := D.operator.graph.comap ((graphInverse N 1).prod T).toLinearMap
  have hClosed : IsClosed (V : Set H.E) :=
    (multClosed D freqMeas).preimage ((graphInverse N 1).prod T).continuous
  have hSpan : Submodule.span ℂ (coherentInputs S N) ≤ V := by
    apply Submodule.span_le.mpr
    rintro z ⟨u, hu⟩
    obtain ⟨y, hy, hCoeff⟩ := Fields.cut_graph a S b hf (Fields.generators_spec a S b hf).1 u
    have hEq : T z = y := eqByTotal (config_total S) fun r =>
      (hT r u z hu).trans (hCoeff r).symm
    change (graphInverse N 1 z, T z) ∈ D.operator.graph
    rw [hu, hEq]
    exact graphMem.mp hy
  intro z
  exact graphMem.mpr ((hClosed.closure_subset_iff.mpr hSpan)
    (coherent_inputs_dense c.quantum (number_nonneg (c := c) S) (number_power_core (c := c) S) z))

set_option maxHeartbeats 800000 in
/-- On the shifted first number graph, every physical quadrature has a
common norm price proportional to the bare one-particle amplitude norm. -/
theorem physical_field_number_graph_price {c : Constants} {x : Realized c}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (w : Field x) :
    ∃ C > (0 : ℝ), ∀ {f : Amp}, Amplitude f → ∀ {v z : x.H.E},
      Graph ((S.fock c.hbar).number.power 1) v z →
      ∃ y, Graph (w.Φ f).operator (x.J v) y ∧ ‖y‖ ≤ C * normAmp f * ‖z‖ := by
  let N := (S.fock c.hbar).number
  have hN := number_nonneg (c := c) S
  have hCore := number_power_core (c := c) S
  choose T hT _ using fun f : screenSpace => exists_number_operator S a b (screen_valid f)
  have hEntry (f : screenSpace) (u v : realFrameSpace) (z : x.H.E)
      (hz : graphInverse N 1 z = S.expVec (configuration v)) :
      ⟪S.expVec (configuration u), T f z⟫_ℂ = numberEntry a u v f := by
    rw [numberEntry_apply]
    exact hT f u v z hz
  let F : screenSpace →ₗ[ℝ] Op x.H := {
    toFun := T
    map_add' := fun f g => by
      apply coherent_ext c.quantum hN hCore
      intro u v z hz
      change ⟪S.expVec (configuration u), T (f + g) z⟫_ℂ =
        ⟪S.expVec (configuration u), T f z + T g z⟫_ℂ
      rw [inner_add_right, hEntry _ _ _ _ hz, hEntry _ _ _ _ hz, hEntry _ _ _ _ hz, map_add]
    map_smul' := fun s f => by
      apply coherent_ext c.quantum hN hCore
      intro u v z hz
      change ⟪S.expVec (configuration u), T (s • f) z⟫_ℂ =
        ⟪S.expVec (configuration u), s • T f z⟫_ℂ
      rw [← Complex.coe_smul, inner_smul_right, hEntry _ _ _ _ hz, hEntry _ _ _ _ hz, map_smul]
      exact Complex.real_smul.symm }
  have hF : Continuous F := by
    apply F.continuous_of_seq_closed_graph
    intro g f Y hg hY
    apply coherent_ext c.quantum hN hCore
    intro u v z hz
    let r := (innerSL ℂ (S.expVec (configuration u))).comp (ContinuousLinearMap.apply ℂ x.H.E z)
    have h₁ : Tendsto (fun k => r (T (g k))) atTop (𝓝 (r Y)) :=
      (r.continuous.tendsto Y).comp hY
    have h₂ : Tendsto (fun k => r (T (g k))) atTop (𝓝 (numberEntry a u v f)) :=
      (((numberEntry a u v).continuous.tendsto f).comp hg).congr fun k => (hEntry (g k) u v z hz).symm
    exact (tendsto_nhds_unique h₁ h₂).trans (hEntry f u v z hz).symm
  let L : screenSpace →L[ℝ] Op x.H := ⟨F, hF⟩
  refine ⟨1 + ‖L‖, by positivity, ?_⟩
  intro f hf v z hz
  let u : screenSpace := ⟨ampLp f, by
    change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k)
    filter_upwards [frameRep_ampLp hf, hf.2] with k hk hs
    rwa [hk]⟩
  have hu : frameRep u =ᵐ[volume] f := frameRep_ampLp hf
  obtain ⟨R, hR, hGraph⟩ := exists_number_operator S a b hf
  have hEq : R = L u := by
    apply coherent_ext c.quantum hN hCore
    intro r s z hz
    change ⟪S.expVec (configuration r), R z⟫_ℂ = ⟪S.expVec (configuration r), T u z⟫_ℂ
    have hSymbol : a.symbol (frameRep u) r s = a.symbol f r s := by
      rw [Shear.symbol, Shear.symbol,
        realFrame_pair_congr (f := configuration r) EventuallyEq.rfl hu,
        realFrame_pair_congr (f := frameRep u) (g := configuration s) hu EventuallyEq.rfl,
        shift_congr_ae (screen_valid u) hf hu]
    rw [hR r s z hz, hT u r s z hz, hSymbol]
  have hv : v = graphInverse N 1 z := (graphInverse_iff hN 1 _ _).mp
    (by simpa only [Nat.cast_one] using hz)
  refine ⟨x.J (R z), (Fields.field_graph x a S b hx w hf freqMeas _ _).mp (hv.symm ▸ hGraph z), ?_⟩
  have hNorm : ‖u‖ = normAmp f := ampLp_norm hf
  rw [x.J.norm_map, hEq]
  refine ((L u).le_opNorm z).trans (mul_le_mul_of_nonneg_right ((L.le_opNorm u).trans ?_) (norm_nonneg _))
  rw [hNorm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)

end QG.Scalar.Measurements.Laboratory
