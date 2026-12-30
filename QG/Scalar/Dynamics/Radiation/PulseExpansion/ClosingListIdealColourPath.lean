import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourStone
import QG.Scalar.Fields.Returns.Closing.RareReturnWickStone

/-! The phase and centre cancellations on the laboratory old-colour path. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

variable {H : Hilbert}

private theorem idealColour_cis_norm (t : ℝ) : ‖cis t‖ = 1 := by
  simp [cis, Complex.norm_exp]

/-- The ordinary displacement conjugates the full Wick generator on its
maximal graph, by differentiation of the exact translated action. -/
theorem idealColour_wick_translate (P : WickForm) (S : Sectors H) (B : WhiteBasis)
    {X : Amp} (hX : Amplitude X) {v y : H.E}
    (hy : Graph ((P.translated (shift X)).stoneSpectrum S B).operator v y) :
    Graph (P.stoneSpectrum S B).operator (S.displacement X v) (S.displacement X y) := by
  apply ((P.stone_action S B).2 _ _).mp
  have h := (((P.translated (shift X)).stone_action S B).2 v y).mpr hy
  let D := (S.displacement X).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := D.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => S.displacement X ((P.translated (shift X)).action S B t v))
    (S.displacement X (Complex.I • y)) 0 at hd
  simpa only [Function.comp_def, ← P.action_translate S B hX, map_smul] using hd

/-- A column of the translated maximal colour generator. The centre-velocity
Stone column and the scalar action have been exposed. The residual norms
use the signed physical-time normalization. The last price is absolute so
it may use higher energy moments of the input to the reference orbit. -/
def IdealColourTranslatedGraph (S : Sectors H) (K : Spectrum H) (h κ : ℝ)
    (X g : Amp) (v vK : H.E) (r Q E : ℝ) : Prop :=
  ∀ {z₁ y : H.E}, Graph ((S.fock h).energy.power 1) v z₁ →
    (∃ A : Spectrum H, Stone A (fun t => S.displacement (t • g)) ∧ Graph A.operator v y) →
    ∃ q e : H.E, Graph K.operator (S.displacement X v)
      (S.displacement X (vK + κ⁻¹ • y + r • v + q + e)) ∧
      ‖κ • q‖ ≤ Q * ‖z₁‖ ∧ ‖κ • e‖ ≤ E

/-- Along `U s v` the weighted label derivative supplies the Stone column
of the centre velocity. The scalar action cancels the ordinary Weyl phase
and the translated constant. The translated quadratic is paid
on the reached first graph and the cut error uniformly on the orbit. -/
theorem idealColour_reference_bound (S : Sectors H) {h κ : ℝ} (hh : 0 < h) (hκ : κ ≠ 0)
    {K : Spectrum H} {U : ℝ → Unitary H H}
    (hU : ∀ s u, U s u = K.bounded (wave (κ*s)) u)
    {v y₀ : H.E} (hBase : Graph K.operator v y₀) (t : ℝ)
    {X X' : ℝ → Amp} {θ scalar : ℝ → ℝ}
    (hX : ∀ s, Amplitude (X s))
    (hXw : ∀ s, Amplitude (weightAmp (labelWeight 1) (X s)))
    (hVel : ∀ s ∈ uIcc 0 t, Amplitude (X' s) ∧ Amplitude (weightAmp (labelWeight 1) (X' s)))
    (hXd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => ampLp (X r)) (ampLp (X' s)) s)
    (hXwd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (X r)))
      (ampLp (weightAmp (labelWeight 1) (X' s))) s)
    (hAction : ∀ s ∈ uIcc 0 t, HasDerivAt θ
      (κ * scalar s - (pairAmp (X s) (X' s)).im) s)
    {M₁ Q E : ℝ} (hQ : 0 ≤ Q)
    (hFirst : ∀ s ∈ uIcc 0 t, (S.fock h).energy.graphBound 1 (U s v) M₁)
    (hTranslated : ∀ s ∈ uIcc 0 t,
      IdealColourTranslatedGraph S K h κ (X s) (X' s) (U s v) (U s y₀) (scalar s) Q E) :
    let F := fun s => cis (θ s) • S.displacement (X s) (U s v)
    ‖F t - U t (F 0)‖ ≤ (Q * M₁ + E) * |t| := by
  intro F
  obtain ⟨C, _, hVelGraph⟩ := marked_ordinary_stone_graph_price S hh
  have hAt (s : ℝ) (hs : s ∈ uIcc 0 t) : ∃ a d : H.E,
      Graph K.operator (F s) a ∧ HasDerivAt F (κ • (Complex.I • a) + d) s ∧
        ‖d‖ ≤ Q * M₁ + E := by
    obtain ⟨z₁, hz₁, hn₁⟩ := hFirst s hs
    obtain ⟨hg, hgw⟩ := hVel s hs
    obtain ⟨A, hA⟩ := ordinaryStone_exists S hg
    obtain ⟨y, hy, _⟩ := hVelGraph hg hgw hA hz₁
    obtain ⟨q, e, hK, hq, he⟩ := hTranslated s hs hz₁ ⟨A, hA, hy⟩
    let W := S.displacement (X s)
    let p := κ • U s y₀ + y + (κ * scalar s) • U s v
    let a := cis (θ s) • W (U s y₀ + κ⁻¹ • y + scalar s • U s v + q + e)
    let d := -(Complex.I • (cis (θ s) • W (κ • q + κ • e)))
    have ha : Graph K.operator (F s) a :=
      graphMem.mpr (K.operator.graph.smul_mem (cis (θ s)) (graphMem.mp hK))
    have hκa : κ • a = cis (θ s) • W (p + (κ • q + κ • e)) := by
      dsimp only [a, p]
      rw [smul_comm κ, ← map_real_smul W W.continuous]
      simp only [smul_add, smul_smul, mul_inv_cancel₀ hκ, one_smul]
      congr 2
      abel
    have hDeriv := idealColour_reference_derivative S hh hX hXw hg hgw
      (hXd s hs) (hXwd s hs) (hAction s hs) (idealColour_orbit hκ hU hBase s).2 hz₁ hA hy
    have hp : κ • (Complex.I • U s y₀) + Complex.I •
        (y + ((pairAmp (X s) (X' s)).im + (κ * scalar s - (pairAmp (X s) (X' s)).im)) • U s v) =
        Complex.I • p := by
      rw [show (pairAmp (X s) (X' s)).im + (κ * scalar s - (pairAmp (X s) (X' s)).im) =
        κ * scalar s by ring, smul_comm κ, ← smul_add, ← add_assoc]
    have hd : HasDerivAt F (Complex.I • (cis (θ s) • W p)) s := by
      change HasDerivAt F _ s at hDeriv
      rwa [hp, map_smul, smul_comm (cis (θ s))] at hDeriv
    refine ⟨a, d, ha, ?_, ?_⟩
    · convert hd using 1
      rw [smul_comm κ, hκa]
      simp only [map_add, smul_add, d, add_neg_cancel_right]
    · dsimp only [d]
      rw [norm_neg, norm_smul, Complex.norm_I, one_mul, norm_smul, idealColour_cis_norm,
        one_mul, LinearIsometryEquiv.norm_map]
      exact (norm_add_le _ _).trans (add_le_add
        (hq.trans (mul_le_mul_of_nonneg_left hn₁ hQ))
        he)
  choose! a d ha hd hn using hAt
  exact (idealColour_signed_defect hκ hU t ha hd).2 hn

end QG.Scalar.Dynamics.Radiation
