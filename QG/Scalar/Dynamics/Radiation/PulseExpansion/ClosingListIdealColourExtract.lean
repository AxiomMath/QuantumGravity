import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractGraph

/-! The exact quadratic column and Stone cancellation on the full energy graph. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private idealColour_overlap_ne from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslate

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private def idealColourRead (u v : H.E) : H.E →ₗ[ℂ] ℂ :=
  (⟪u, v⟫_ℂ)⁻¹ • (innerSL ℂ u).toLinearMap

private theorem idealColourRead_apply (u v w : H.E) :
    idealColourRead u v w = ⟪u, w⟫_ℂ / ⟪u, v⟫_ℂ := by
  change (⟪u, v⟫_ℂ)⁻¹ * ⟪u, w⟫_ℂ = _
  rw [div_eq_mul_inv, mul_comm]

private def idealColourOddDifference {H : Hilbert} {E : PartialOp H}
    (F : ℝ → E.domain →ₗ[ℂ] H.E) (t : ℝ) : E.domain →ₗ[ℂ] H.E :=
  (8 : ℂ) • (F t - F (-t)) - (F (2 * t) - F (-(2 * t)))

section Quadratic

variable (S : Sectors H) (c : Constants)
variable (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) {R : Op H}
variable {X : Amp} (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))

/-- The laboratory graph column obtained by cancelling the cubic displacement term. -/
def idealColourQuadratic (S : Sectors H) (c : Constants)
    (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) {X : Amp}
    (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)) :
    (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E :=
  (12 : ℂ)⁻¹ • idealColourOddDifference (idealColourConjugated S c T hX hW) 1

/-- The fixed two-scale formula evaluates the extracted column on any graph vector. -/
theorem idealColourQuadratic_apply (v : (idealColourEnergyPower S c).domain) :
    let F := idealColourConjugated S c T hX hW
    idealColourQuadratic S c T hX hW v = (12 : ℝ)⁻¹ •
      ((8 : ℝ) • (F 1 v - F (-1) v) - (F 2 v - F (-2) v)) := by
  intro F
  change (12 : ℂ)⁻¹ • ((8 : ℂ) • (F 1 v - F (-1) v) -
    (F (2 * 1) v - F (-(2 * 1)) v)) = _
  rw [mul_one, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.coe_smul,
    show (12 : ℂ)⁻¹ = (((12 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.coe_smul]

private theorem idealColourOddDifference_graphBound (hT : IdealColourGraphBound S c T) (t : ℝ) :
    IdealColourGraphBound S c (idealColourOddDifference (idealColourConjugated S c T hX hW) t) := by
  let hF := idealColourConjugated_graphBound S c hT hX hW
  exact (((hF t).sub (hF (-t))).smul 8).sub ((hF (2*t)).sub (hF (-(2*t))))

/-- The extracted column is bounded from the laboratory energy graph. -/
theorem idealColourQuadratic_graphBound (hT : IdealColourGraphBound S c T) :
    IdealColourGraphBound S c (idealColourQuadratic S c T hX hW) :=
  (idealColourOddDifference_graphBound S c T hX hW hT 1).smul _

/-- The normalized symbol after conjugation and subtraction at any real displacement parameter. -/
theorem idealColourConjugated_sub_symbol (hSymbol : IdealColourCoherentSymbol S T R)
    {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (hd : S.expVec b ∈ (idealColourEnergyPower S c).domain) (t : ℝ) :
    ⟪S.expVec a, (idealColourConjugated S c T hX hW t - T) ⟨S.expVec b, hd⟩⟫_ℂ /
      ⟪S.expVec a, S.expVec b⟫_ℂ =
    (t : ℂ)^3 * idealColourSymbol S R X X + (t : ℂ)^2 * idealColourLinearSymbol S R X a b +
      (t : ℂ) * idealColourQuadraticSymbol S R X a b := by
  let ht := ((idealColourDisplacement_graph S c hX hW t).choose_spec.2 ⟨S.expVec b, hd⟩).choose
  change ⟪S.expVec a, (S.displacement (t • X)).symm
    (T ⟨S.displacement (t • X) (S.expVec b), ht⟩) - T ⟨S.expVec b, hd⟩⟫_ℂ / _ = _
  have hTX : Amplitude (t • X) := amplitude_smul (t : ℂ) hX
  rw [idealColourSymbol_displacement S hSymbol hTX ha hb hd ht]
  exact idealColourSymbol_center_degree S R hX ha hb t

private theorem idealColourOddDifference_symbol (hSymbol : IdealColourCoherentSymbol S T R)
    {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (hd : S.expVec b ∈ (idealColourEnergyPower S c).domain) (t : ℝ) :
    ⟪S.expVec a, idealColourOddDifference (idealColourConjugated S c T hX hW) t
        ⟨S.expVec b, hd⟩⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ =
      12 * (t : ℂ) * idealColourQuadraticSymbol S R X a b := by
  let F := idealColourConjugated S c T hX hW
  let read := idealColourRead (S.expVec a) (S.expVec b)
  let v : (idealColourEnergyPower S c).domain := ⟨S.expVec b, hd⟩
  have hRead (s : ℝ) : read ((F s - T) v) =
      (s : ℂ)^3 * idealColourSymbol S R X X + (s : ℂ)^2 * idealColourLinearSymbol S R X a b +
        (s : ℂ) * idealColourQuadraticSymbol S R X a b := by
    exact (idealColourRead_apply _ _ _).trans (idealColourConjugated_sub_symbol S c T hX hW hSymbol ha hb hd s)
  have hDiff (s : ℝ) : F s - F (-s) = (F s - T) - (F (-s) - T) := by abel
  rw [← idealColourRead_apply]
  change read (idealColourOddDifference F t v) = _
  unfold idealColourOddDifference
  rw [hDiff t, hDiff (2*t)]
  change read ((8 : ℂ) • ((F t - T) v - (F (-t) - T) v) -
    ((F (2*t) - T) v - (F (-(2*t)) - T) v)) = _
  simp only [map_sub, map_smul, hRead, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, smul_eq_mul]
  ring

/-- The overlap-normalized symbol of the extracted graph action is exactly quadratic. -/
theorem idealColourQuadratic_symbol (hSymbol : IdealColourCoherentSymbol S T R)
    {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (hd : S.expVec b ∈ (idealColourEnergyPower S c).domain) :
    ⟪S.expVec a, idealColourQuadratic S c T hX hW ⟨S.expVec b, hd⟩⟫_ℂ /
      ⟪S.expVec a, S.expVec b⟫_ℂ = idealColourQuadraticSymbol S R X a b := by
  rw [idealColourQuadratic, LinearMap.smul_apply, inner_smul_right, mul_div_assoc,
    idealColourOddDifference_symbol S c T hX hW hSymbol ha hb hd]
  norm_num [← mul_assoc]

/-- The two-scale odd difference equals twelve times the displacement parameter
applied to the extracted column, everywhere on the original energy graph. -/
theorem idealColourQuadratic_odd_difference (hT : IdealColourGraphBound S c T)
    (hSymbol : IdealColourCoherentSymbol S T R) (s : ℝ)
    (v : (idealColourEnergyPower S c).domain) :
    let F := idealColourConjugated S c T hX hW
    let Q := idealColourQuadratic S c T hX hW
    (12 * s : ℝ) • Q v = (8 : ℝ) • (F s v - F (-s) v) - (F (2 * s) v - F (-(2 * s)) v) := by
  intro F Q
  have he : ((12 * s : ℝ) : ℂ) • Q = idealColourOddDifference F s :=
    idealColour_graph_eq_of_symbol S c ((idealColourQuadratic_graphBound S c T hX hW hT).smul _)
      (idealColourOddDifference_graphBound S c T hX hW hT s) (fun ha z _ hd => by
        dsimp only
        rw [LinearMap.smul_apply, inner_smul_right, mul_div_assoc,
          idealColourQuadratic_symbol S c T hX hW hSymbol ha (amplitude_valid c.quantum z) hd,
          idealColourOddDifference_symbol S c T hX hW hSymbol ha (amplitude_valid c.quantum z) hd]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat])
  have hv := DFunLike.congr_fun he v
  change ((12 * s : ℝ) : ℂ) • Q v =
    (8 : ℂ) • (F s v - F (-s) v) - (F (2*s) v - F (-(2*s)) v) at hv
  rw [Complex.coe_smul, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.coe_smul] at hv
  exact hv

/-- Equality of the quadratic symbols on the annular ket core identifies the
two extracted columns on the entire laboratory graph. -/
theorem idealColourQuadratic_eq_of_symbol (hT : IdealColourGraphBound S c T)
    (hSymbol : IdealColourCoherentSymbol S T R)
    {Y : Amp} (hY : Amplitude Y) (hYW : Amplitude (weightAmp (softConcentrationWeight c 255) Y))
    (hEq : ∀ {a : Amp}, Amplitude a → ∀ z : Label, BoundedLabel c.hbar z →
      idealColourQuadraticSymbol S R X a (amplitude c.hbar z) =
        idealColourQuadraticSymbol S R Y a (amplitude c.hbar z)) :
    idealColourQuadratic S c T hX hW = idealColourQuadratic S c T hY hYW := by
  apply idealColour_graph_eq_of_symbol S c (idealColourQuadratic_graphBound S c T hX hW hT)
    (idealColourQuadratic_graphBound S c T hY hYW hT)
  intro a ha z hz hd
  dsimp only
  rw [idealColourQuadratic_symbol S c T hX hW hSymbol ha (amplitude_valid c.quantum z) hd,
    idealColourQuadratic_symbol S c T hY hYW hSymbol ha (amplitude_valid c.quantum z) hd]
  exact hEq ha z hz

/-- Exact comoving cancellation, including membership of every laboratory graph
vector in the ordinary Stone domain for the cancelling label. -/
theorem idealColourQuadratic_cancel (hT : IdealColourGraphBound S c T)
    (hSymbol : IdealColourCoherentSymbol S T R)
    {g : Amp} (hg : Amplitude g) {A : Spectrum H} (hA : Stone A (fun t => S.displacement (t • g)))
    {r : ℝ} (hScalar : (r : ℂ) = idealColourSymbol S R X X)
    (hLinear : ∀ {a b : Amp}, Amplitude a → Amplitude b →
      idealColourLinearSymbol S R X a b = idealColourStoneSymbol c g a b)
    (v : (idealColourEnergyPower S c).domain) :
    ∃ y, Graph A.operator (v : H.E) y ∧
      idealColourConjugated S c T hX hW 1 v = T v + r • (v : H.E) +
        (-1 / c.hbar : ℝ)⁻¹ • y + idealColourQuadratic S c T hX hW v := by
  let P := idealColourEnergyPower S c
  let F := idealColourConjugated S c T hX hW
  let Q := idealColourQuadratic S c T hX hW
  let κ : ℝ := -1 / c.hbar
  let U := F 1 - T - (r : ℂ) • P.domain.subtype - Q
  let Y := (κ : ℂ) • U
  have hκ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) c.quantum.ne')
  have hId : IdealColourGraphBound S c P.domain.subtype :=
    ⟨1, zero_le_one, fun w => by simpa only [Submodule.subtype_apply, one_mul] using
      (le_add_of_nonneg_right (norm_nonneg (P w)) : ‖(w : H.E)‖ ≤ _)⟩
  have hU : IdealColourGraphBound S c U :=
    (((idealColourConjugated_graphBound S c hT hX hW 1).sub hT).sub (hId.smul _)).sub
      (idealColourQuadratic_graphBound S c T hX hW hT)
  have hClosed : IsClosed (A.operator.graph : Set (H.E × H.E)) :=
    (show IsSelfAdjoint A.operator from A.real id measurable_id).isClosed
  have hy : Graph A.operator (v : H.E) (Y v) := by
    apply graphMem.mpr (idealColour_mem_closed_graph S c (hU.smul _) A.operator.graph hClosed ?_ v)
    intro z _ hd
    let b := amplitude c.hbar z
    let w : P.domain := ⟨S.expVec b, hd⟩
    have hb := amplitude_valid c.quantum z
    obtain ⟨y, hy, _⟩ := ordinary_graph S hg hb hA
    have hMatch : U w = (κ : ℂ)⁻¹ • y := by
      apply idealColour_eq_of_coherent_matrix S
      intro a ha
      apply (div_left_inj' (idealColour_overlap_ne S ha hb)).mp
      let read := idealColourRead (S.expVec a) (S.expVec b)
      rw [← idealColourRead_apply, ← idealColourRead_apply]
      change read (U w) = read ((κ : ℂ)⁻¹ • y)
      have hConj := (idealColourRead_apply (S.expVec a) (S.expVec b) ((F 1 - T) w)).trans
        (idealColourConjugated_sub_symbol S c T hX hW hSymbol ha hb hd 1)
      have hQuad := (idealColourRead_apply (S.expVec a) (S.expVec b) (Q w)).trans
        (idealColourQuadratic_symbol S c T hX hW hSymbol ha hb hd)
      have hScalarRead : read ((r : ℂ) • (w : H.E)) = (r : ℂ) := by
        rw [map_smul, idealColourRead_apply]
        change (r : ℂ) * (⟪S.expVec a, S.expVec b⟫_ℂ / _) = _
        rw [div_self (idealColour_overlap_ne S ha hb), mul_one]
      have hStone : read ((κ : ℂ)⁻¹ • y) = idealColourStoneSymbol c g a b := by
        rw [idealColourRead_apply, ← Complex.ofReal_inv, Complex.coe_smul]
        exact idealColourStone_symbol S c hg ha hb hA hy
      change read (((F 1 - T) w - (r : ℂ) • (w : H.E)) - Q w) = _
      change read ((F 1 - T) w) = _ at hConj
      change read (Q w) = _ at hQuad
      rw [map_sub, map_sub, hConj, hQuad, hScalarRead, hStone, hScalar, hLinear ha hb]
      simp only [Complex.ofReal_one, one_pow, one_mul, b]
      abel
    apply graphMem.mp
    change Graph A.operator (S.expVec b) ((κ : ℂ) • U w)
    rwa [hMatch, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  refine ⟨Y v, hy, ?_⟩
  change F 1 v = T v + r • (v : H.E) + κ⁻¹ • Y v + Q v
  rw [← Complex.coe_smul r, ← Complex.coe_smul κ⁻¹, Complex.ofReal_inv]
  change F 1 v = T v + (r : ℂ) • (v : H.E) + (κ : ℂ)⁻¹ • ((κ : ℂ) • U v) + Q v
  rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]
  change F 1 v = T v + (r : ℂ) • (v : H.E) +
    (F 1 v - T v - (r : ℂ) • (v : H.E) - Q v) + Q v
  abel

end Quadratic
end QG.Scalar.Dynamics.Radiation
