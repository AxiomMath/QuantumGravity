import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShell

/-! The first graph price on a colour prefix, for the sum of the
actual projected contacts and a single laboratory displacement. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral

variable {H : Hilbert} {c : Constants} {N : ℕ} {S : Sectors H}

theorem idealColourGraphBound_sum (J : Finset ℕ)
    {T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E}
    (h : ∀ n, IdealColourGraphBound S c (T n)) :
    IdealColourGraphBound S c (∑ n ∈ J, T n) := by
  choose C hC hOp using h
  refine ⟨∑ n ∈ J, C n, Finset.sum_nonneg fun n _ => hC n, ?_⟩
  intro v
  rw [LinearMap.sum_apply,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hOp n v)

theorem idealColourSymbol_sum_blocks (J : Finset ℕ) (S : Sectors H)
    (R : ℕ → Op H) (a b : Amp) :
    idealColourSymbol S (∑ n ∈ J, R n) a b = ∑ n ∈ J, idealColourSymbol S (R n) a b := by
  simp only [idealColourSymbol, sum_apply, inner_sum, Finset.sum_add_distrib]

theorem idealColourCoherentSymbol_sum (J : Finset ℕ)
    {T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} {R : ℕ → Op H}
    (h : ∀ n, IdealColourCoherentSymbol S (T n) (R n)) :
    IdealColourCoherentSymbol S (∑ n ∈ J, T n) (∑ n ∈ J, R n) := by
  intro a b ha hb hd
  rw [LinearMap.sum_apply,inner_sum,Finset.sum_div,idealColourSymbol_sum_blocks]
  exact Finset.sum_congr rfl fun n _ => h n ha hb hd

theorem idealColourQuadratic_sum (J : Finset ℕ) (S : Sectors H) (c : Constants)
    (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    {X : Amp} (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)) :
    idealColourQuadratic S c (∑ n ∈ J, T n) hX hW =
      ∑ n ∈ J, idealColourQuadratic S c (T n) hX hW := by
  ext v
  have hF (t : ℝ) : idealColourConjugated S c (∑ n ∈ J, T n) hX hW t v =
      ∑ n ∈ J, idealColourConjugated S c (T n) hX hW t v := by
    let D := S.displacement (t • X)
    let u := idealColour_displacedKet S c hX hW v t
    change D.symm ((∑ n ∈ J, T n) u) = ∑ n ∈ J, D.symm (T n u)
    rw [LinearMap.sum_apply,map_sum]
  simp only [LinearMap.sum_apply, idealColourQuadratic_apply, hF, ← Finset.sum_sub_distrib,
    Finset.smul_sum]

def pulseContactBlock (S : Sectors H) (B : ℕ → Op H) (J : Finset ℕ) : Op H :=
  ∑ n ∈ J, wickVertexDyadic_physicalSymmetry S (B n)

def pulseQuadraticCost (w : SplittingWindows N c) (L : ℝ) (X : Amp) (J : Finset ℕ) : ℝ :=
  ∑ n ∈ J, pulseShellCost w n X * (pulseShellWidth w + idealColourCutRadius w n / L)

theorem pulseQuadraticCost_nonnegative (w : SplittingWindows N c) {L : ℝ}
    (hL : 0 < L) (X : Amp) (J : Finset ℕ) : 0 ≤ pulseQuadraticCost w L X J :=
  Finset.sum_nonneg fun n _ => mul_nonneg (pulseShellCost_nonnegative w n X)
    (add_nonneg (zero_le_one.trans (pulseShellWidth_one w))
      (div_nonneg (zero_le_one.trans (idealColourCut_radius_one w n)) hL.le))

/-- Uniform in both prefix endpoints. The same block gives the full
coherent symbol and prices its quadratic translation at every scale. -/
theorem pulse_prefix_price
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) {B : ℕ → Op H} (hB : PulseContacts P R ρ w S B)
    (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) :
    ∃ K ≥ (0:ℝ), ∀ (i : Fin 2) (M : ℕ) (U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E),
      (∀ v : (idealColourEnergyPower S c).domain,
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (U v))) →
      let J := wickVertexDyadic_colourBlockPrefix w.d i M
      let A := pulseContactBlock S B J
      IdealColourGraphBound S c U ∧ IsSelfAdjoint A ∧ IdealColourCoherentSymbol S U A ∧
      ∀ {L : ℝ}, 0 < L → ∀ {X : Amp} (hX : Amplitude X)
        (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
      ∀ (v : (idealColourEnergyPower S c).domain) {z : H.E},
        Graph ((S.fock (L*c.hbar)).energy.power 1) (v:H.E) z →
        ‖idealColourQuadratic S c U hX hW v‖ ≤ K*pulseQuadraticCost w L X J * ‖z‖ := by
  obtain ⟨T,K,hK,hT,hShell⟩ := pulse_contact_bands P R hρ hρ₀ hρ₁ w S hB V hV
  refine ⟨3*K,by positivity,?_⟩
  intro i M U hU J A
  rw [← idealColourShell_sum_eq_prefix w S V T hT i M U hU]
  refine ⟨idealColourGraphBound_sum J (fun n => (hShell n).1), ?_,
    idealColourCoherentSymbol_sum J (fun n => (hShell n).2.2.1), ?_⟩
  · unfold A pulseContactBlock IsSelfAdjoint
    rw [star_sum]
    exact Finset.sum_congr rfl fun n _ => (hShell n).2.1.star_eq
  · intro L hL X hX hW v z hz
    rw [idealColourQuadratic_sum,LinearMap.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    unfold pulseQuadraticCost
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    exact (((hShell n).2.2.2 hX hW).first hL v hz).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
