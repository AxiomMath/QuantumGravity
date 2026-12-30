import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumOrbit
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFinite

/-! Signed comparison against the forced first-variation column. -/

noncomputable section

open MeasureTheory NormedSpace Set
open scoped Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private idealVacuumOrbit_spectral from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumOrbit
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private idealColour_cis_norm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourPath

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

/-- The signed generator difference on the affine reference, after removing
the action phase and ordinary centre velocity. -/
def idealVacuumOrbit_defect (S : Sectors H) (A : Op H) (κ : ℝ)
    (X : Amp) (scalar b : ℝ) (f v y : H.E) : H.E :=
  let D := S.displacement X
  κ • (D.symm (A (D v)) - A v - scalar • v - b • f) - y

/-- The transported defect gives the signed Duhamel identity when
integrable. Its norm also gives a uniform estimate via the derivative bound. -/
theorem idealVacuumOrbit_reference_defect (S : Sectors H) {h κ : ℝ} (hh : 0 < h) (hκ : κ ≠ 0)
    {A : Op H} (hA : IsSelfAdjoint A) {U : ℝ → Unitary H H}
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    {Ω : H.E} (hΩ : A Ω = 0) (f : H.E) (b : ℝ) {t : ℝ} (X : IdealColourFinitePath κ t)
    (hFirst : ∀ s ∈ uIcc 0 t, ∃ z, Graph ((S.fock h).energy.power 1)
      (Ω + b • idealVacuumOrbit U κ f s) z) :
    let V := fun s => Ω + b • idealVacuumOrbit U κ f s
    let D := fun s => S.displacement (X.centre s)
    let F := fun s => cis (X.action s) • D s (V s)
    ∃ y : ℝ → H.E,
      (∀ s ∈ uIcc 0 t, ∃ B : Spectrum H, Stone B (fun r => S.displacement (r • X.velocity s)) ∧
        Graph B.operator (V s) (y s)) ∧
      let G := fun s => idealVacuumOrbit_defect S A κ (X.centre s)
        (X.scalar s) b f (V s) (y s)
      let e := fun s => -(Complex.I • (cis (X.action s) • D s (G s)))
      (IntervalIntegrable (fun s => U (t-s) (e s)) volume 0 t →
        F t - U t (F 0) = ∫ s in (0 : ℝ)..t, U (t-s) (e s)) ∧
      (IntervalIntegrable (fun s => U (t-s) (e s)) volume 0 t →
        ‖F t - U t (F 0)‖ ≤ ∫ s in uIoc 0 t, ‖G s‖) ∧
      (∀ {M : ℝ}, (∀ s ∈ uIcc 0 t, ‖G s‖ ≤ M) → ‖F t - U t (F 0)‖ ≤ M * |t|) := by
  intro V D F
  obtain ⟨K, hK, hWave⟩ := idealVacuumOrbit_spectral hA hU
  obtain ⟨_, _, hVelGraph⟩ := marked_ordinary_stone_graph_price S hh
  have hStone (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ∃ y : H.E, ∃ B : Spectrum H, Stone B (fun r => S.displacement (r • X.velocity s)) ∧
        Graph B.operator (V s) y := by
    obtain ⟨z, hz⟩ := hFirst s hs
    obtain ⟨hg, hgw⟩ := X.velocity_amplitude s hs
    obtain ⟨B, hB⟩ := ordinaryStone_exists S hg
    obtain ⟨y, hy, _⟩ := hVelGraph hg hgw hB hz
    exact ⟨y, B, hB, hy⟩
  choose! y hy using hStone
  refine ⟨y, hy, ?_⟩
  intro G e
  have hV (s : ℝ) : HasDerivAt V
      (Complex.I • (κ • (A (V s) + b • f))) s := by
    have hd := ((idealVacuumOrbit_derivative hA hU f s).const_smul b).const_add Ω
    have hAV : A (V s) + b • f = b • (A (idealVacuumOrbit U κ f s) + f) := by
      dsimp only [V]
      rw [map_add, hΩ, zero_add, map_real_smul A A.continuous, smul_add]
    rw [hAV]
    convert hd using 1
    rw [smul_comm b ((κ : ℂ) * Complex.I), mul_smul, Complex.coe_smul, smul_comm κ Complex.I]
  have hGraph (s : ℝ) (_hs : s ∈ uIcc 0 t) : Graph K.operator (F s) (A (F s)) := by
    rw [hK, everywhereGraph]
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt F (κ • (Complex.I • A (F s)) + e s) s := by
    obtain ⟨z, hz⟩ := hFirst s hs
    obtain ⟨hg, hgw⟩ := X.velocity_amplitude s hs
    obtain ⟨B, hB, hGraphB⟩ := hy s hs
    let p := κ • (A (V s) + b • f) + y s + (κ * X.scalar s) • V s
    have hp : Complex.I • (κ • (A (V s) + b • f)) + Complex.I •
        (y s + ((pairAmp (X.centre s) (X.velocity s)).im +
          (κ * X.scalar s - (pairAmp (X.centre s) (X.velocity s)).im)) • V s) =
          Complex.I • p := by
      rw [show (pairAmp (X.centre s) (X.velocity s)).im +
          (κ * X.scalar s - (pairAmp (X.centre s) (X.velocity s)).im) = κ * X.scalar s by ring,
        ← smul_add]
      dsimp only [p]
      rw [add_assoc]
    have hd := idealColour_reference_derivative S hh X.amplitude X.weighted hg hgw
      (X.centre_derivative s hs) (X.weighted_derivative s hs) (X.action_derivative s hs)
      (hV s) hz hB hGraphB
    change HasDerivAt F _ s at hd
    rw [hp, map_smul, smul_comm (cis (X.action s))] at hd
    have hSum : p + G s = κ • (D s).symm (A (D s (V s))) := by
      dsimp only [p, G, idealVacuumOrbit_defect, D]
      simp only [smul_add, smul_sub, smul_smul]
      abel
    have hκA : κ • A (F s) = cis (X.action s) • D s (p + G s) := by
      rw [hSum, map_real_smul (D s) (D s).continuous, LinearIsometryEquiv.apply_symm_apply]
      dsimp only [F]
      rw [map_smul, smul_comm κ]
    convert hd using 1
    rw [smul_comm κ, hκA]
    simp only [map_add, smul_add, e, add_neg_cancel_right, D]
  have heNorm (s : ℝ) : ‖e s‖ = ‖G s‖ := by
    dsimp only [e]
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul, norm_smul, idealColour_cis_norm,
      one_mul, LinearIsometryEquiv.norm_map]
  obtain ⟨hInt, hBound⟩ := idealColour_signed_defect hκ hWave t hGraph hDeriv
  refine ⟨hInt, ?_, fun hM => hBound fun s hs => (heNorm s).trans_le (hM s hs)⟩
  intro hi
  rw [hInt hi]
  simpa only [LinearIsometryEquiv.norm_map, heNorm] using
    (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun s => U (t-s) (e s))
      (a := (0 : ℝ)) (b := t))

/-- Uniform bound for the affine comparison with the vacuum as its literal
initial column. Only the first energy graph is needed along the path. -/
theorem idealVacuumOrbit_reference_bound (S : Sectors H) {h κ : ℝ} (hh : 0 < h) (hκ : κ ≠ 0)
    {A : Op H} (hA : IsSelfAdjoint A) {U : ℝ → Unitary H H}
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    {Ω : H.E} (hΩ : A Ω = 0) (f : H.E) (b : ℝ) {t : ℝ} (X : IdealColourFinitePath κ t)
    {M₁ E : ℝ} (hFirst : ∀ s ∈ uIcc 0 t, (S.fock h).energy.graphBound 1
      (Ω + b • idealVacuumOrbit U κ f s) M₁)
    (hDefect : ∀ s ∈ uIcc 0 t, ∀ {y : H.E},
      (∃ B : Spectrum H, Stone B (fun r => S.displacement (r • X.velocity s)) ∧
        Graph B.operator (Ω + b • idealVacuumOrbit U κ f s) y) →
      ‖idealVacuumOrbit_defect S A κ (X.centre s)
        (X.scalar s) b f (Ω + b • idealVacuumOrbit U κ f s) y‖ ≤ E) :
    let V := fun s => Ω + b • idealVacuumOrbit U κ f s
    ‖cis (X.action t) • S.displacement (X.centre t) (V t) -
      U t (cis (X.action 0) • S.displacement (X.centre 0) Ω)‖ ≤ E * |t| := by
  obtain ⟨y, hy, _, _, hBound⟩ :=
    idealVacuumOrbit_reference_defect S hh hκ hA hU hΩ f b X (fun s hs => by
      obtain ⟨z, hz, _⟩ := hFirst s hs
      exact ⟨z, hz⟩)
  simpa only [idealVacuumOrbit_zero, smul_zero, add_zero] using hBound (fun s hs => hDefect s hs (hy s hs))

end QG.Scalar.Dynamics.Radiation
