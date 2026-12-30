import QG.Scalar.Fields.Returns.Closing.RareReturnIdealVacuumPhase
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! First-order comparison on the original registered two-kick word. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private wave_sub_ae from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

set_option autoImplicit false

private theorem vacuumPositive_preserves_derivative {H : Hilbert} {Ω a : H.E}
    {u : ℝ → H.E} (hΩ : ‖Ω‖ = 1) (hu₀ : u 0 = Ω) (ha : ⟪Ω,a⟫_ℂ = 0)
    (hu : HasDerivAt u a 0) :
    HasDerivAt (fun b => vacuumPositive Ω (u b)) a 0 := by
  let v (b : ℝ) := ⟪Ω,u b⟫_ℂ
  have hv₀ : v 0 = 1 := by
    change ⟪Ω,u 0⟫_ℂ = 1
    rw [hu₀, inner_self_eq_norm_sq_to_K, hΩ]
    norm_num
  have hv : HasDerivAt v 0 0 := by
    have h := ((innerSL ℂ Ω).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hu
    change HasDerivAt v ⟪Ω,a⟫_ℂ 0 at h
    rwa [ha] at h
  have hne : v 0 ≠ 0 := hv₀.trans_ne zero_ne_one.symm
  have hσ : DifferentiableAt ℝ (fun z : ℂ => (‖z‖ : ℂ) / z) (v 0) := by
    have hn : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) (v 0) :=
      (differentiableAt_id : DifferentiableAt ℝ (fun z : ℂ => z) (v 0)).norm ℂ hne
    have hc : DifferentiableAt ℝ (fun z : ℂ => (‖z‖ : ℂ)) (v 0) :=
      Complex.ofRealCLM.differentiableAt.comp (v 0) hn
    have h := hc.mul (differentiableAt_inv (𝕜 := ℝ) hne)
    change DifferentiableAt ℝ (fun z : ℂ => (‖z‖ : ℂ) * z⁻¹) (v 0) at h
    simpa only [div_eq_mul_inv] using h
  have hScalar : HasDerivAt (fun b => (‖v b‖ : ℂ) / v b) 0 0 := by
    have hd := hσ.hasFDerivAt.comp_hasDerivAt 0 hv
    rw [map_zero] at hd
    exact hd
  have hProd : HasDerivAt (fun b => ((‖v b‖ : ℂ) / v b) • u b) a 0 := by
    have h := hScalar.smul hu
    change HasDerivAt (fun b => ((‖v b‖ : ℂ) / v b) • u b)
      (((‖v 0‖ : ℂ) / v 0) • a + (0 : ℂ) • u 0) 0 at h
    simpa only [hv₀, norm_one, Complex.ofReal_one, div_one, zero_smul, one_smul, add_zero] using h
  apply hProd.congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.eventually_ne hne] with b hb
  simp only [vacuumPositive, ← show v b = ⟪Ω,u b⟫_ℂ from rfl, hb, ite_false]

private theorem vacuum_inner_of_empty_sector {H : Hilbert} (S : Sectors H)
    (h : ℝ) {a : H.E} (ha : S.wave 0 a =ᵐ[volume] 0) : ⟪S.vac,a⟫_ℂ = 0 := by
  have he := inner_empty (S.fock h) a S.vac (fun n => vacuum_positive (S.fock h) (n := n))
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at ha
  have hz : (S.fock h).wave 0 a 0 default = 0 := congrFun ha default
  have h' : ⟪a,S.vac⟫_ℂ = 0 := by simpa only [hz, map_zero, zero_mul] using he
  rw [← inner_conj_symm, h', map_zero]

private theorem quadratic_displacement_derivative {H : Hilbert} (S : Sectors H)
    {X : Amp} (hX : Amplitude X) {u : ℝ → H.E} {a : H.E} (hu₀ : u 0 = S.vac)
    (hu : HasDerivAt u a 0) :
    HasDerivAt (fun b : ℝ => (S.displacement (((b^2 : ℝ) : ℂ) • X)).symm (u b)) a 0 := by
  let W (b : ℝ) := S.displacement ((-b^2 : ℝ) • X)
  have hW₀ (v : H.E) : W 0 v = v := by simp [W, S.displacement_zero]
  have hb : HasDerivAt (fun b : ℝ => -b^2) 0 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).pow 2).neg
    change HasDerivAt (fun b : ℝ => -b^2) _ _ at h
    simpa using h
  have hW (v : H.E) : ContinuousAt (fun b => W b v) 0 :=
    (ordinary_continuous S hX v).continuousAt.comp hb.continuousAt
  obtain ⟨K, hK⟩ := stone_exists _ (ordinary_line S hX) (ordinary_continuous S hX)
  obtain ⟨y, hy, _⟩ := ordinary_vacuum_graph S hX hK
  have hVac : HasDerivAt (fun b => W b (u 0)) 0 0 := by
    rw [hu₀]
    have h := HasDerivAt.scomp_of_eq 0 ((hK.2 _ _).mpr hy) hb (by norm_num)
    change HasDerivAt (fun b => W b S.vac) ((0 : ℝ) • (Complex.I • y)) 0 at h
    rwa [zero_smul] at h
  have h := moving_action_derivative W hW hu hVac
  simp only [hW₀, zero_add] at h
  convert h using 1
  ext b
  rw [S.displacement_symm (amplitude_smul _ hX)]
  simp only [W, ← Complex.coe_smul, neg_smul]

variable {c : Constants} {x : Realized c}

/-- Removing a quadratic displacement in the lab energy coordinate and
fixing the positive vacuum phase leave the derivative of the exact physical
exit unchanged. The zero of the overlap derivative follows from the Stone
columns in occupations one and two and the vacuum-fixing identifications. -/
theorem rareReturn_centered_physical_positive_derivative {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) {X : Amp} (hX : Amplitude X) :
    let d := closingPulse c T z hz
    HasDerivAt (fun b : ℝ => vacuumPositive S.vac ((x.F.scaling L).symm
      ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm (x.energyMap (exitRun w d L b x.o)))))
      (rareReturn_exitDerivative w d L) 0 := by
  intro d
  let D := (x.F.scaling L).symm
  let U := x.J.trans x.energyMap
  let V := U.trans D
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum, hF]; rfl
  have hE : x.energyMap S.vac = S.vac := by
    have hP := (f.symmetries f.particle (by simp)).1
    have hR := (f.symmetries f.radial (by simp)).1
    rw [← ho, hAssigned.1, show x.o = x.F.o from x.Q.vacuum, LinearIsometryEquiv.trans_apply,
      f.particle.symm_apply_eq.mpr hP.symm, hR]
  have hD : D S.vac = S.vac := by
    apply (x.F.scaling L).injective
    change x.F.scaling L ((x.F.scaling L).symm S.vac) = _
    rw [LinearIsometryEquiv.apply_symm_apply, hF]
    exact (S.scaling_vac hL).symm
  have hU : U S.vac = S.vac := by
    change x.energyMap (x.J S.vac) = S.vac
    rw [← ho, fieldMap_preserves_vacuum hAssigned, ho, hE]
  have hV : V S.vac = S.vac := by
    change D (U S.vac) = S.vac
    rw [hU, hD]
  have hFree : translations x.F.charge c.hbar (-T, 0) S.vac = S.vac := by
    rw [hF]
    exact vacuum_character (S.fock c.hbar) (-T, 0)
  obtain ⟨a₁, a₂, q₁, q₂, _, ha₁, _, ha₂, _, hq₁, _, hq₂, hColumns⟩ :=
    rareReturn_exitDerivative_opening_columns hAssigned w A S B hx z hz T hL
  have hOrth : ⟪S.vac, rareReturn_exitDerivative w d L⟫_ℂ = 0 := by
    change rareReturn_exitDerivative w d L =
      x.F.free T (V (a₁ + _ • q₁)) + V (a₂ + _ • q₂) at hColumns
    have hMove (J : Unitary x.H x.H) (hJ : J S.vac = S.vac) (y : x.H.E) :
        ⟪S.vac, J y⟫_ℂ = ⟪S.vac, y⟫_ℂ := by
      conv_lhs => rw [← hJ, J.inner_map_map]
    rw [hColumns, ← translations_time x.F, inner_add_right, hMove _ hFree, hMove V hV, hMove V hV]
    simp only [inner_add_right, inner_smul_right,
      vacuum_inner_of_empty_sector S c.hbar (ha₁ 0 (by decide)),
      vacuum_inner_of_empty_sector S c.hbar (ha₂ 0 (by decide)),
      vacuum_inner_of_empty_sector S c.hbar (hq₁ 0 (by decide)),
      vacuum_inner_of_empty_sector S c.hbar (hq₂ 0 (by decide)), mul_zero, add_zero]
  let u (b : ℝ) := x.energyMap (exitRun w d L b x.o)
  have hu₀ : u 0 = S.vac := by
    have hg₁ := line_valid (dilate_valid hL hz.1) L
    have hg₂ := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid T hz.1))) L
    dsimp only [u, d]
    rw [closingPulse_exit_apply, mul_comm L (0 : ℝ)]
    have hWait : x.wait (L * T) x.o = x.o := x.D.S.stationary _
    rw [← smul_smul, fieldLine_zero w hg₂, ← smul_smul, fieldLine_zero w hg₁, hWait, ho, hE]
  obtain ⟨_, _, _, _, hDiff⟩ :=
    rareReturn_twoKick_derivative_of_assigned hAssigned w A S B hx z hz T hL
  have hRaw : HasDerivAt (fun b => D (u b)) (rareReturn_exitDerivative w d L) 0 := by
    change HasDerivAt (fun b => D (u b)) _ 0 at hDiff
    change HasDerivAt (fun b => D (u b)) (deriv (fun b => D (u b)) 0) 0
    rwa [hDiff.deriv]
  have hu : HasDerivAt u (D.symm (rareReturn_exitDerivative w d L)) 0 := by
    have h := Cutoffs.fixedDerivative (unitaryOp D.symm) hRaw
    change HasDerivAt (fun b => D.symm (D (u b)))
      (D.symm (rareReturn_exitDerivative w d L)) 0 at h
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h
  have hCentre := quadratic_displacement_derivative S hX hu₀ hu
  have h := Cutoffs.fixedDerivative (unitaryOp D) hCentre
  have hZero : D ((S.displacement ((((0 : ℝ)^2 : ℝ) : ℂ) • X)).symm (u 0)) = S.vac := by
    rw [hu₀]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero, zero_smul,
      S.displacement_symm zero_amplitude, neg_zero, S.displacement_zero] using hD
  change HasDerivAt (fun b : ℝ => D ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm (u b)))
    (D (D.symm (rareReturn_exitDerivative w d L))) 0 at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact vacuumPositive_preserves_derivative S.vac_norm hZero hOrth h

/-- On the exact registered history the positive-phase centered physical and
free exits differ to first order by the two installed-map defects. The
reference correction is the pure splitting-gap pair. The two installed
column prices add in each requested maximal comoving energy graph. -/
theorem rareReturn_centered_positive_gap_derivative {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (cut : RareGapCut) {L : ℝ} (hL : 0 < L) {j : ℝ} (hj : j ∈ Icc (0 : ℝ) 1) :
    let d := closingPulse c T z hz
    let t := L*T
    let g₁ := L • dilate L (amplitude c.hbar z)
    let g₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let q := freeFlight t g₁
    let τ := -1 / c.hbar
    let X := configuration ((A.form (shift q)).drift (-τ)) +
      freeFlight t (configuration ((A.form (shift g₁)).drift τ))
    let C (b : ℝ) := (S.displacement (((b^2 : ℝ) : ℂ) • X)).symm
    let V (b : ℝ) := vacuumPositive S.vac ((S.scaling L).symm
      (C b (A.W S B (-((b : ℂ) • q)) ((S.fock c.hbar).free t (A.W S B ((b : ℂ) • g₁) S.vac)))))
    let P (b : ℝ) := vacuumPositive S.vac ((x.F.scaling L).symm
      (C b (x.energyMap (exitRun w d L b x.o))))
    let Q₁ := (A.form (shift g₁)).quadraticPart
    let Q₂ := (A.form (shift g₂)).quadraticPart
    ∃ a a' G a₁ a₂ q₁ q₂ : x.H.E,
      (S.wave 2 a =ᵐ[volume] filteredRarePairSector c d (rareShearFilter x.θ.boundary.cut.cut L) 0) ∧
      (∀ n, n ≠ 2 → S.wave n a =ᵐ[volume] 0) ∧
      Graph (x.F.energy.power (j/2)) a a' ∧
      HasDerivAt V a 0 ∧
      (S.wave 2 G =ᵐ[volume] filteredRarePairSector c d 0 (rareGapFilter x.θ.boundary.cut.cut cut L)) ∧
      (∀ n, n ≠ 2 → S.wave n G =ᵐ[volume] 0) ∧
      (S.wave 1 a₁ =ᵐ[volume] rareSingleSector g₁) ∧ (∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0) ∧
      (S.wave 1 a₂ =ᵐ[volume] rareSingleSector g₂) ∧ (∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0) ∧
      Graph (Q₁.stoneSpectrum S B).operator S.vac q₁ ∧
      Graph (Q₂.stoneSpectrum S B).operator S.vac q₂ ∧
      let δ := rareReturn_twoKickMapDefect x L T a₁ a₂ +
        rareReturn_twoKickMapDefect x L T (((τ : ℂ) * Complex.I) • q₁) (((τ : ℂ) * Complex.I) • q₂)
      HasDerivAt (fun b => P b - V b) δ 0 ∧
      ∀ p M₁ M₂,
        RareReturnGapColumnEstimate x S d cut L T p M₁ a₁ a₂ →
        x.F.energy.graphBound p
          (rareReturn_twoKickMapDefect x L T (((τ : ℂ) * Complex.I) • q₁) (((τ : ℂ) * Complex.I) • q₂))
          (M₂/L) →
        x.F.energy.graphBound p (δ - G) ((M₁+M₂)/L) := by
  intro d t g₁ g₂ q τ X C V P Q₁ Q₂
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hX : Amplitude X := amplitude_add (config_valid _) (freeFlight_valid t (config_valid _))
  obtain ⟨a, a', _, _, _, _, _, _, ha, ha₀, hGraph, hV, _⟩ :=
    rareReturn_centered_free_positive_derivative A S B hx z hz hs T hL hj
  have hP : HasDerivAt P (rareReturn_exitDerivative w d L) 0 :=
    rareReturn_centered_physical_positive_derivative hAssigned w A S B hx z hz T hL hX
  obtain ⟨a₁, a₂, q₁, q₂, ha₁, ha₁₀, ha₂, ha₂₀, hq₁, _, hq₂, _, hExit⟩ :=
    rareReturn_exitDerivative_mapDefects hAssigned w A S B hx z hz T hL
  let σ := (τ : ℂ) * Complex.I
  let bare := (x.F.scaling L).symm (σ • (x.F.free t q₁ + q₂))
  obtain ⟨hBare, hBare₀⟩ := rareReturn_gapNonlinear_bare_closed A S B hx z hz hs T hL hq₁ hq₂
  have hBA : bare = a := by
    apply S.ext
    intro n
    by_cases hn : n = 2
    · subst n
      exact hBare.trans ha.symm
    · exact (hBare₀ n hn).trans (ha₀ n hn).symm
  let G := rareReturn_filteredPairColumn S d (closingPulse_closing c T z hz) cut L - a
  obtain ⟨hBoth, hBoth₀⟩ := rareReturn_filteredPairColumn_spec S d (closingPulse_closing c T z hz) cut L
  have hG : S.wave 2 G =ᵐ[volume] filteredRarePairSector c d 0 (rareGapFilter x.θ.boundary.cut.cut cut L) := by
    have h := (wave_sub_ae S 2 _ _).trans (hBoth.sub ha)
    change S.wave 2 G =ᵐ[volume] _ at h
    rw [filteredRarePairSector_split, add_sub_cancel_left] at h
    exact h
  have hG₀ (n : ℕ) (hn : n ≠ 2) : S.wave n G =ᵐ[volume] 0 := by
    simpa only [sub_self] using (wave_sub_ae S n _ _).trans ((hBoth₀ n hn).sub (ha₀ n hn))
  refine ⟨a, a', G, a₁, a₂, q₁, q₂, ha, ha₀, hF ▸ hGraph, hV, hG, hG₀,
    ha₁, ha₁₀, ha₂, ha₂₀, hq₁, hq₂, ?_⟩
  intro δ
  change rareReturn_exitDerivative w d L = bare + rareReturn_twoKickMapDefect x L T a₁ a₂ +
    rareReturn_twoKickMapDefect x L T (σ • q₁) (σ • q₂) at hExit
  have hRel : rareReturn_exitDerivative w d L - a = δ := by
    rw [hExit, hBA]
    dsimp only [δ, σ]
    abel
  refine ⟨hRel ▸ hP.sub hV, ?_⟩
  intro p M₁ M₂ hGap hQ
  have hZero : x.F.energy.graphBound p (bare - a) (0/L) := by
    rw [hBA, sub_self, zero_div]
    exact ⟨0, graphMem.mpr (Submodule.zero_mem _), by rw [norm_zero]⟩
  have h := rareReturn_filtered_pair_of_mapDefects S w d (closingPulse_closing c T z hz) cut
    L T p 0 M₁ M₂ hExit ha ha₀ hZero hGap hQ
  have hEq : δ - G =
      rareReturn_exitDerivative w d L - rareReturn_filteredPairColumn S d (closingPulse_closing c T z hz) cut L := by
    rw [← hRel]
    dsimp only [G]
    abel
  simpa only [hEq, zero_add] using h

end QG.Scalar.Fields
