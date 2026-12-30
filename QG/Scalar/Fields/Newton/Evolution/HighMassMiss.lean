import QG.Scalar.Fields.Newton.Activation.NewtonGramExterior
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabBand

/-! The sharp mass miss on the moving laboratory column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.RadialDelay QG.Spectral QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Canonical.CellRegion (scale Profiles)
open Scattering.RadialRegistration (base before)
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private toEnergy_toAmp normAmp_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private theorem high_mass_profile_zero {c : Constants} {a d w t : ℝ} (ha : 0 < a)
    (i : ℕ) (hw : w ≤ d/32)
    (hMiss : d ≤ 9/16 * (c.mass*a) * scale i ∨ 15/8 * (c.mass*a) * scale i ≤ d)
    (ht : t ∈ Icc (d-w) (d+w)) :
    movingOrderedWaitTaylorMassProfile c a (t / scale i) = 0 := by
  have hr : 0 < scale i := by unfold scale; positivity
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hma : 0 < (c.mass*a) * scale i := mul_pos (mul_pos hm ha) hr
  by_contra h
  obtain ⟨hlo,hhi⟩ := movingOrderedWaitTaylorMassProfile_support c ha h
  change 5/8*(c.mass*a) < t / scale i at hlo
  change t / scale i < 7/4*(c.mass*a) at hhi
  have hlo' := (lt_div_iff₀ hr).mp hlo
  have hhi' := (div_lt_iff₀ hr).mp hhi
  rcases hMiss with hLow | hHigh
  · linarith only [ht.2, hw, hLow, hlo', hma]
  · linarith only [ht.1, hw, hHigh, hhi', hma]

private theorem high_mass_gate_zero_cut {c : Constants} (x : Realized c)
    {a σ : ℝ} (ha : 0 < a) (i : ℕ) :
    movingOrderedWaitMassGate x i σ (cut := fun _ => 0) measurable_const
        (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile =
      x.F.energy.bounded (fun t => (movingOrderedWaitTaylorMassProfile c a (t/scale i) : ℂ)) := by
  let cut : Space3 → ℝ := fun _ => 0
  have hc : Measurable cut := measurable_const
  have hP : movingOrderedWaitAbsentUpper x hc = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change movingOrderedWaitAbsentUpper x hc v = v
    apply wave_extensionality x.F
    intro n
    let W := sharpAdditiveObservable (movingUpperEnergyWeight c.hbar cut)
      (movingUpperEnergyWeight_measurable c.hbar hc)
    filter_upwards [W.spectral_event (fockCoordinates x.F) ({0} : Set ℝ)
      (measurableSet_singleton 0) n v] with k hk
    change x.F.wave n (movingOrderedWaitAbsentUpper x hc v) k =
      (if (∑ j, movingUpperEnergyWeight c.hbar cut (k j)) ∈ ({0} : Set ℝ)
        then x.F.wave n v k else 0) at hk
    simpa [movingUpperEnergyWeight, cut] using hk
  simpa only [hP, mul_one] using
    movingOrderedWaitTaylorMassGate_absentUpper x i (σ := σ) ha hc

private theorem high_mass_symbol_borel (c : Constants) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    IsBoundedBorel (fun t => (movingOrderedWaitTaylorMassProfile c a (t/scale i) : ℂ)) := by
  refine ⟨((movingOrderedWaitTaylorMassProfile_measurable c a).comp
    (measurable_id.div_const _)).complex_ofReal, 2/a, fun t => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact movingOrderedWaitTaylorMassProfile_bound c ha _

private theorem high_mass_width :
    ∀ᶠ l : ℝ in atTop, ∀ d : ℝ, l^(99/100:ℝ)/4 ≤ d → l^(9/10:ℝ) ≤ d/32 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 9/100 by norm_num)).eventually_ge_atTop 128]
    with l hl hLarge d hd
  have hl₀ := zero_lt_one.trans_le hl
  have h := mul_le_mul_of_nonneg_left hLarge (Real.rpow_nonneg hl₀.le (9/10))
  rw [← Real.rpow_add hl₀, show (9/10:ℝ)+9/100 = 99/100 by norm_num] at h
  linarith only [h, hd]

/-- Both placements of the actual strong exterior are negligible on the
laboratory column outside the enlarged sharp mass collar. -/
theorem high_mass_miss {c : Constants} {M : UpperMesh}
    (design : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let d := L n * xNorm 0 (y n)^2
      (L n)^(99/100:ℝ)/4 ≤ d →
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∀ (i : ℕ) {ζ : ℝ → ℝ} (hζ : Measurable ζ),
        (d ≤ 9/16 * (c.mass*a) * scale i ∨ 15/8 * (c.mass*a) * scale i ≤ d) →
        let G : Op completedHilbert := movingOrderedWait_strongGuard (QG.Scalar.Laboratory.faceFockSectors (base c).F)
          design F a start i ζ hζ
        let A : Op completedHilbert := movingOrderedWaitMassGate (base c) i (c.mass*a/16)
          (cut := fun _ => 0) measurable_const (movingOrderedWaitTaylorMassProfile c a)
          movingOrderedWaitHardCapProfile
        ‖(A*G) u‖ ≤ (L n^k)⁻¹ * D n ∧ ‖(G*A) u‖ ≤ (L n^k)⁻¹ * D n := by
  let p : ℕ := k+1
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < c.mass*a/16 := by positivity
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (2/a),
    hL.eventually high_mass_width, orbit_lab_band hL hy h hp]
    with n hl hLarge hWidth hBand
  intro d hd u i ζ hζ hMiss G A
  change completedHilbert.E at u
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨z, hz, _, hzI⟩ := hBand
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := Icc (d-(L n)^(9/10:ℝ)) (d+(L n)^(9/10:ℝ))
  let f (t : ℝ) : ℂ := (movingOrderedWaitTaylorMassProfile c a (t / scale i) : ℂ)
  have hf : IsBoundedBorel f := high_mass_symbol_borel c ha i
  have hA : A = E.bounded f := high_mass_gate_zero_cut (base c) ha i
  have hProd : f * ind I = 0 := by
    funext t
    by_cases ht : t ∈ I
    · have ht' := high_mass_profile_zero ha i (hWidth d hd) hMiss ht
      simp [f, ht']
    · simp [ind, ht]
  have hz0 : A z = 0 := by
    change E.P I z = z at hzI
    have hI : MeasurableSet I := measurableSet_Icc
    calc
      A z = E.bounded f (E.bounded (ind I) z) := by rw [hA, boundedInd E hI, hzI]
      _ = E.bounded (0 : ℝ → ℂ) z := by rw [boundedMul E hf (indBB hI) z, hProd]
      _ = 0 := by
        apply norm_eq_zero.mp
        have h0 : IsBoundedBorel (0 : ℝ → ℂ) := ⟨measurable_const, 0, by simp⟩
        exact le_antisymm ((E.bounded (0 : ℝ → ℂ)).le_of_opNorm_le
          (boundedNorm E h0 le_rfl (by simp)) z |>.trans_eq (zero_mul _)) (norm_nonneg _)
  have hComm : Commute G A := by
    rw [hA, ← QG.Scalar.Integration.orderedShell_sectorEnergy_bounded (base c).F hf]
    exact movingOrderedWait_strongGuard_commutes _ design F a start i ζ hζ hf
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm _ design F a start i ζ hζ
  have hAN : ‖A‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec (base c) i ha hσ le_rfl
    (measurable_const : Measurable (fun _ : Space3 => (0:ℝ)))).2.1
  rw [Real.rpow_neg hl₀.le, Real.rpow_natCast] at hz
  have hAu : ‖A u‖ ≤ (L n^k)⁻¹ * D n := calc
    _ = ‖A (u-z)‖ := by rw [map_sub, hz0, sub_zero]
    _ ≤ (2/a) * ‖u-z‖ := A.le_of_opNorm_le hAN _
    _ ≤ (L n) * ((L n^p)⁻¹ * D n) := mul_le_mul hLarge hz (norm_nonneg _) hl₀.le
    _ = _ := by dsimp only [p]; rw [pow_succ]; field_simp
  have hRight : ‖(G*A) u‖ ≤ (L n^k)⁻¹ * D n := by
    change ‖G (A u)‖ ≤ _
    exact ((G.le_of_opNorm_le hG (A u)).trans_eq (one_mul _)).trans hAu
  exact ⟨hComm.eq ▸ hRight, hRight⟩

/-- The installed row has the same negligible cost on the moving near
shell. The extra inverse power pays the physical dyadic prefactor. -/
theorem high_mass_miss_rows {c : Constants} {χ : Comparison completedHilbert} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b ℓ : ℕ → ℝ} (design : Design c M)
    {A : Canonical.CellRegion.Data (before c χ) design.windows a m} (P : EinsteinStages A b ℓ C₀)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let d := L n * xNorm 0 (y n)^2
      (L n)^(99/100:ℝ)/4 ≤ d →
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∀ i : ℕ, c.mass*a*scale i ≤ 4*d →
        (d ≤ 9/16 * (c.mass*a) * scale i ∨ 15/8 * (c.mass*a) * scale i ≤ d) →
        ‖P.rows design i u‖ ≤ (L n^k)⁻¹ * D n := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hma := mul_pos hm ha
  have hσ : 0 < c.mass*a/16 := by positivity
  obtain ⟨M₀, hM, hB⟩ := hy.bounded
  let C := (4/(c.mass*a) * (M₀ 0)^2)*(2/a*(c.mass/4800*a^3))
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop C, h.1, hB,
    high_mass_miss design A.profiles ha A.carrierStart hL hy h (k+2)]
    with n hl hLarge hv hBound hExt
  intro d hd u i hNear hMiss
  change completedHilbert.E at u
  have hD : 0 ≤ D n := (norm_nonneg _).trans hv.2.2
  by_cases hi : m ≤ i
  · let ζ := trialOrderedExteriorTaper design.windows i
    have hζ := trialOrderedExteriorTaper_measurable design.windows i
    let G : Op completedHilbert := movingOrderedWait_strongGuard (QG.Scalar.Laboratory.faceFockSectors (base c).F)
      design A.profiles a A.carrierStart i ζ hζ
    let B : Op completedHilbert := movingOrderedWaitMassGate (base c) i (c.mass*a/16)
      (cut := fun _ => 0) measurable_const (movingOrderedWaitTaylorMassProfile c a)
      movingOrderedWaitHardCapProfile
    let T : Op completedHilbert := newtonGramMiddle design P i
    have hBG : ‖B*G‖ ≤ 2/a :=
      (norm_mul_le B G).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (movingOrderedWait_strongGuard_norm _ design A.profiles a A.carrierStart i ζ hζ)).trans
        (movingOrderedWaitTaylorMassGate_spec (base c) i ha hσ le_rfl
          (measurable_const : Measurable (fun _ : Space3 => (0:ℝ)))).2.1)
    have hMid : ‖T‖ ≤ c.mass/4800*a^3 :=
      (trialOrderedGramDyadic_spec (before c χ) design A b ℓ (trialOrderedEinsteinTerms c)
        P.start P.lower P.upper P.widths P.words P.onset i hi).2.2.2.1
    have hRow : P.rows design i = scale i • ((B*G)*T*(B*G)) := by
      rw [EinsteinStages.rows, ite_eq_left hi, newton_gram_exterior A i hζ (c.mass*a/16)]
      rfl
    have hColumn : ‖(B*G) u‖ ≤ (L n^(k+2))⁻¹ * D n := (hExt hd i hζ hMiss).1
    have hCentre : d ≤ L n * (M₀ 0)^2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) (hM 0)).mpr (hBound 0))
        (zero_le_one.trans hl)
    have hScale : scale i ≤ (4/(c.mass*a) * (M₀ 0)^2)*L n := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hma]
      linarith only [hNear, hCentre]
    have hr : 0 < scale i := by unfold scale; positivity
    have hl₀ := zero_lt_one.trans_le hl
    rw [hRow]
    change ‖(scale i • ((B*G)*T*(B*G)) : Op completedHilbert) u‖ ≤ _
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change scale i * ‖((B*G)*T) ((B*G) u)‖ ≤ _
    calc
      _ ≤ scale i * ((2/a*(c.mass/4800*a^3)) * ‖(B*G) u‖) :=
        mul_le_mul_of_nonneg_left (((B*G)*T).le_of_opNorm_le
          ((norm_mul_le _ _).trans (mul_le_mul hBG hMid (norm_nonneg _) (by positivity))) _) hr.le
      _ ≤ ((4/(c.mass*a) * (M₀ 0)^2)*L n) * ((2/a*(c.mass/4800*a^3)) * ((L n^(k+2))⁻¹ * D n)) :=
        mul_le_mul hScale (mul_le_mul_of_nonneg_left hColumn (by positivity)) (by positivity)
          (by positivity)
      _ = (C*(L n))*((L n^(k+2))⁻¹ * D n) := by dsimp only [C]; ring
      _ ≤ (L n*L n)*((L n^(k+2))⁻¹ * D n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge hl₀.le) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  · rw [EinsteinStages.rows, ite_eq_right hi]
    change ‖(0 : Op completedHilbert) u‖ ≤ _
    rw [zero_apply, norm_zero]
    positivity

/-- The signed scalar is exactly zero off the enlarged mass collar, on
the label of the laboratory displacement. -/
theorem high_mass_miss_value {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (design : Design c M)
    {A : Canonical.CellRegion.Data x design.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (L : ℝ) (hL : 0 ≤ L) (y : Amp) (i : ℕ)
    (hMiss : L*xNorm 0 y^2 ≤ 9/16 * (c.mass*a) * scale i ∨
      15/8 * (c.mass*a) * scale i ≤ L*xNorm 0 y^2) :
    QG.Scalar.Laboratory.newtonSignedValue design P (toAmp c y) L i = 0 := by
  let d := L * xNorm 0 y ^ 2
  have hd : 0 ≤ d/32 := by dsimp only [d]; positivity
  have hZero := high_mass_profile_zero A.a_pos i (w := 0) hd hMiss
    (t := d) (by simp)
  have hEnergy : normAmp (toEnergy c (toAmp c y)) = xNorm 0 y :=
    (normAmp_ae (toEnergy_toAmp c y)).trans (xNorm_zero_eq_normAmp y).symm
  have hGram : newtonGramValue design A (toAmp c y) L i = 0 := by
    rw [newtonGramValue, hEnergy, div_mul_eq_mul_div]
    change movingOrderedWaitTaylorMassProfile c a (d/scale i) * _ = 0
    rw [hZero, zero_mul]
  unfold QG.Scalar.Laboratory.newtonSignedValue newtonDyadValue
  split
  · rw [newtonGramTerm, hGram]
    simp
  · rfl

end QG.Scalar.Fields
