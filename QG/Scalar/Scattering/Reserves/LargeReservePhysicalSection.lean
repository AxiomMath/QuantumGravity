import QG.Scalar.Scattering.Reserves.LargeReserveFittedClass
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
import QG.Scalar.Fields.Occupation.FockSector

/-! Finite-momentum sections of the fixed-momentum reserve are genuine
large-count Fock vectors in the same Cartesian chart. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open CellFrame (atSpatial)
open CellReserve RadialDelay CellProfiles LogMass UpperClock
open private trialSpatialChart_quasi trialNormalization trialSectors from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private trialJacobian_pos from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private freeTotal_atSpatial from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private cartesian_transportedProfile_mul from QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReturn
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

open private reserveHalfCartesianRealColumn_at reserveHalfCartesianColumn_screen
  from QG.Scalar.Scattering.Reserves.LargeReserveCartesianSymmetry
open private reserveOccupationShell reserveOccupationSpin
  from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns
open private reserveShellCongr from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity
open private restShape_perm transport_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

local notation "legs[" m "]" => 2 + (m + 1)
local notation "count[" m "]" => (2 + (m + 1)) + 1

variable {c : Constants} {M : UpperMesh} (x : Realized c) (C : Blocks M) (ϑ : LogMass.Cutoff)
  (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)

private theorem reserveBose_relabel {a b : ℕ} (h : a = b) (w : Shell b → Spins b → ℂ)
    (hw : ∀ q i (σ : Equiv.Perm (Fin b)), w (q ∘ σ) (i ∘ σ) = w q i)
    (q : Shell a) (i : Spins a) (σ : Equiv.Perm (Fin a)) :
    w (reserveShellCongr h (q ∘ σ)) (Equiv.cast (congrArg Spins h) (i ∘ σ)) =
      w (reserveShellCongr h q) (Equiv.cast (congrArg Spins h) i) := by
  subst b
  exact hw q i σ

private theorem reserveHalfOccupationColumn_perm (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (P : Space3) (hE : eligible c M j P) (q : Shell count[m]) (i : Spins count[m])
    (σ : Equiv.Perm (Fin count[m])) :
    reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P (q ∘ σ) (i ∘ σ) =
      reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q i :=
  reserveBose_relabel (by omega : count[m] = m+4)
    (fun q => (reserveHalfAxialColumn (c := c) C ϑ j m right s odd k P q).ofLp)
    (reserveHalfAxialColumn_properties (c := c) C ϑ j m hfloor right s odd k P hE).2.2.1 q i σ

private theorem reserveHalfCartesianColumn_perm (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (q : Shell count[m]) (i : Spins count[m]) (σ : Equiv.Perm (Fin count[m])) :
    cartesian c (transportedProfile (largeProfile c M ϑ j m)
      (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k)) (q ∘ σ) (i ∘ σ) =
    cartesian c (transportedProfile (largeProfile c M ϑ j m)
      (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k)) q i := by
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  let z : Shell count[m] := c.hbar • q
  have hj : jac c (z ∘ σ) = jac c z := by
    unfold jac
    exact Equiv.prod_comp σ (fun l => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖z l‖ / c.hbar^3))
  change transportedProfile p u (z ∘ σ) (i ∘ σ) / jac c (z ∘ σ) =
    transportedProfile p u z i / jac c z
  rw [hj]
  simp only [transportedProfile, massShell_perm, total_perm, restShape_perm, transport_perm]
  split_ifs with hz
  · by_cases hE : eligible c M j (total z).2
    · have he := funext (fun a => reserveHalfOccupationColumn_perm (c := c) C ϑ j m right s odd k hfloor
        (total z).2 hE (restShape z) a σ)
      change (fun a => u (total z).2 (restShape z ∘ σ) (a ∘ σ)) = u (total z).2 (restShape z) at he
      erw [he]
    · have ha : p.value (total z).2 (logCoordinate ϑ (total z)) = 0 :=
        congrFun (p.absent _ hE) (logCoordinate ϑ (total z))
      rw [ha, Complex.ofReal_zero, zero_mul, zero_mul]
  · rfl

private def cutLargeReserveWave (B : Set Space3) : Sector count[m] := fun q =>
  if (total (c.hbar • q)).2 ∈ B then
    fun σ => Complex.I ^ s * cartesian c (transportedProfile (largeProfile c M ϑ j m)
      (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k)) q σ
  else 0

private theorem trialNormalization_eq_sqrt (c : Constants) :
    trialNormalization c = Real.sqrt ((c.hbar ^ 3)⁻¹) := by
  rw [Real.sqrt_eq_rpow, trialNormalization]

private theorem cutLargeReserveWave_atSpatial (B : Set Space3) (P : Space3) (q : Shell legs[m])
    (σ : Spins count[m]) :
    (trialNormalization c : ℂ) * cutLargeReserveWave (c := c) C ϑ j m right s odd k B (atSpatial c P q) σ =
      if P ∈ B then reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q σ else 0 := by
  unfold cutLargeReserveWave
  rw [total_atSpatial]
  split_ifs with hp
  · rw [trialNormalization_eq_sqrt, reserveHalfCartesianRealColumn_at]
    ring
  · simp

set_option maxHeartbeats 650000 in
private theorem cutLargeReserveWave_valid (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) {B : Set Space3} (hB : MeasurableSet B)
    (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    SymmetricSector (cutLargeReserveWave (c := c) C ϑ j m right s odd k B) := by
  let w := cutLargeReserveWave (c := c) C ϑ j m right s odd k B
  refine ⟨fun σ => ?_, fun τ => ae_of_all _ (fun q σ => ?_), ae_of_all _ (fun q => ?_)⟩
  · let f : (Space3 × Shell legs[m]) → ℂ :=
      fun z => if z.1 ∈ B then reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k z.1 legs[m] z.2 σ else 0
    have hf : Measurable f := by
      change Measurable ((Prod.fst ⁻¹' B).indicator (fun z : Space3 × Shell legs[m] =>
        reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k z.1 legs[m] z.2 σ))
      exact (measurable_reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k legs[m] σ).indicator (measurable_fst hB)
    have hNorm : ∀ᵐ P : Space3 ∂volume,
        (∫⁻ q : Shell legs[m], ‖f (P,q)‖ₑ ^ 2) ≤ B.indicator 1 P := by
      filter_upwards [ae_largeReserveInternalColumn_wave (c := c) C ϑ j m hfloor right s odd,
        ae_largeReserveInternalColumn_orthonormal (c := c) C ϑ j m hfloor] with P hW hO
      by_cases hp : P ∈ B
      · let u := largeReserveInternalColumn (c := c) C ϑ j m right s odd k P
        have hEq : ∀ᵐ q : Shell legs[m] ∂volume, f (P,q) = u legs[m] σ q := by
          filter_upwards [hW (hEligible hp) k] with q hq
          exact (ite_eq_left hp).trans (hq σ).symm
        have hu : ‖u‖ = 1 := ((hO (hEligible hp)).1 right s odd).norm_eq_one k
        have hle : ‖u legs[m] σ‖ ≤ 1 := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u legs[m]) σ).trans
          ((lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u legs[m]).trans_eq hu)
        rw [lintegral_congr_ae (hEq.mono fun _ hq => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hq),
          ← enorm_Lp_sq, indicator_of_mem hp]
        rw [← ofReal_norm]
        exact (pow_le_pow_left₀ (zero_le (a := ENNReal.ofReal ‖u legs[m] σ‖)) (ENNReal.ofReal_le_one.mpr hle) 2).trans_eq (one_pow 2)
      · simp [f, hp]
    have hInt : (∫⁻ z, ‖f z‖ₑ ^ 2 ∂(volume : Measure Space3).prod (volume : Measure (Shell legs[m]))) < ⊤ := by
      rw [lintegral_prod _ (hf.enorm.pow_const _).aemeasurable]
      exact ((lintegral_mono_ae hNorm).trans_eq (lintegral_indicator_one hB)).trans_lt hFin
    have hUncut (q : Shell count[m]) : f ((trialSpatialChart c legs[m]).symm q) = (trialNormalization c : ℂ) * w q σ := by
      let z := (trialSpatialChart c legs[m]).symm q
      have h := (cutLargeReserveWave_atSpatial (c := c) C ϑ j m right s odd k B z.1 z.2 σ).symm
      change f z = (trialNormalization c : ℂ) * w (trialSpatialChart c legs[m] z) σ at h
      rw [(trialSpatialChart c legs[m]).apply_symm_apply q] at h
      exact h
    have hmeas : Measurable (fun q : Shell count[m] => (trialNormalization c : ℂ) * w q σ) := by
      simpa only [← hUncut, Function.comp_def] using hf.comp (trialSpatialChart c legs[m]).symm.measurable
    have hscaled : MemLp (fun q : Shell count[m] => (trialNormalization c : ℂ) * w q σ) 2 volume := by
      apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
      refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      simp only [Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [← (trialSpatialChart_measurePreserving c legs[m]).lintegral_comp (hmeas.enorm.pow_const _),
        trialSpatialMeasure, Measure.prod_smul_left, lintegral_smul_measure]
      have he (z : Space3 × Shell legs[m]) : (trialNormalization c : ℂ) * w (trialSpatialChart c legs[m] z) σ = f z :=
        cutLargeReserveWave_atSpatial (c := c) C ϑ j m right s odd k B z.1 z.2 σ
      have hEq : (∫⁻ z, ‖(trialNormalization c : ℂ) * w (trialSpatialChart c legs[m] z) σ‖ₑ ^ 2
          ∂(volume : Measure Space3).prod (volume : Measure (Shell legs[m]))) =
          ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(volume : Measure Space3).prod (volume : Measure (Shell legs[m])) :=
        lintegral_congr fun z => congrArg (fun b : ℂ => ‖b‖ₑ ^ 2) (he z)
      change ENNReal.ofReal ((c.hbar ^ 3)⁻¹) * (∫⁻ z,
        ‖(trialNormalization c : ℂ) * w (trialSpatialChart c legs[m] z) σ‖ₑ ^ 2
          ∂(volume : Measure Space3).prod (volume : Measure (Shell legs[m]))) < ⊤
      rw [hEq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hInt
    have hγ : (trialNormalization c : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (trialJacobian_pos c) _).ne'
    convert hscaled.const_smul (trialNormalization c : ℂ)⁻¹ using 1
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
    rfl
  · have hsum : total (c.hbar • (q ∘ τ)) = total (c.hbar • q) := by
      change total ((c.hbar • q) ∘ τ) = total (c.hbar • q)
      exact total_perm _ _
    unfold cutLargeReserveWave
    rw [hsum]
    split_ifs
    · exact congrArg (Complex.I ^ s * ·) (reserveHalfCartesianColumn_perm (c := c) C ϑ j m right s odd k hfloor q σ τ)
    · rfl
  · unfold cutLargeReserveWave
    split_ifs
    · intro σ l
      exact (spinScreened_const_mul (Complex.I ^ s) (reserveHalfCartesianColumn_screen (c := c) C ϑ j m right s odd k q)) l σ
    · exact fun _ l => Boson.screen_zero (q l)

set_option maxHeartbeats 650000 in
/-- Localize one of the actual reserve columns to a finite-measure set of
eligible physical momenta and realize it as a genuine Fock section. -/
theorem exists_largeReservePhysicalSection (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) {B : Set Space3} (hB : MeasurableSet B)
    (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    ∃ v : trialPositive x,
      (x.F.wave count[m] (v : x.H.E) =ᵐ[volume] cutLargeReserveWave (c := c) C ϑ j m right s odd k B) ∧
      (∀ n ≠ count[m], x.F.wave n (v : x.H.E) =ᵐ[volume] 0) ∧
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
        B.indicator (largeReserveInternalColumn (c := c) C ϑ j m right s odd k) P := by
  obtain ⟨u, hu, hzero⟩ := Fields.single_sector (trialSectors x)
    (cutLargeReserveWave_valid (c := c) C ϑ j m right s odd k hfloor hB hEligible hFin)
  have hU (n : ℕ) (hn : n ≠ count[m]) : x.F.wave n u =ᵐ[volume] 0 := hzero n hn
  have hVac : x.F.number.P {(0 : ℝ)} u = 0 := by
    apply wave_extensionality x.F
    intro n
    have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
      simpa only [zero_smul, trialSectors] using (trialSectors x).wave_smul n 0 (0 : x.H.E)
    by_cases hn : n = 0
    · subst n
      filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) 0 u, hU 0 (by omega), hzero]
        with q hq hz hzeroq
      rw [hq, hz, hzeroq]
      simp
    · filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) n u, hzero] with q hq hzeroq
      rw [hq, hzeroq]
      simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn]
  let v : trialPositive x := ⟨u, hVac⟩
  refine ⟨v, hu, hU, ?_⟩
  have hBun (n : ℕ) (σ : Spins (n+1)) := trialPositiveBundle_ae x v n σ
  have hLow (n : ℕ) (hn : n ≠ legs[m]) : ∀ᵐ P : Space3 ∂volume,
      ∀ᵐ q : Shell n ∂volume, x.F.wave (n+1) u (atSpatial c P q) = 0 :=
    Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae (hU (n+1) (by omega)))
  have hHigh : ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell legs[m] ∂volume,
      x.F.wave count[m] u (atSpatial c P q) = cutLargeReserveWave (c := c) C ϑ j m right s odd k B (atSpatial c P q) :=
    Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c legs[m]).ae hu)
  have hLowAll (n : ℕ) : ∀ᵐ P : Space3 ∂volume, n ≠ legs[m] →
      ∀ᵐ q : Shell n ∂volume, x.F.wave (n+1) u (atSpatial c P q) = 0 := by
    by_cases hn : n = legs[m]
    · simp [hn]
    · exact (hLow n hn).mono (fun _ h _ => h)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hBun n)),
    ae_all_iff.mpr hLowAll, hHigh,
    ae_largeReserveInternalColumn_wave (c := c) C ϑ j m hfloor right s odd] with P h₁ h₂ h₃ h₄
  by_cases hP : P ∈ B
  · rw [indicator_of_mem hP]
    apply lp.ext
    funext n
    apply lp.ext
    funext σ
    apply Lp.ext
    by_cases hn : n = legs[m]
    · subst n
      filter_upwards [h₁ legs[m] σ, h₃, h₄ (hEligible hP) k] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, cutLargeReserveWave_atSpatial (c := c) C ϑ j m right s odd k B,
        ite_eq_left hP, hq σ]
    · rw [largeReserveInternalColumn, lp.single_apply_ne _ _ _ hn]
      filter_upwards [h₁ n σ, h₂ n hn, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, Pi.zero_apply, mul_zero]
      exact hq.symm
  · rw [indicator_of_notMem hP]
    apply lp.ext
    funext n
    apply lp.ext
    funext σ
    apply Lp.ext
    by_cases hn : n = legs[m]
    · subst n
      filter_upwards [h₁ legs[m] σ, h₃, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, cutLargeReserveWave_atSpatial (c := c) C ϑ j m right s odd k B,
        ite_eq_right hP]
      exact hq.symm
    · filter_upwards [h₁ n σ, h₂ n hn, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, Pi.zero_apply, mul_zero]
      exact hq.symm

private theorem cutLargeReserveWave_support (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (hj : C.active j) (hm : (C.d j)^8 < (m : ℝ)) (B : Set Space3)
    (q : Shell count[m]) (hn : cutLargeReserveWave (c := c) C ϑ j m right s odd k B q ≠ 0) :
    freeReserve c C q ∧ energy c q ∈ M.cell j := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Spins count[m], cutLargeReserveWave (c := c) C ϑ j m right s odd k B q σ ≠ 0 := by
    by_contra h
    apply hn
    funext σ
    exact not_ne_iff.mp fun hσ => h ⟨σ, hσ⟩
  let z := (trialSpatialChart c legs[m]).symm q
  have hz : atSpatial c z.1 z.2 = q := (trialSpatialChart c legs[m]).apply_symm_apply q
  have hγ : (trialNormalization c : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (trialJacobian_pos c) _).ne'
  have hw := cutLargeReserveWave_atSpatial (c := c) C ϑ j m right s odd k B z.1 z.2 σ
  rw [hz] at hw
  have hB : z.1 ∈ B := by
    by_contra hb
    rw [ite_eq_right hb] at hw
    exact (mul_ne_zero hγ hσ) hw
  rw [ite_eq_left hB] at hw
  have hcol : reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k z.1 legs[m] z.2 σ ≠ 0 :=
    hw ▸ mul_ne_zero hγ hσ
  rw [← hz]
  refine ⟨reserveHalfCartesianRealColumn_freeReserve C ϑ j m hfloor hj hm right s odd k z.1 z.2 σ hcol, ?_⟩
  by_contra h
  apply hcol
  have hz0 := reserveHalfCartesianColumn_cellSupport (c := c) C ϑ j m right s odd k z.1 z.2 h
  simp only [reserveHalfCartesianRealColumn, hz0, Pi.zero_apply, mul_zero]

/-- The finite-momentum section has exact free-reserve and fine-cell
support in its occupied sector and vanishes in every other sector. -/
theorem exists_supportedLargeReservePhysicalSection (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (hj : C.active j) (hm : (C.d j)^8 < (m : ℝ)) {B : Set Space3}
    (hB : MeasurableSet B) (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    ∃ v : trialPositive x,
      (∀ n, ∀ᵐ q : Shell n ∂volume, x.F.wave n (v : x.H.E) q ≠ 0 →
        freeReserve c C q ∧ energy c q ∈ M.cell j) ∧
      (∀ n ≠ count[m], x.F.wave n (v : x.H.E) =ᵐ[volume] 0) ∧
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
        B.indicator (largeReserveInternalColumn (c := c) C ϑ j m right s odd k) P := by
  obtain ⟨v, hw, hzero, hv⟩ := exists_largeReservePhysicalSection x C ϑ j m right s odd k
    hfloor hB hEligible hFin
  refine ⟨v, ?_, hzero, hv⟩
  intro n
  by_cases hn : n = count[m]
  · subst n
    filter_upwards [hw] with q hq hne
    exact cutLargeReserveWave_support (c := c) C ϑ j m right s odd k hfloor hj hm B q (hq ▸ hne)
  · filter_upwards [hzero n hn] with q hq hne
    exact (hne hq).elim

end QG.Scalar.Scattering
