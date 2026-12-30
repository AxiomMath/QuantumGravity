import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInput
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayInitialCount
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayLegCut
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayPlacement
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVacuum

/-! Soft replacements for both placements of the initial Newton colour column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private narrowSquare_borel narrowSquare_norm_le_projection wideSupport_measurable
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
open private ray_blocks from QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVacuum
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem newton_meeting_placement_of_soft (c : Constants) (s : Schedule) (j k : ℕ)
    {e d L : ℝ} {n : ℕ} (hn : n ≤ ⌈L^4⌉₊)
    (hSub : newtonColourBand e 1 ⊆ newtonColourBand d 3) {u z : completedHilbert.E}
    (hCount : let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
      ‖u - Q u‖ ≤ (L^7)⁻¹)
    (hErr : ‖u - z‖ ≤ (L^7)⁻¹) (hVac : newtonLocalVacuum k z = z) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let w := E.P (newtonColourBand e 1) ((base c).F.number.P (Iic (⌈L^4⌉₊ : ℝ)) u)
    let N := E.bounded (fun t => narrow c s j t * narrow c s j t)
    ∀ x, x = w ∨ x = N w →
      finiteCount (base c) ⌈L^4⌉₊ x ∧
        ∃ y, ‖x - y‖ ≤ 8 * (L^7)⁻¹ ∧ finiteCount (base c) n y ∧
          E.P (newtonColourBand d 3) y = y ∧ newtonLocalVacuum k y = y := by
  intro E w N
  let M : Spectrum completedHilbert := (base c).F.number
  let Q (m : ℕ) := M.P (Iic (m : ℝ))
  let P := E.P (newtonColourBand e 1)
  let P' := E.P (newtonColourBand d 3)
  let m := ⌈L^4⌉₊
  let y := P (Q n z)
  let V := newtonLocalVacuum k
  let A := relativeEntry_countBandNumber {p : Space3 | ‖p‖ ∈ Ioi (6 / (2 : ℝ)^(k*k))}
    (measurableSet_Ioi.preimage continuous_norm.measurable)
  have hBand : MeasurableSet (newtonColourBand e 1) := measurableSet_Icc
  have hBand' : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hQCount (a : ℕ) (v : completedHilbert.E) : finiteCount (base c) a (Q a v) :=
    outer_projection_of_subset M measurableSet_Iic measurableSet_Iic Subset.rfl v
  have hwCount : finiteCount (base c) m w :=
    outer_energy_project_finiteCount (x := base c) hBand (hQCount m u)
  have hyCount : finiteCount (base c) n y :=
    outer_energy_project_finiteCount (x := base c) hBand (hQCount n z)
  have hyBand : P' y = y := outer_projection_of_subset E hBand hBand' hSub (Q n z)
  have hVacComm {g : ℝ → ℂ} (hg : IsBoundedBorel g) (v : completedHilbert.E) :
      V (E.bounded g v) = E.bounded g (V v) := by
    change (A.spectral completedSectors).P (Iio 1) (E.bounded g v) =
      E.bounded g ((A.spectral completedSectors).P (Iio 1) v)
    rw [← boundedInd _ measurableSet_Iio]
    exact wickVertexDyadic_energyShell_commute completedSectors c.hbar A
      (indBB measurableSet_Iio) hg v
  have hVacCount : Commute V (Q n) :=
    shell_commute completedSectors A ShellObservable.number measurableSet_Iio measurableSet_Iic
  have hyVac : V y = y := by
    change V (E.P (newtonColourBand e 1) (Q n z)) = E.P (newtonColourBand e 1) (Q n z)
    have hCountComm : V (Q n z) = Q n (V z) := DFunLike.congr_fun hVacCount.eq z
    rw [← boundedInd E hBand, hVacComm (indBB hBand), hCountComm, show V z = z from hVac]
  have hNested : Q m (Q n z) = Q n z :=
    outer_projection_of_subset M measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr (Nat.cast_le.mpr hn)) z
  have hQContract (a : ℕ) (v : completedHilbert.E) : ‖Q a v‖ ≤ ‖v‖ :=
    (fromSpectral M).toEvents.contract measurableSet_Iic v
  have hReplace : ‖u - Q n z‖ ≤ 2 * (L^7)⁻¹ := calc
    _ = ‖(u - Q n u) + Q n (u - z)‖ := by rw [map_sub (Q n), sub_add_sub_cancel]
    _ ≤ ‖u - Q n u‖ + ‖Q n (u - z)‖ := norm_add_le _ _
    _ ≤ (L^7)⁻¹ + (L^7)⁻¹ := add_le_add hCount ((hQContract n _).trans hErr)
    _ = _ := by ring
  have hDist : ‖w - y‖ ≤ 8 * (L^7)⁻¹ := by
    change ‖P (Q m u) - P (Q n z)‖ ≤ _
    rw [← map_sub P, ← hNested, ← map_sub (Q m)]
    exact ((fromSpectral E).toEvents.contract hBand _).trans
      ((hQContract m _).trans (hReplace.trans
        (mul_le_mul_of_nonneg_right (by norm_num) ((norm_nonneg _).trans hErr))))
  have hN := narrowSquare_borel c s j
  have hNContract (v : completedHilbert.E) : ‖N v‖ ≤ ‖v‖ :=
    (narrowSquare_norm_le_projection c s j v).trans
      ((fromSpectral E).toEvents.contract (wideSupport_measurable c j) v)
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨hwCount, y, hDist, hyCount, hyBand, hyVac⟩
  · refine ⟨outer_energy_multiplier_finiteCount (x := base c) hN hwCount,
      N y, ?_, outer_energy_multiplier_finiteCount (x := base c) hN hyCount, ?_, ?_⟩
    · rw [← map_sub N]
      exact (hNContract _).trans hDist
    · have hComm (v : completedHilbert.E) : P' (N v) = N (P' v) := by
        change E.P (newtonColourBand d 3) (E.bounded _ v) =
          E.bounded _ (E.P (newtonColourBand d 3) v)
        rw [← boundedInd E hBand', boundedMul E (indBB hBand') hN,
          boundedMul E hN (indBB hBand'), mul_comm]
      exact (hComm y).trans (congrArg N hyBand)
    · exact (hVacComm hN y).trans (congrArg N hyVac)

/-- Both placements of the original cut column have a soft replacement
at the same parity-selected square gap. The original energy cut is
centred at the incident energy, and the replacement lies in the wider
band at the meeting centre. -/
theorem newton_meeting_placement (c : Constants) (s : Schedule)
    {A R b B : ℝ} (_hA : 0 < A) (hR : 1 ≤ R) (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
        ‖v‖ ≤ L^(1/4:ℝ) →
        ∀ {d : ℝ}, b*L ≤ d → d ≤ B*L →
          |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
          ∀ i : Bool, ∃ k : ℕ, k % 2 = (if i then 1 else 0) ∧
            c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ ∧
            L^(183/256:ℝ) ≤ (2:ℝ)^(k*k) ∧
            ∀ j : ℕ,
              let E : Spectrum completedHilbert := (base c).F.energy
              let w := newtonColourInput c L f v
              let N := E.bounded (fun t => narrow c s j t * narrow c s j t)
              ∀ x, x = w ∨ x = N w →
                finiteCount (base c) ⌈L^4⌉₊ x ∧
                  ∃ y, ‖x - y‖ ≤ 8 * (L^7)⁻¹ ∧ finiteCount (base c) ⌈A*L^2⌉₊ y ∧
                    E.P (newtonColourBand d 3) y = y ∧ newtonLocalVacuum k y = y := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop A,
    newton_ray_initial_count_scaled (c := c) completedSectors hR, newton_ray_leg_cut_scaled c R,
    ray_blocks c hB] with L hL hLarge initial cut blocks
  intro f hf hfW h65 hMean v hvBand hvGraph hvNorm d hdLower hdUpper hdNear i
  let e := L * normAmp (toEnergy c f)^2
  let a := L^(1/4:ℝ)
  let v₀ := ((a⁻¹ : ℝ) : ℂ) • v
  let D := completedSectors.displacement (L • f)
  let U := completedSectors.scaling L
  let u := U (D v)
  let Q : Spectrum completedHilbert := (base c).F.number
  let n := ⌈A*L^2⌉₊
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 0 < a := Real.rpow_pos_of_pos hL₀ _
  have hd : 0 < d := (mul_pos hb hL₀).trans_le hdLower
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hn : n ≤ ⌈L^4⌉₊ := by
    apply Nat.ceil_mono
    calc
      A * L^2 ≤ L^2 * L^2 := mul_le_mul_of_nonneg_right
        (hLarge.trans (le_self_pow₀ hL (by decide))) (sq_nonneg _)
      _ = _ := by ring
  have h18 : normAmp (weightAmp (labelWeight 18) f) ≤ R * L^(1/4:ℝ) := by
    have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 18) (hfW 65)
      zero_le_one fun p => by
        rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _),
          one_mul]
        exact labelWeight_mono (by decide : 18 ≤ 65) p).2
    exact h.trans ((one_mul _).trans_le h65)
  have hCount : ‖u - Q.P (Iic (n : ℝ)) u‖ ≤ (L^7)⁻¹ := by
    refine (colour_count_error_mono Q (Nat.le_ceil (A*L^2)) u).trans ?_
    refine (initial hf hfW h18 hMean hvGraph).trans ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide))
  have hv₀Band : (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v₀ = v₀ := by
    rw [show v₀ = ((a⁻¹ : ℝ) : ℂ) • v from rfl, map_smul, hvBand]
  have hv₀Norm : ‖v₀‖ ≤ 1 := by
    rw [show v₀ = ((a⁻¹ : ℝ) : ℂ) • v from rfl, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact (mul_le_mul_of_nonneg_left hvNorm (inv_nonneg.mpr ha.le)).trans_eq
      (inv_mul_cancel₀ ha.ne')
  obtain ⟨z₀,hz₀,hSoft⟩ := cut hf hfW h65 v₀ hv₀Band hv₀Norm
  let z := (a : ℂ) • z₀
  have huScale : u = (a : ℂ) • U (D v₀) := by
    simp only [u, v₀, map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_smul]
  have hz : ‖u - z‖ ≤ (L^7)⁻¹ := by
    rw [huScale, show z = (a : ℂ) • z₀ from rfl, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
    have haL : a ≤ L := (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one L)
    calc
      _ ≤ a * (L^8)⁻¹ := mul_le_mul_of_nonneg_left hz₀ ha.le
      _ ≤ L * (L^8)⁻¹ := mul_le_mul_of_nonneg_right haL (by positivity)
      _ = _ := by field_simp
  obtain ⟨k₀,k₁,h₀,h₁,entry,order,lower,cap⟩ := blocks
  let k := if i then k₁ else k₀
  have hk : k % 2 = (if i then 1 else 0) := by cases i <;> first | exact h₀ | exact h₁
  have hGap : 6/(2:ℝ)^(k*k) ≤ 6/(2:ℝ)^(k₁*k₁) := by
    cases i
    · exact order
    · exact le_rfl
  have hEntry : L^(-(3/4):ℝ) ≤ c.length * (6/(2:ℝ)^(k*k)) := by
    cases i
    · exact entry
    · exact entry.trans (mul_le_mul_of_nonneg_left order hc.le)
  have hRadius : L^(183/256:ℝ) ≤ (2:ℝ)^(k*k) :=
    lower.trans ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ) < 6) (by positivity)
      (by positivity)).mp hGap)
  have hVac₀ : newtonLocalVacuum k z₀ = z₀ := by
    apply (newton_ray_vacuum_iff _ _).mpr
    intro m
    filter_upwards [hSoft m] with p hp hne l
    exact (mul_le_mul_iff_right₀ hc).mp ((hp hne l).le.trans hEntry)
  have hVac : newtonLocalVacuum k z = z := by
    rw [show z = (a : ℂ) • z₀ from rfl, map_smul, hVac₀]
  have hSub : newtonColourBand e 1 ⊆ newtonColourBand d 3 := by
    obtain ⟨hLo,hHi⟩ := abs_le.mp (show |e - d| ≤ d/1000 from hdNear)
    apply Icc_subset_Icc
    · change d - 3 * (d/1000) ≤ e - 1 * (e/1000)
      linarith
    · change e + 1 * (e/1000) ≤ d + 3 * (d/1000)
      linarith
  refine ⟨k,hk,(mul_le_mul_of_nonneg_left hGap hc.le).trans (cap d hd hdUpper),hRadius,?_⟩
  intro j
  exact newton_meeting_placement_of_soft c s j k hn hSub hCount hz hVac

end QG.Scalar.Fields
