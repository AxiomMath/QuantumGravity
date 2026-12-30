import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseOutside
import QG.Scalar.Integration.Splitting.RegisteredSpeciesInstallation

/-! Exact fixation of the first-type filling shell by the installed conversion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.BodyPlacement
open QG.Scalar.Scattering (fock_energy_bounded_wave)
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredConversionRow
open QG.Scalar.Integration.RegisteredConversionWindow QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private row_zero_of_rightGate from QG.Scalar.Integration.Splitting.RegisteredConversionRow

private def fillingShell (c : Constants) (C ρ θ α β d : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  Body.energy c k ∈ Icc (d^(1-ρ)/C) (C*d^(1+ρ)) ∧
    (responseBandSums c (Icc (d^(-α)/C) (C*d^(-β))) k).1 ≤ d^(1-θ)

/-- Both right energy windows require the incident total to be within
a factor of four of the dyad, in frequency units. -/
private theorem shell_conversion_window_dyad (c : Constants) (s : Schedule) (j : ℕ) (D : ℝ) :
    (wide c j (c.mass*D) ≠ 0 ∨ narrow c s j (c.mass*D) ≠ 0) →
    r j / 4 ≤ D ∧ D ≤ 4*r j := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hr : 0 < r j := by unfold r; positivity
  rintro (hWide | hNarrow)
  · have h := not_not.mp (fun h => hWide (wide_zero_outside h))
    have he : c.mass*D/(c.mass*r j) = D/r j := by field_simp
    rw [he] at h
    exact ⟨by linarith only [(lt_div_iff₀ hr).mp h.1], ((div_lt_iff₀ hr).mp h.2).le⟩
  · have hχ : s.χ j D ≠ 0 := by
      intro h
      apply hNarrow
      rw [narrow, show c.mass*D/c.mass = D by field_simp, h, Complex.ofReal_zero]
    obtain ⟨hLo,hHi⟩ := (s.support j).2.1 (subset_tsupport _ (Function.mem_support.mpr hχ))
    exact ⟨by linarith only [hLo, hr], by linarith only [hHi, hr]⟩

/-- An occupied main-band leg violates the original conversion frequency gap
at every dyad where either right energy window can contribute. -/
private theorem shell_conversion_gate_exclusion (c : Constants) {C ρ θ α β : ℝ}
    (hC : 1 ≤ C) (hρ : 0 ≤ ρ) (hρθ : ρ < θ/10) (hθ' : θ < 1/10000)
    (hα : α ≤ 247/1000) (hβ : 143/1000 ≤ β) :
    ∀ᶠ d : ℝ in atTop, ∀ {n : ℕ} (k : Shell n), fillingShell c C ρ θ α β d k →
      ∀ j, r j / 4 ≤ Body.energy c k → Body.energy c k ≤ 4*r j →
        ∀ price, ¬ eligible c (r j) price k := by
  have hC₀ := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    shell_impulse_eventual_rpow_le (A := 1) (B := 1/2/C)
      (show 1-θ < 1-ρ by linarith) (by positivity),
    shell_impulse_eventual_rpow_le (A := 4) (B := 1/C)
      (show (9/10 : ℝ) < 1-ρ by linarith) (by positivity),
    shell_impulse_eventual_rpow_le (A := 4*C) (B := 1)
      (show 1+ρ < (11/10 : ℝ) by linarith) zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 1) (B := 1/2/C)
      (show -(9/10 : ℝ)*(1/2) < -(247/1000 : ℝ) by norm_num) (by positivity),
    shell_impulse_eventual_rpow_le (A := C) (B := 1/2)
      (show -(143/1000 : ℝ) < -(11/10 : ℝ)*(1/8) by norm_num) (by norm_num)]
    with d hd hSoft hDlo hDhi hLow hHigh
  simp only [one_mul] at hSoft hDhi hLow
  have hd₀ := zero_lt_one.trans_le hd
  intro n k hShell j hjLo hjHi price hGate
  let I := Icc (d^(-α)/C) (C*d^(-β))
  have hRest : (responseBandSums c I k).1 ≤ d^(1-θ) := hShell.2
  have hMain : ∃ i, frequency c (k i) ∈ I := by
    by_contra! hn
    have he : (responseBandSums c I k).1 = Body.energy c k := by
      unfold responseBandSums Body.energy
      dsimp only
      exact Finset.sum_congr rfl fun i _ => ite_eq_right (hn i)
    rw [he] at hRest
    have hLt : (1/2/C)*d^(1-ρ) < d^(1-ρ)/C := by
      have hP : 0 < d^(1-ρ)/C := div_pos (by positivity) hC₀
      linarith only [hP, show (1/2/C)*d^(1-ρ) = (d^(1-ρ)/C)/2 by ring]
    exact ((hRest.trans hSoft).trans_lt hLt).not_ge hShell.1.1
  obtain ⟨i, hi⟩ := hMain
  have hLo : d^(9/10 : ℝ) ≤ r j := by
    have h' : 4*d^(9/10 : ℝ) ≤ d^(1-ρ)/C := hDlo.trans_eq (by ring)
    linarith only [h', hShell.1.1, hjHi]
  have hHi : r j ≤ d^(11/10 : ℝ) := by
    have h' : 4*(C*d^(1+ρ)) ≤ d^(11/10 : ℝ) := by simpa only [mul_assoc] using hDhi
    linarith only [h', hShell.1.2, hjLo]
  have hPowLo : (r j)^(-(1/2) : ℝ) ≤ d^(-(9/10 : ℝ)*(1/2)) := by
    rw [show d^(-(9/10 : ℝ)*(1/2)) = (d^(9/10 : ℝ))^(-(1/2) : ℝ) by
      rw [← Real.rpow_mul hd₀.le]; congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hLo (by norm_num)
  have hr : 0 < r j := by unfold r; positivity
  have hPowHi : d^(-(11/10 : ℝ)*(1/8)) ≤ (r j)^(-(1/8) : ℝ) := by
    rw [show d^(-(11/10 : ℝ)*(1/8)) = (d^(11/10 : ℝ))^(-(1/8) : ℝ) by
      rw [← Real.rpow_mul hd₀.le]; congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos hr hHi (by norm_num)
  have hFreqLo : (r j)^(-(1/2) : ℝ) < frequency c (k i) := by
    have hP : 0 < d^(-(247/1000 : ℝ))/C := div_pos (by positivity) hC₀
    calc
      _ ≤ d^(-(9/10 : ℝ)*(1/2)) := hPowLo
      _ ≤ (1/2/C)*d^(-(247/1000 : ℝ)) := hLow
      _ < d^(-(247/1000 : ℝ))/C := by
        linarith only [hP, show (1/2/C)*d^(-(247/1000 : ℝ)) = (d^(-(247/1000 : ℝ))/C)/2 by ring]
      _ ≤ d^(-α)/C := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hα)) hC₀.le
      _ ≤ _ := hi.1
  have hFreqHi : frequency c (k i) < (r j)^(-(1/8) : ℝ) := by
    calc
      _ ≤ C*d^(-β) := hi.2
      _ ≤ C*d^(-(143/1000 : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hβ)) hC₀.le
      _ ≤ (1/2)*d^(-(11/10 : ℝ)*(1/8)) := hHigh
      _ < d^(-(11/10 : ℝ)*(1/8)) := mul_lt_of_lt_one_left (by positivity) (by norm_num)
      _ ≤ _ := hPowHi
  exact (hGate.2.2.2.2 i).elim hFreqLo.not_ge hFreqHi.not_ge

variable {c : Constants} {C ρ θ α β d : ℝ} {v : completedHilbert.E}

private theorem shell_conversion_project_support {A : Set ℝ} (hA : MeasurableSet A)
    (hv : Supported (base c) v (fun _ k _ => fillingShell c C ρ θ α β d k)) :
    Supported (base c) ((base c).F.energy.P A v) (fun _ k _ => fillingShell c C ρ θ α β d k) := by
  intro n
  filter_upwards [hv n, energy_wave (base c) hA n v] with k hk hw σ hσ
  apply hk σ
  intro hz
  apply hσ
  rw [hw]
  split
  · exact hz
  · rfl

private theorem shell_conversion_row_zero (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert)
    (hExclude : ∀ {n : ℕ} (k : Shell n), fillingShell c C ρ θ α β d k →
      r j / 4 ≤ Body.energy c k → Body.energy c k ≤ 4*r j →
      ∀ price, ¬ eligible c (r j) price k)
    (hv : Supported (base c) v (fun _ k _ => fillingShell c C ρ θ α β d k)) :
    row c s stage j L K v = 0 := by
  let price := (stage j : ℝ)^(-(3/4) : ℝ)
  have hZero {g : ℝ → ℂ} (hg : IsBoundedBorel g)
      (hWindow : ∀ D, g (c.mass*D) ≠ 0 → r j / 4 ≤ D ∧ D ≤ 4*r j) :
      gate c (r j) price ((base c).F.energy.bounded g v) = 0 := by
    apply completedSectors.ext
    intro n
    filter_upwards [gate_wave c (r j) price n ((base c).F.energy.bounded g v),
      fock_energy_bounded_wave (base c).F hg n v, hv n, wave_zero completedSectors n]
      with k hGate hgk hk hzero
    rw [hGate, hzero]
    split
    · rename_i hEligible
      refine hgk.trans ?_
      funext σ
      change g (freeTotal c.hbar k).1 • (base c).F.wave n v k σ = 0
      rw [shell_impulse_physical_energy]
      by_cases hσ : (base c).F.wave n v k σ = 0
      · rw [hσ, smul_zero]
      by_cases hh : g (c.mass*Body.energy c k) = 0
      · rw [hh, zero_smul]
      obtain ⟨hLo,hHi⟩ := hWindow _ hh
      exact (hExclude k (hk σ hσ) hLo hHi _ hEligible).elim
    · rfl
  apply row_zero_of_rightGate
  · exact hZero (wide_borel c j) (fun D h => shell_conversion_window_dyad c s j D (Or.inl h))
  · exact hZero (bbMul (narrow_borel c s j) (narrow_borel c s j))
      (fun D h => shell_conversion_window_dyad c s j D (Or.inr (fun h' => h (by rw [h', zero_mul]))))

/-- The symmetrized installed conversion and its inverse fix every
first-type filling column. The right energy window and right gate
already kill both terms, independently of the position operator. -/
theorem sharp_shift_shell_conversion
    {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hC : 1 ≤ C) (_ : 24/100 ≤ α) (hα : α ≤ 247/1000) (hβ : 143/1000 ≤ β) (_ : β ≤ 15/100)
    (hρ : 0 ≤ ρ) (hρθ : ρ < θ/10) (_ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ v : completedHilbert.E,
      Supported (base c) v (fun _ k _ =>
        Body.energy c k ∈ Icc (d^(1-ρ)/C) (C*d^(1+ρ)) ∧
        (responseBandSums c (Icc (d^(-α)/C) (C*d^(-β))) k).1 ≤ d^(1-θ)) →
      V v = v ∧ V.symm v = v := by
  filter_upwards [shell_conversion_gate_exclusion c hC hρ hρθ hθ' hα hβ] with d hExclude
  intro v hv
  obtain ⟨G,U,W,hU,rfl,hGraph,hOff,hOn⟩ := h
  have hCompress {A : Set ℝ} (hA : MeasurableSet A) (last' : ℕ)
      (u : completedHilbert.E) (hu : Supported (base c) u (fun _ k _ => fillingShell c C ρ θ α β d k)) :
      compression D c s stage ha L A first last' u = 0 := by
    rw [compression_apply, Finset.sum_eq_zero, map_zero]
    exact fun j _ => shell_conversion_row_zero s stage j _ _
      (fun k hk hlo hhi => hExclude k hk j hlo hhi) (shell_conversion_project_support hA hu)
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine outerDyadic_fixed_of_bounded hB (Kslab D c s stage ha L B first)
    (Kfull D c s stage ha L B first) (Kdiag D c s stage ha L B first)
    hU (-1/c.hbar) hGraph hOff hOn v ?_ ?_ ?_
  · exact fun j => hCompress (hI j) _ _ (shell_conversion_project_support (hI j) hv)
  · exact fun j => hCompress (hJ j) _ _ (shell_conversion_project_support (hJ j) hv)
  · intro j
    have hPart i := hCompress ((hJ j).inter (hI i)) (last c B first j) _
      (shell_conversion_project_support (hJ j) hv)
    exact (add_apply ..).trans ((congrArg₂ (· + ·) (hPart j) (hPart (j+1))).trans (zero_add _))

end QG.Scalar.Dynamics.Radiation
