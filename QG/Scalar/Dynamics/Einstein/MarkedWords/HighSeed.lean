import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellFamily
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftEnclosed

/-! The filling and hard parts of the incident vector. Use the Theorem 4 seed at fixed
energy ratios, with the actual TT threshold. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private retainedBandObservable retainedFillingEvent retainedFillingEvent_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBandRetained
open private seed_project_norm seed_project_support seed_add_support
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep

set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem ShellFamily.seed {c : Constants} {U : ProbeFamily} (h : ShellFamily c U)
    {C θ N : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ) (hθ' : θ < 1/20000) (hN : 0 ≤ N) :
    ∃ D ≥ C, ∃ d₀ ≥ (1:ℝ), ∀ (R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
      (top : ℝ) (order : ResponseRetainedRow ≃ ℕ) (v : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d → ShiftExterior c (impulseHardThreshold C d) (responseRetainedPatchAt patch i) →
      ∀ a : ProbePoint,
      let w := responseRetainedVector (x := base c) completedSectors C R₀ patch top order v i
      ∃ z, ‖z‖ ≤ 2*‖w‖ ∧ ‖U a w-z‖ ≤ d^(-N)*‖w‖ ∧
        Supported (base c) z (fun _ k σ =>
          ShiftFillingShell c D d 0 θ k ∨ (ShiftHardShell c D C d θ k σ ∧ patch.value k σ i)) ∧
        ShiftOuterTT c (d^(3/20:ℝ)) w z := by
  obtain ⟨B,hCB,b,_,hSeed⟩ := sharp_shift_shell_seed c (θ := 2*θ) hC
    (by linarith) (by linarith)
  obtain ⟨D,hBD,step⟩ := h (C := B) (C₀ := C) (θ := θ) (θ' := 2*θ)
    (α := 49/200) (β := 29/200) (η := 2/1000)
    (hC.trans hCB) hC hθ (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s,hs⟩ := eventually_atTop.mp (step (N+1) (by positivity))
  refine ⟨D,hCB.trans hBD,max b (max 2 s),by simp,?_⟩
  intro R₀ patch top order v i d hd hp a w
  have hd₂ : 2 ≤ d := (le_max_left ..).trans ((le_max_right ..).trans hd)
  have hd₁ : 1 ≤ d := by linarith
  have hdp := zero_lt_one.trans_le hd₁
  have hBp := zero_lt_one.trans_le (hC.trans hCB)
  have hFock : (base c).F = completedSectors.fock c.hbar := rfl
  let f : completedHilbert.E := responseRetainedFillingVector (x := base c) completedSectors C R₀ patch top order v i
  let g : completedHilbert.E := responseRetainedHardVector (x := base c) completedSectors C R₀ patch top order v i
  have hw : f+g = w :=
    (responseRetained_band_partition (x := base c) completedSectors hFock C R₀ patch top order v i).1
  let A := retainedBandObservable c C d
  let J := retainedFillingEvent C d
  have hJ : MeasurableSet J := retainedFillingEvent_measurable C d
  have hfNorm : ‖f‖ ≤ ‖w‖ := seed_project_norm A hJ w
  have hgNorm : ‖g‖ ≤ ‖w‖ := seed_project_norm A hJ.compl w
  obtain ⟨hf, hg⟩ := hSeed R₀ patch top order v i ((le_max_left ..).trans hd)
  have hgP : Supported (base c) g (fun _ k σ => patch.value k σ i) := by
    intro n
    have hPart := (responseRetained_band_partition (x := base c) completedSectors hFock
      C R₀ patch top order v i).2.2
    exact (hPart n).mono fun _ hk σ hn => (hk σ hn).2.2.2
  obtain ⟨hF,hG⟩ := hs d ((le_max_right ..).trans ((le_max_right ..).trans hd)) a
  rw [show (49/200:ℝ)+2/1000 = 247/1000 by norm_num,
    show (29/200:ℝ)-2/1000 = 143/1000 by norm_num] at hF
  obtain ⟨y, hyNorm, hyError, hyShell, hyTT⟩ := hF f hf
  obtain ⟨q, hqNorm, hqError, ⟨hqShell,hqP⟩, hqTT⟩ := hG _ hp g ⟨hg,hgP⟩
  let test := fun (n : ℕ) (k : Shell n) (σ : Spins n) =>
    ShiftFillingShell c D d 0 θ k ∨ (ShiftHardShell c D C d θ k σ ∧ patch.value k σ i)
  have hy : Supported (base c) y test :=
    fun n => (hyShell n).mono fun _ hk σ hn => Or.inl (hk σ hn)
  have hq' : ShiftOuterHard c D C d θ q := by
    intro n
    filter_upwards [hqShell n] with k hk σ hn
    obtain ⟨hGroup, ⟨hl, hu⟩, hOut⟩ := hk σ hn
    exact ⟨hGroup, ⟨(div_le_div_of_nonneg_left hdp.le hBp hBD).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hBD hdp.le)⟩, hOut⟩
  have hq : Supported (base c) q test := by
    intro n
    filter_upwards [hq' n,hqP n] with k hk hP' σ hn
    exact Or.inr ⟨hk σ hn,hP' σ hn⟩
  have hSumNorm : ‖f‖+‖g‖ ≤ 2*‖w‖ := by linarith
  refine ⟨y+q, (norm_add_le _ _).trans ((add_le_add hyNorm hqNorm).trans hSumNorm),
    ?_, seed_add_support hy hq, ?_⟩
  · have he : 0 ≤ d^(-(N+1)) := by positivity
    calc
      ‖U a w-(y+q)‖ = ‖(U a f-y)+(U a g-q)‖ := by
        rw [← hw,map_add]
        congr 1
        abel
      _ ≤ d^(-(N+1))*‖f‖ + d^(-(N+1))*‖g‖ :=
        (norm_add_le _ _).trans (add_le_add hyError hqError)
      _ ≤ d^(-(N+1))*(2*‖w‖) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hSumNorm he
      _ ≤ d^(-N)*‖w‖ := by
        rw [mul_left_comm,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (shift_absorb_dyad hd₁ hd₂) (norm_nonneg _)
  · intro I hI hSub p hTT
    exact seed_add_support
      (hyTT hI hSub p (seed_project_support A hJ hTT))
      (hqTT hI hSub p (seed_project_support A hJ.compl hTT))

end QG.Scalar.Dynamics.Radiation
