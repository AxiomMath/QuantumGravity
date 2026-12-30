import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinFlow

/-! A family at arbitrary moving dates. Before the small cap is
reached the paths can be extended by the incident amplitudes.
Only the cofinal part enters the motion equation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open Radiation
open QG.Scalar.Geometry (xNorm_nonneg xNorm_eq_of_ae)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank

variable {S : ℕ → OrbitBank} {c : Constants} {r : ℝ} {x p : ℕ → Amp}
    {L s : ℕ → ℝ} {y : ℕ → ℝ → Amp}

local notation "Ical" => uIcc 0 (-1:ℝ)

structure Family (S : ℕ → OrbitBank) (c : Constants) (r : ℝ) (x : ℕ → Amp)
    (y : ℕ → ℝ → Amp) : Prop where
  valid : ∀ n t, Amplitude (toAmp c (y n t))
  weighted : ∀ n t m, Amplitude (weightAmp (labelWeight m) (toAmp c (y n t)))
  flow : ∀ᶠ n in atTop, (S n).Flow c r (x n) (y n)

theorem entry_label (hp : OrbitCalibrationPoint c L p)
    (he : ∀ n, toEnergy c (p n) =ᵐ[volume] x n) :
    MiddleInput (fun _ => 1) (fun n => toAmp c (x n)) := by
  have hin := orbit_bounded_input hp.entry
  have hv (n : ℕ) : toAmp c (x n) =ᵐ[volume] p n := by
    apply Filter.EventuallyEq.trans _ (toAmp_toEnergy c (p n))
    filter_upwards [he n] with k hk
    simp only [toAmp,weightedAmp,hk]
  have hw (n m : ℕ) : weightAmp (labelWeight m) (toAmp c (x n)) =ᵐ[volume]
      weightAmp (labelWeight m) (p n) :=
    (hv n).mono fun k hk => congrArg (fun z => (labelWeight m k : ℂ) • z) hk
  refine ⟨fun n => amplitude_of_ae_eq (hin.valid n) (hv n).symm,
    fun n m => amplitude_of_ae_eq (hin.weighted n m) (hw n m).symm,fun m => ?_⟩
  obtain ⟨K,hK,h⟩ := hin.size m
  exact ⟨K,hK,h.mono fun n hn => (normAmp_ae_eq (hw n m)).trans_le hn⟩

theorem solve_family (S : ℕ → OrbitBank) (hr : Small c r) (hp : OrbitCalibrationPoint c L p)
    (he : ∀ n, toEnergy c (p n) =ᵐ[volume] x n) (hx : ∀ᶠ n in atTop, xNorm 2 (x n) ≤ r/2) :
    ∃ y, Family S c r x y := by
  have h := entry_label hp he
  have hExist (n : ℕ) : ∃ u : ℝ → Amp,
      (∀ t, Amplitude (toAmp c (u t))) ∧
      (∀ t m, Amplitude (weightAmp (labelWeight m) (toAmp c (u t)))) ∧
      (xNorm 2 (x n) ≤ r/2 → (S n).Flow c r (x n) u) := by
    by_cases hn : xNorm 2 (x n) ≤ r/2
    · have hs : SmoothEnergy (x n) := fun m =>
        (orbit_energy_moment_of_label c m (h.valid n) (h.weighted n _)).1
      have hi := (orbit_infrared_moment_of_label c (h.valid n) (h.weighted n 0)).1
      obtain ⟨u,hu⟩ := (S n).solve hr hs hi hn
      have hM (t : ℝ) (m : ℕ) :=
        orbit_label_moments_of_energy c m (hu.order t m).1 (hu.inverse t).1
      exact ⟨u,fun t => (hM t 0).1,fun t m => (hM t m).2.1,fun _ => hu⟩
    · exact ⟨fun _ => x n,fun _ => h.valid n,fun _ => h.weighted n,fun h' => (hn h').elim⟩
  choose y hv hw hflow using hExist
  exact ⟨y,hv,hw,hx.mono hflow⟩

theorem Family.input (h : Family S c r x y) (hx : MiddleInput (fun _ => 1) (fun n => toAmp c (x n)))
    (hs : ∀ n, s n ∈ Ical) :
    MiddleInput (fun _ => 1) (fun n => toAmp c (y n (s n))) := by
  refine ⟨fun n => h.valid n _,fun n => h.weighted n _,fun m => ?_⟩
  obtain ⟨M,hM,hMass⟩ := orbit_moment_bounds hx (m+1)
  obtain ⟨N,hN,hLow⟩ := orbit_moment_bounds hx 0
  have hr := h.flow.exists.choose_spec.small.pos.le
  let C := (2:ℝ)^(m+1) / Real.sqrt c.hbar
  let U := Real.sqrt c.hbar * M * Real.exp (growth c m * r)
  let V := (r + Real.sqrt c.hbar * N) * Real.exp (2 * inverseGrowth c * r)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C * (U+V),by dsimp only [U,V]; positivity,?_⟩
  filter_upwards [h.flow] with n hn
  have ht := Flow.bounded_time (hs n)
  have hg := rate_nonneg c hr (m+1)
  have hi := rate_nonneg c hr 0
  have hE := (orbit_energy_moment_of_label c m (hx.valid n) (hx.weighted n _)).2
  have hI := (orbit_infrared_moment_of_label c (hx.valid n) (hx.weighted n 0)).2
  have hu : xNorm m (y n (s n)) ≤ U := (hn.order (s n) m).2.trans
    (mul_le_mul (hE.trans (mul_le_mul_of_nonneg_left (hMass n) (Real.sqrt_nonneg _)))
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hg ht)) (Real.exp_pos _).le (by positivity))
  have hv : normAmp (weightAmp orbitInfraWeight (y n (s n))) ≤ V := (hn.inverse _).2.trans
    (mul_le_mul (add_le_add le_rfl (hI.trans (mul_le_mul_of_nonneg_left (hLow n) (Real.sqrt_nonneg _))))
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hi ht)) (Real.exp_pos _).le (by positivity))
  rw [mul_one]
  exact (orbit_label_moments_of_energy c m (hn.order _ m).1 (hn.inverse _).1).2.2.trans
    (mul_le_mul_of_nonneg_left (add_le_add hu hv) hC)

end OrbitBank

end QG.Scalar.Dynamics.Einstein
