import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Fields.Newton.Readings.HighFreeStep

/-! The centred free step and at most two physical rows before taking
the radial maximum. The list may be fixed at the initial date. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

/-- Uniform in the radius through L^.41. All the graph inputs in
the free summand remain broad after subtracting the moving scalar. -/
theorem high_live_step {σ : Comparison completedHilbert} {pack : Packets (before c σ)}
    {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y)
    (hI : BroadIntervals c R₀.d.windows L y) (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∃ w : ℕ → completedHilbert.E,
      BroadInputs (base c) L R (fun n => L n^(45/100:ℝ)*D n) w ∧
      ∀ᶠ n in atTop, let d := L n*xNorm 0 (y n)^2
        L n^(99/100:ℝ)/4 ≤ d →
        let U : Unitary completedHilbert completedHilbert :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
        let u := U (v n)
        let rows : ℕ → Op completedHilbert := trial.stages.rows S.design
        ∃ g : completedHilbert.E,
          Graph (R₀.upper.fit.flat.mult fun q => (q.1:ℂ)) (R₀.pulse.apply u) g ∧
          ∀ {d₀ : ℝ}, 0 < d₀ → d ∈ Icc (31/32*d₀) (33/32*d₀) →
          ∀ {B : Finset ℕ}, HighLive (c.mass*S.blocks.a) d₀ B →
            ‖g - (d • u + U (w n) + ∑ i ∈ B, rows i u)‖ ≤ (L n^k)⁻¹ * D n := by
  obtain ⟨w,hw,hGraph⟩ := high_free_step hL hy h
  refine ⟨w,hw,?_⟩
  filter_upwards [hGraph,high_flat_shell S trial R₀ hFlat hL hy hI h (k+1),
    high_mass_miss_rows S.design trial.stages hL hy h (k+1),hL.eventually_ge_atTop 6,h.1]
    with n hw₀ hShell hMiss hl hv
  intro d hd U u rows
  obtain ⟨I,hCard,hMem,_,w₀,g,hw₁,hg,hgN⟩ := hShell hd
  have hFree : w₀ = d • u + U (w n) := graphUnique hw₁ hw₀
  rw [hFree] at hgN
  refine ⟨g,hg,?_⟩
  intro d₀ h₀ hBand B hB
  obtain ⟨inside,outside⟩ := hB.move h₀ hBand
  have hSub : B ⊆ I := by
    intro i hi
    exact (hMem i).mpr (by constructor <;> linarith only [h₀,hBand.1,(inside i hi).1,(inside i hi).2])
  let ε := (L n^(k+1))⁻¹ * D n
  have hl₀ : 0 < L n := by linarith
  have hD := (norm_nonneg _).trans hv.2.2
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hRem : ‖∑ i ∈ I \ B, rows i u‖ ≤ 5*ε := by
    calc
      _ ≤ ∑ i ∈ I \ B, ‖rows i u‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ I \ B, ε := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi,hOut⟩ := Finset.mem_sdiff.mp hi
        exact hMiss hd i ((hMem i).mp hi).2 (outside i hOut)
      _ ≤ 5*ε := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hc := (Finset.card_le_card (Finset.sdiff_subset (s := I) (t := B))).trans hCard
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hε
  have hDiff : g - (d • u + U (w n) + ∑ i ∈ B, rows i u) =
      (g - (d • u + U (w n) + ∑ i ∈ I, rows i u)) + ∑ i ∈ I \ B, rows i u := by
    rw [← Finset.sum_sdiff hSub (f := fun i => rows i u)]
    abel
  rw [hDiff]
  refine (norm_add_le _ _).trans ((add_le_add hgN hRem).trans ?_)
  calc
    ε + 5*ε = 6*ε := by ring
    _ ≤ L n*ε := mul_le_mul_of_nonneg_right hl hε
    _ = _ := by dsimp only [ε]; rw [pow_succ]; field_simp

end QG.Scalar.Fields
