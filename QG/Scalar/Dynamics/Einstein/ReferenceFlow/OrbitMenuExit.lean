import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuBoost
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuIncrement
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuLabEnergy
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuLabExit

/-! Transfer total boundedness from a fixed-ceiling energy flow
to the physical laboratory exit. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation QG.Scalar.Laboratory
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub xNorm_sub_le_add)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- On a bounded signed menu, the first label of each increment is
controlled by the velocity tail. Together with the order-three energy
bound this transfers compactness of the energy exits to the laboratory. -/
theorem orbit_menu_exit (c : Constants) {ι : Type} {L T s : ι → ℝ} {N : ℝ}
    (hN : 0 < N) (hLo : ∀ i, 1 ≤ L i)
    (hScale : ∀ i, N/2 ≤ L i ∧ L i ≤ N)
    (hs : ∀ i, |s i| ≤ T i) (hT : ∀ i, T i ≤ N)
    {x : ι → Amp} {grad : ι → Amp → Amp} {y : ι → ℝ → Amp}
    (hx : ∀ i, Amplitude (x i))
    (hxW : ∀ i m, Amplitude (weightAmp (labelWeight m) (x i)))
    (hSolve : ∀ i, solves 2 (grad i) (toEnergy c (x i)) (y i) (T i))
    (hStart : ∀ i, y i 0 = toEnergy c (x i))
    (hHigh : ∀ i t, |t| ≤ T i → xNorm 3 (y i t) ≤ N)
    (hGrad : ∀ i t, |t| ≤ T i → X 2 (grad i (y i t)) ∧ xNorm 2 (grad i (y i t)) ≤ N ∧
      ∀ u ∈ Ioc (0 : ℝ) 1,
        normAmp ((Metric.ball (0 : Space3) u).indicator (grad i (y i t))) ≤ N * Real.sqrt u)
    (hEntry : TotallyBounded (range fun i => broadLabRead (L i) (x i)))
    (hExit : TotallyBounded (range fun i => ampLp (dilatedEnergy (L i/N) (y i (s i))))) :
    TotallyBounded (range fun i => broadLabRead (L i) (toAmp c (y i (s i)))) := by
  have hZero (i : ι) : |(0 : ℝ)| ≤ T i := by
    simpa only [abs_zero] using (abs_nonneg (s i)).trans (hs i)
  have hSmooth (i : ι) (t : ℝ) (ht : |t| ≤ T i) : SmoothEnergy (y i t) :=
    ((hSolve i).2 t (abs_le.mp ht)).2.1
  have hAmp (i : ι) (t : ℝ) (ht : |t| ≤ T i) : Amplitude (y i t) :=
    (amplitude_norm_of_order (hSmooth i t ht 0)).1
  have hInitialAmp (i : ι) : Amplitude (toEnergy c (x i)) :=
    hStart i ▸ hAmp i 0 (hZero i)
  have hEntryDilated := orbit_menu_lab_energy c hN (fun i => ⟨hLo i, (hScale i).2⟩) hx hxW hEntry
  have hStartCompact : TotallyBounded (range fun i => ampLp (y i 0)) := by
    simpa only [hStart] using orbit_menu_unscale_energy hN hScale hInitialAmp hEntryDilated
  have hExitCompact := orbit_menu_unscale_energy hN hScale (fun i => hAmp i (s i) (hs i)) hExit
  let z (i : ι) := y i (s i) - y i 0
  have hzCompact : TotallyBounded (range fun i => ampLp (z i)) := by
    let difference (p : RealFrameAmbient × RealFrameAmbient) := p.1 - p.2
    have hPair := (Approximation.tb_closure hExitCompact).prod (Approximation.tb_closure hStartCompact)
    have hContinuous : Continuous difference := continuous_fst.sub continuous_snd
    refine (hPair.image hContinuous).totallyBounded.subset ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨(ampLp (y i (s i)), ampLp (y i 0)),
      ⟨subset_closure (mem_range_self i), subset_closure (mem_range_self i)⟩, ?_⟩
    exact (ampLp_sub (hAmp i (s i) (hs i)) (hAmp i 0 (hZero i))).symm
  obtain ⟨hzFirst, hzFirstCompact⟩ := orbit_menu_increment c hSolve hs hT hGrad hzCompact
  have hzSmooth (i : ι) : SmoothEnergy (z i) := fun m =>
    x_sub (hSmooth i (s i) (hs i) m) (hSmooth i 0 (hZero i) m)
  have hzBound (i : ι) : xNorm 3 (z i) ≤ N + N :=
    (xNorm_sub_le_add (hSmooth i (s i) (hs i) 3) (hSmooth i 0 (hZero i) 3)).trans
      (add_le_add (hHigh i (s i) (hs i)) (hHigh i 0 (hZero i)))
  have hzSecondCompact := orbit_menu_boost c hzSmooth hzBound hzCompact hzFirst hzFirstCompact
  have hzLabels (i : ι) := newton_label_recovery c (hzSmooth i) (hzFirst i)
  have hRead := orbit_menu_lab_exit c hLo (fun i => (hScale i).2) hx (fun i => hxW i 2)
    (fun i => (hzLabels i).1) (fun i => (hzLabels i).2 2) hEntry hzSecondCompact
  have hFinish (i : ι) : toEnergy c (x i) + z i = y i (s i) := by
    rw [← hStart i]
    dsimp only [z]
    abel
  simpa only [hFinish] using hRead

end QG.Scalar.Dynamics.Einstein
