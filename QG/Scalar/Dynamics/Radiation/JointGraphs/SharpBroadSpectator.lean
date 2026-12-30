import QG.Scalar.Integration.LocalTests.RegisteredBandPosition
import QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitBands
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellColumns

/-! A dated shell commutes with every additive spectral test supported
outside its momentum annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile)
open private broad_shell_compression from QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellColumns
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem broad_band_spectator {c : Constants} {H : Set Space3}
    (hH : MeasurableSet H) (K : Op (bandSpace c H))
    (B : ShellObservable ℝ) (g : Space3 → ℝ)
    (hAdd : ∀ {n : ℕ} (k : Shell n), B.value n k = ∑ l, g (k l))
    (hZero : ∀ p ∈ H, g p = 0) {V : Set ℝ} (hV : MeasurableSet V) :
    Commute (bandLift c hH K) ((B.spectral completedSectors).P V) := by
  let P := (B.spectral completedSectors).P V
  let T := bandLift c hH K
  have hRead {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (u : Shell m)
      (hRight : ∀ j, u (e (Sum.inr j)) ∈ H) :
      B.value m u = B.value a (u ∘ e ∘ Sum.inl) := by
    simp only [hAdd, Function.comp_apply]
    rw [← Equiv.sum_comp e (fun i : Fin m => g (u i)), Fintype.sum_sum_type,
      show (∑ j : Fin b, g (u (e (Sum.inr j)))) = 0 from
        Finset.sum_eq_zero (fun j _ => hZero _ (hRight j)), add_zero]
  change T.comp P = P.comp T
  apply ContinuousLinearMap.ext_on (join_dense (x := base c) hH)
  rintro _ ⟨v, w, hv, hw, rfl⟩
  obtain ⟨hz, hLift⟩ := bandLift_join hH K hv hw
  obtain ⟨hzProjected, hLiftProjected⟩ := bandLift_join hH K
    (inRegion_project hv B hV) hw
  have hProject {z : completedHilbert.E} (hz : InRegion (base c) H z) :
      P (join hH hv hz) = join hH (inRegion_project hv B hV) hz :=
    join_project_left hH hv hz B hV fun e u _ hr => hRead e u hr
  change T (join hH hv hw) = _ at hLift
  change T (join hH (inRegion_project hv B hV) hw) = _ at hLiftProjected
  change T (P (join hH hv hw)) = P (T (join hH hv hw))
  rw [hProject hw, hLift, hLiftProjected, hProject hz]

/-- The dated shell has a lift on the physical annulus between two energy
cuts. An additive observable vanishing on that annulus acts only on
the exterior factor, and its events also commute with the energy cuts. -/
theorem broad_shell_spectator {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {A}, NewtonColourWindows C (ramp c) (profile c) w A →
      ∀ {D : ℝ}, 0 ≤ D → ∀ i,
      let s := r (w.d+i)
      let ℓ := wickVertexDyadicStageLength (w.J i)
      ∀ (B : ShellObservable ℝ) (g : Space3 → ℝ),
        (∀ {n : ℕ} (k : Shell n), B.value n k = ∑ l, g (k l)) →
        (∀ p ∈ wickVertexDyadic_annulus s ℓ, g p = 0) →
        ∀ (V : Set ℝ), MeasurableSet V →
          Commute (w.datedShell completedSectors (A D) i) ((B.spectral completedSectors).P V) := by
  filter_upwards [broad_shell_row c C] with j₀ hRow
  intro W w hW hw A hA D hD i s ℓ B g hAdd hZero V hV
  obtain ⟨T, _, hClip, hAgree, hActs, _⟩ := hRow hW hw hA i
  let H := wickVertexDyadic_annulus s ℓ
  let a := c.length * (1 / (24 * s * ℓ))
  have hH : MeasurableSet H := wickVertexDyadic_annulus_measurable s ℓ
  have hs : 0 < s := radialDyad_pos _
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hRad (p q : Space3) (he : ‖p‖ = ‖q‖) : p ∈ H ↔ q ∈ H := by
    change ‖p‖ ∈ Icc (1 / (24*s*ℓ)) (6/s) ↔ ‖q‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)
    rw [he]
  have hFloor (p : Space3) (hp : p ∈ H) : a ≤ frequency c p :=
    mul_le_mul_of_nonneg_left hp.1 hLength.le
  obtain ⟨m, hAux⟩ := broad_band_energy c hH ha hFloor D
  obtain ⟨K, hLift⟩ := broad_band_row hH T (hActs H hH hRad (Subset.rfl)) hAgree m
  let S := w.datedShell completedSectors (A D) i
  have hCompress : S = broadEnergyCut c D * bandLift c hH K * broadEnergyCut c D :=
    (broad_shell_compression T K D S hAux hLift (hClip D hD)).1
  have hEnergy : Commute (broadEnergyCut c D) ((B.spectral completedSectors).P V) := by
    rw [show broadEnergyCut c D = _ from newton_hit_energy_lower_ray c D]
    exact shell_commute completedSectors (newtonHitSignedEnergy c 1) B measurableSet_Iic hV
  have hLocal := broad_band_spectator hH K B g hAdd hZero hV
  change Commute S ((B.spectral completedSectors).P V)
  rw [hCompress]
  exact (hEnergy.mul_left hLocal).mul_left hEnergy

end QG.Scalar.Dynamics.Radiation
