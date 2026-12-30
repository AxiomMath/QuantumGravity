import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScreenDerivative
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

/-! Screen projection contracts the energy error of the two real signs. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry Filter MeasureTheory
open scoped ComplexConjugate

set_option autoImplicit false

open private spectrumRepair_energy_add_mate spectrumRepair_mate_memLp spectrumRepair_norm_sq
  spectrumRepair_norm_add
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
open private screenCoordinate_conj from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private screenedEntry_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

private theorem projectError_mate (f : Amp) (k : Space3) :
    realMate (fun x => radialMeshFibreProjection x (f x)) k =
      radialMeshFibreProjection k (realMate f k) := by
  have hNeg (a d : Component) : screenCoordinate a (-k) d = screenCoordinate a k d := by
    simpa only [neg_smul, one_smul] using radialMeshScreen_scale a d k (r := -1) (by norm_num)
  funext a
  simp only [realMate, radialMeshFibreProjection, map_sum, map_mul, screenCoordinate_conj, hNeg]

/-- The pointwise physical projection contracts distance to a physical amplitude. -/
theorem pilotGrazingScreenError {v : Amp} (hv : Amplitude v)
    (w : Amp) (hw : ∀ a, MemLp (fun k => w k a) 2 volume) :
    let u := fun k => radialMeshFibreProjection k (w k)
    Amplitude u ∧ normAmp (v-u) ≤ normAmp (v-w) := by
  intro u
  have hu (a : Component) : MemLp (fun k => u k a) 2 volume := by
    apply (memLp_finsetSum' Finset.univ fun i _ => screenedEntry_memLp i a (hw i)).ae_eq
    exact .of_forall fun k => by
      simp only [u, radialMeshFibreProjection, Finset.sum_apply, screenedEntry, mul_comm]
  refine ⟨⟨hu, .of_forall fun k => ?_⟩, ?_⟩
  · exact radialMeshFibreProjection_screen k (w k)
  apply le_of_sq_le_sq _ (show 0 ≤ normAmp (v-w) from Real.sqrt_nonneg _)
  rw [spectrumRepair_norm_sq, spectrumRepair_norm_sq]
  have hInt (f : Amp) (hf : ∀ a, MemLp (fun k => f k a) 2 volume) :
      Integrable (ScalarModel.sq f) :=
    integrable_finsetSum _ fun a _ => (hf a).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  apply integral_mono_ae (hInt (v-u) fun a => (hv.1 a).sub (hu a))
    (hInt (v-w) fun a => (hv.1 a).sub (hw a))
  filter_upwards [hv.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hScreen hk
  have hFix := radialMeshFibreProjection_eq_of_screen hk hScreen
  have hProj : radialMeshFibreProjection k ((v-w) k) = (v-u) k := by
    funext a
    calc
      _ = radialMeshFibreProjection k (v k) a - radialMeshFibreProjection k (w k) a := by
        simp only [radialMeshFibreProjection, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      _ = _ := by rw [hFix]; rfl
  change (∑ a, ‖(v-u) k a‖^2) ≤ ∑ a, ‖(v-w) k a‖^2
  rw [← hProj]
  exact radialMeshFibreProjection_sum_norm_sq_le k ((v-w) k)

private theorem projectError_pair (c : Constants) (m b : Bool → Amp)
    (hp : ∀ s k, toEnergy c (m s) k = Geometry.radialMeshFibreProjection k (b s k)) :
    toEnergy c (m false + realMate (m true)) =
      fun k => radialMeshFibreProjection k ((b false + realMate (b true)) k) := by
  have hBranch (s : Bool) : toEnergy c (m s) = fun k => radialMeshFibreProjection k (b s k) :=
    funext (hp s)
  funext k
  rw [spectrumRepair_energy_add_mate, hBranch false, hBranch true, Pi.add_apply, projectError_mate]
  funext a
  simp only [Pi.add_apply, radialMeshFibreProjection, add_mul, Finset.sum_add_distrib]

theorem pilotGrazingProjectError (c : Constants) {v : Amp} (hv : Amplitude v)
    (m b : Bool → Amp)
    (hb : ∀ s a, MemLp (fun k => b s k a) 2 volume)
    (hp : ∀ s k, toEnergy c (m s) k = Geometry.radialMeshFibreProjection k (b s k)) :
    let u := toEnergy c (m false + realMate (m true))
    Amplitude u ∧
      normAmp (v-u) ≤ normAmp (v - (b false + realMate (b true))) := by
  dsimp only
  rw [projectError_pair c m b hp]
  exact pilotGrazingScreenError hv _ (fun a =>
    (hb false a).add (spectrumRepair_mate_memLp (hb true a)))

/-- The physical projection contracts the reference error and the two-branch cutoff error. -/
theorem pilotGrazingProjectedCut (c : Constants) {v : Amp} (hv : Amplitude v)
    (m b : Bool → Amp)
    (hb : ∀ s a, MemLp (fun k => b s k a) 2 volume)
    (hp : ∀ s k, toEnergy c (m s) k = Geometry.radialMeshFibreProjection k (b s k))
    (w : Amp) (hw : ∀ a, MemLp (fun k => w k a) 2 volume) :
    let u := toEnergy c (m false + realMate (m true))
    let P := fun k => Geometry.radialMeshFibreProjection k (w k)
    Amplitude u ∧ normAmp (v-P) ≤ normAmp (v-w) ∧
      normAmp (v-u) ≤ normAmp (v-P) + normAmp (w - (b false + realMate (b true))) := by
  intro u P
  obtain ⟨hP, hRef⟩ := pilotGrazingScreenError hv w hw
  have hu : Amplitude u := (pilotGrazingProjectError c hv m b hb hp).1
  refine ⟨hu, hRef, ?_⟩
  have hTriangle : normAmp (v-u) ≤ normAmp (v-P) + normAmp (P-u) := by
    simpa only [sub_add_sub_cancel] using
      (spectrumRepair_norm_add (f := v-P) (g := P-u)
        (fun a => (hv.1 a).sub (hP.1 a)) (fun a => (hP.1 a).sub (hu.1 a)))
  let z := b false + realMate (b true)
  have hz (a : Component) : MemLp (fun k => z k a) 2 volume :=
    (hb false a).add (spectrumRepair_mate_memLp (hb true a))
  have hU (k : Space3) : u k = radialMeshFibreProjection k (z k) :=
    congrFun (projectError_pair c m b hp) k
  have hDiff : (fun k => radialMeshFibreProjection k ((z-w) k)) = u-P := by
    funext k a
    change _ = u k a - radialMeshFibreProjection k (w k) a
    simp only [hU, radialMeshFibreProjection, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hContract := (pilotGrazingScreenError (v := 0) zero_amplitude (z-w)
    (fun a => (hz a).sub (hw a))).2
  rw [hDiff, zero_sub, zero_sub, neg_sub, neg_sub] at hContract
  exact hTriangle.trans (add_le_add_right hContract _)

end QG.Scalar.Measurements.Stations
