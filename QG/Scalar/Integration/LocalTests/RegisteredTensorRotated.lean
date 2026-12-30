import QG.Scalar.Integration.LocalTests.RegisteredTensorRotation
import QG.Scalar.Integration.LocalTests.RegisteredTensorIncident
import QG.Scalar.Integration.LocalTests.RegisteredTensorIntegral
import QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion

/-! The normalized TT dyad intertwines the ordered mode read for proper rotations. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel QG.Scalar.Binding Boson.Removal
open BindingInternalRotation (spatial spatial_rotationMatrix)
open BindingSourceRotation (spinEntry spinWeight)
open Scattering (RadialMotion)
open RegisteredSpeciesMotion (ModeRead)
open Fields.ScalarConversion (lowBand)
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator

set_option autoImplicit false

private theorem clearScalar_turn (G : VacancySO3) (v : Fibre) :
    (fun d => if d = sc then 0 else turn G v d) =
      turn G (fun d => if d = sc then 0 else v d) := by
  funext d
  rcases d with d | ⟨⟩ <;> simp [turn, sc, spinEntry, Fintype.sum_sum_type]

private theorem incident_rotation (a : ℝ) (j : ℕ) (G : VacancySO3)
    (p : Space3) (v : Fibre) :
    incident a j (spatial G p) (turn G v) = turn G (incident a j p v) := by
  have hband : spatial G p ∈ lowBand a j ↔ p ∈ lowBand a j := by
    simp [lowBand]
  simp only [incident, hband]
  split
  · rw [project_rotation]
    exact clearScalar_turn G _
  · funext d
    simp [turn]

private theorem profile_rotation (a : ℝ) (j : ℕ) (G : VacancySO3)
    (p k : Space3) (v : Fibre) (s : Spins 2) :
    profile a j (spatial G p) (spatial G k) (turn G v) s =
      ∑ t, spinWeight (spatial G) s t * profile a j p k v t := by
  simp only [profile, mass, LinearIsometryEquiv.norm_map, raw_rotation,
    Finset.sum_div, mul_div_assoc]

/-- Rotation covariance at the moved ordered pair, almost everywhere in the
two-leg momentum shell and for every outgoing spin label. -/
theorem readTwo_rotate (a : ℝ) (j : ℕ) {c : Constants} {u u' : Lp ℂ 2 (dm 1)}
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (h : ModeRead (.rotate A hA) c u u') :
    let M := RadialMotion.rotate A hA
    ∀ᵐ k : Shell 2 ∂volume, ∀ s : Spins 2,
      readTwo a j u' (M.shell 2 k, s) =
        ∑ t, spinMatrix M c (c.hbar • k) s t * M.scalar (readTwo a j u (k, t)) := by
  intro M
  let R := vacancyLorentzRotation A hA
  let G := vacancySpatialRotationMatrix R
  have hG : spatial G = R.val := spatial_rotationMatrix R
  have hShell {n : ℕ} (q : Shell n) (i : Fin n) :
      M.shell n q i = spatial G (q i) := by
    rw [hG]
    exact vacancyShellIsometry_apply R.val q i
  have hMode : ∀ᵐ k : Shell 2 ∂volume, ∀ d : Spins 1,
      u' (M.shell 1 (fun _ => k 0 + k 1), d) =
        ∑ t, spinMatrix M c (c.hbar • (fun _ => k 0 + k 1)) d t *
          M.scalar (u ((fun _ => k 0 + k 1), t)) :=
    total_quasiMeasurePreserving.ae h
  filter_upwards [hMode] with k hk
  intro s
  let p := k 0 + k 1
  have hRead : readOne u' (spatial G p) = turn G (readOne u p) := by
    funext d
    have hd := hk (fun _ => d)
    have hMoved : M.shell 1 (fun _ => p) = fun _ => spatial G p :=
      funext fun i => hShell (fun _ => p) i
    change u' (M.shell 1 (fun _ => p), fun _ => d) =
      ∑ t : Spins 1, spinMatrix M c (c.hbar • (fun _ => p)) (fun _ => d) t *
        M.scalar (u ((fun _ => p), t)) at hd
    rw [hMoved] at hd
    calc
      _ = ∑ t : Spins 1, spinEntry (spatial G) d (t 0) * u ((fun _ => p), t) := by
        change readOne u' (spatial G p) d =
          ∑ t : Spins 1, spinWeight R.val (fun _ => d) t * u ((fun _ => p), t) at hd
        rw [← hG] at hd
        simpa only [spinWeight, Fin.prod_univ_one] using hd
      _ = _ :=
        ((Equiv.funUnique (Fin 1) Component).symm.sum_comp
          (fun t : Spins 1 => spinEntry (spatial G) d (t 0) * u ((fun _ => p), t))).symm
  change profile a j (M.shell 2 k 0 + M.shell 2 k 1) (M.shell 2 k 0)
      (incident a j (M.shell 2 k 0 + M.shell 2 k 1)
        (readOne u' (M.shell 2 k 0 + M.shell 2 k 1))) s =
    ∑ t, spinWeight R.val s t * profile a j p (k 0) (incident a j p (readOne u p)) t
  simp only [hShell, ← map_add, ← hG]
  change profile a j (spatial G p) (spatial G (k 0))
      (incident a j (spatial G p) (readOne u' (spatial G p))) s =
    ∑ t, spinWeight (spatial G) s t * profile a j p (k 0) (incident a j p (readOne u p)) t
  rw [hRead, incident_rotation, profile_rotation]


end QG.Scalar.Integration.RegisteredTensor
