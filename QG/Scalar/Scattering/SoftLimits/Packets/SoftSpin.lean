import QG.Scalar.Scattering.SoftLimits.Packets.SoftTransport
import QG.Scalar.Scattering.Shifts.HardShiftSpinAction
import QG.Scalar.Scattering.Trees.Vertices.Shape

/-! The two-slot spin contraction tends to the unshifted hard input. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction
open private axis_apply from QG.Scalar.Scattering.Trees.Vertices.Shape

/-- The normalized frame limits force the literal spin contraction to
converge to the untransported hard input, for each pair of output components. -/
theorem hardShift_soft_spin (c : Constants) {ι : Type*} {d : Filter ι}
    {a : ι → ℝ} {k : ι → Shell 3} {z : ι → Sample} (i : Fin 2)
    {P : Four} (hP : P ∈ futureCone) (n : Angle)
    (ha : ∀ᶠ r in d, 0 < a r)
    (hk : ∀ᶠ r in d, markedShell (k r) ∧ future (shifted c (k r) i (z r).1))
    (ht : Tendsto (fun r => (a r)⁻¹ • total (k r)) d (𝓝 P))
    (hQ : Tendsto (fun r => (a r)⁻¹ • recoil (k r)) d (𝓝 (invariantMass P, 0)))
    (hS : Tendsto (fun r => (a r)⁻¹ • shifted c (k r) i (z r).1) d (𝓝 P))
    (hn : Tendsto (fun r => direction (k r)) d (𝓝 n.val))
    (hz : Tendsto (fun r => (z r).2) d (𝓝 n))
    {u : ι → Spins 2 → ℂ} {u₀ : Spins 2 → ℂ}
    (hu : ∀ s, Tendsto (fun r => u r s) d (𝓝 (u₀ s))) (j : Spins 2) :
    Tendsto (fun r => ∑ s : Spins 2,
      ((∏ m : Fin 2, spinEntry c (k r) i m (z r).1 (z r).2 (s m) (j m) : ℝ) : ℂ) *
        u r s) d (𝓝 (u₀ j)) := by
  let outputAxis (r : ι) : Angle :=
    if h : ‖direction (k r)‖ = 1 then
      ⟨direction (k r), mem_sphere_zero_iff_norm.mpr h⟩
    else n
  have hAxis_eq : ∀ᶠ r in d, (outputAxis r).val = direction (k r) := by
    filter_upwards [hk] with r hkr
    simp [outputAxis, hkr.1.2.2.1]
  have hAxis : Tendsto outputAxis d (𝓝 n) :=
    tendsto_subtype_rng.mpr (hn.congr' (hAxis_eq.mono fun _ h => h.symm))
  have hvec (m : Fin 2) (s : Axis) :
      Tendsto (fun r => spinVector c (k r) i m (z r).1 (z r).2 s) d (𝓝 (axis s)) := by
    have htransport :=
      hardShiftTransport_tendsto P hP n m (axis s)
        (fun r => (a r)⁻¹ • shifted c (k r) i (z r).1)
        (fun r => (a r)⁻¹ • recoil (k r)) (fun r => (a r)⁻¹ • total (k r))
        (fun r => (z r).2) outputAxis hS hQ ht hz hAxis
    refine htransport.congr' ?_
    filter_upwards [ha, hk, hAxis_eq] with r har hkr hnr
    rw [hardShiftTransport_smul (inv_pos.mpr har) _ _ _
      (hardShift_cone_of_future hkr.2) (hardShift_cone_of_future hkr.1.2.1)
      (future_total_of_massShell hkr.1.1)]
    simp only [hardShiftTransport, spinVector, hnr]
  have hcoord (m : Fin 2) (s t : Axis) :
      Tendsto (fun r => spinVector c (k r) i m (z r).1 (z r).2 s t) d
        (𝓝 (if s = t then 1 else 0)) := by
    have h := (PiLp.continuous_apply 2 _ t).continuousAt.tendsto.comp (hvec m s)
    simpa only [Function.comp_def, axis_apply, eq_comm] using h
  have hentry (m : Fin 2) (s t : Component) :
      Tendsto (fun r => spinEntry c (k r) i m (z r).1 (z r).2 s t) d
        (𝓝 (if s = t then 1 else 0)) := by
    rcases s with ⟨s₁, s₂⟩ | ⟨⟩ <;> rcases t with ⟨t₁, t₂⟩ | ⟨⟩
    · by_cases h₁ : s₁ = t₁ <;> by_cases h₂ : s₂ = t₂ <;>
        simpa [spinEntry, h₁, h₂] using (hcoord m s₁ t₁).mul (hcoord m s₂ t₂)
    · simpa [spinEntry] using (tendsto_const_nhds (x := (0 : ℝ)) (f := d))
    · simpa [spinEntry] using (tendsto_const_nhds (x := (0 : ℝ)) (f := d))
    · simpa [spinEntry] using (tendsto_const_nhds (x := (1 : ℝ)) (f := d))
  have hcoeff (s : Spins 2) :
      Tendsto (fun r => ((∏ m : Fin 2, spinEntry c (k r) i m (z r).1 (z r).2
        (s m) (j m) : ℝ) : ℂ)) d (𝓝 (if s = j then 1 else 0)) := by
    have hprod := tendsto_finsetProd Finset.univ (fun m _ => hentry m (s m) (j m))
    have hdelta : (∏ m : Fin 2, if s m = j m then (1 : ℝ) else 0) = if s = j then 1 else 0 := by
      simp [Fintype.prod_ite_zero, funext_iff]
    rw [hdelta] at hprod
    simpa [Function.comp_def, apply_ite] using (Complex.continuous_ofReal.tendsto _).comp hprod
  simpa [ite_mul] using tendsto_finsetSum Finset.univ (fun s _ => (hcoeff s).mul (hu s))

end QG.Scalar.Scattering
