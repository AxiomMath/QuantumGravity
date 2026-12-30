import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitBoundedShear
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDirections
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryKick
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSoftSplit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSoftStep
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepLimit

/-! `sp:II:dy:fit-theorem`. A single live restart. Extract a common smooth limit and signed
date only above the soft threshold. The size and time bounds include the two closed
endpoints. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (TangentBound xNorm_nonneg xNorm_zero xNorm_add_le xNorm_eq_of_ae x_zero)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp amplitude_norm_of_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d h : ℕ → History} {y z : ℕ → Amp}

open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (regularMark)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

variable {T : History → Tangent} {f : Factors x} {A : Shear c} {S : Sectors x.H}
    {W : Windows} {i : ℕ} {a : ℕ → Amp}

theorem orbit_norm_limit {m : ℕ} {u : Amp} (hy : ∀ n, X m (y n)) (hu : X m u)
    (h : Tendsto (fun n => xNorm m (y n - u)) atTop (𝓝 0)) :
    Tendsto (fun n => xNorm m (y n)) atTop (𝓝 (xNorm m u)) := by
  have hLow := h.const_sub (xNorm m u)
  have hHigh := h.add_const (xNorm m u)
  rw [sub_zero] at hLow
  rw [zero_add] at hHigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hLow hHigh
  · intro n
    apply sub_le_iff_le_add.mpr
    simpa only [sub_sub_cancel] using xNorm_sub_le_add (hy n) (x_sub (hy n) hu)
  · intro n
    simpa only [sub_add_cancel] using xNorm_add_le (x_sub (hy n) hu) hu

private theorem restart_limit_size (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hi : ∀ n, i < (h n).length)
    {u : Amp} {t : ℝ} (hu : SmoothEnergy u)
    (hExact : Tendsto (fun n => xNorm 6 (Canonical.restart e (h n) i - u)) atTop (𝓝 0))
    (ht : Tendsto (fun n => waitTime (h n) i) atTop (𝓝 t)) :
    xNorm 6 u ≤ e.small ∧ |t| * xNorm 6 u ≤ e.time := by
  have reg (n : ℕ) := regular_restart e
    (regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)) (hi n)
  have hs := orbit_norm_limit (fun n => (reg n).1 6) (hu 6) hExact
  refine ⟨le_of_tendsto' hs (fun n => ?_),le_of_tendsto' (ht.abs.mul hs) (fun n => ?_)⟩
  · obtain ⟨_,δ,hδ,hSize,_⟩ := reg n
    exact hSize.trans hδ.2
  · obtain ⟨_,δ,hδ,hSize,hWait⟩ := reg n
    exact (mul_le_mul_of_nonneg_left hSize (abs_nonneg _)).trans ((le_div_iff₀ hδ.1).mp hWait)

/-- One physical change, signed wait and inverse change on a live
letter above the stage threshold. Only one fixed label seminorm
has a lower bound. The limiting energy may still be zero. -/
def OrbitUpperSteps (e : Canonical.Background x) (T : History → Tangent) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (W : Windows) (U : Set History) : Prop :=
  ∀ {L : ℕ → ℝ} {d h : ℕ → History} {i : ℕ} {a : ℕ → Amp},
    Tendsto L atTop atTop → ∀ hl : ∀ n, 0 < L n,
    (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) → (∀ n, i < (h n).length) →
    OrbitFit c L a (fun n => Canonical.restart e (h n) i) →
    BroadEntry c L (fun _ => 1) (fun n => toAmp c (a n)) →
    BroadEntry c L (fun _ => 1) (fun n => scaleKickCentre A (L n) (toAmp c (a n))) →
    (∃ m : ℕ, ∃ ε > (0:ℝ), ∀ n, ε ≤ normAmp (weightAmp (labelWeight m) (toAmp c (a n)))^2 *
      (1 + (W.stage (L n ^ 5) : ℝ))) →
    ∀ u t, SmoothEnergy u → xNorm 6 u ≤ e.small → |t| * xNorm 6 u ≤ e.time →
    (∀ m, Tendsto (fun n => xNorm m (Canonical.restart e (h n) i - u)) atTop (𝓝 0)) →
    (∀ m, Tendsto (fun n => xNorm m (a n - u)) atTop (𝓝 0)) →
    Tendsto (fun n => waitTime (h n) i) atTop (𝓝 t) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → Amp,
      BroadEntry c (L ∘ φ) (fun _ => 1) (fun n => toAmp c (z n)) ∧
      OrbitSuccessor e T f A S (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ) i (a ∘ φ) z

theorem orbit_step_select (he : OrbitStability e) (directions : OrbitDirections e T)
    (pair : OrbitSoftPair f A S W) (clock : SoftOrbitFlight f S W.stage)
    (hU : Canonical.GoodFamily e U) (upper : OrbitUpperSteps e T f A S W U)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hi : ∀ n, i < (h n).length)
    (ha : OrbitFit c L a (fun n => Canonical.restart e (h n) i))
    (hEntry : BroadEntry c L (fun _ => 1) (fun n => toAmp c (a n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → Amp,
      BroadEntry c (L ∘ φ) (fun _ => 1) (fun n => toAmp c (z n)) ∧
      OrbitSuccessor e T f A S (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ) i (a ∘ φ) z := by
  rcases orbit_soft_split W hL hEntry with ⟨b,hs,hStage,hb⟩ | ⟨φ,hφ,m,ε,hε,hLow⟩
  · have hSmall := hs.2.mono_right nhdsWithin_le_nhds
    have ha₀ : Tendsto (fun n => xNorm 6 (a n)) atTop (𝓝 0) :=
      ((hb.fitted hL hSmall).2.1 6).congr fun n => xNorm_eq_of_ae 6 (toEnergy_toAmp c (a n))
    have hExact : Tendsto (fun n => xNorm 6 (Canonical.restart e (h n) i)) atTop (𝓝 0) := by
      have hSum := ha₀.add (ha.close 6)
      rw [add_zero] at hSum
      refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hSum
      have hr := (regular_restart e
        (regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)) (hi n)).1
      simpa only [sub_sub_cancel] using xNorm_sub_le_add (ha.fitted.smooth n 6)
        (x_sub (ha.fitted.smooth n 6) (hr 6))
    obtain ⟨φ,hφ,z,hz,hStep⟩ := orbit_soft_step pair clock hU hd hm i hExact
      ((directions hU hd hm).2 i hExact) hs hl hStage ha.fitted hb
    exact ⟨φ,hφ,_,orbit_entry_energy (orbit_entry_unit (hSmall.comp hφ.tendsto_atTop) hz),hStep⟩
  · obtain ⟨ψ,u,t,hψ,hu,_,hExact,hFit,ht⟩ := orbit_step_limit he hU
      (fun n => hd (φ n)) (fun n => hm (φ n)) i (ha.subseq hφ)
    let χ := φ ∘ ψ
    have hχ := hφ.comp hψ
    have hL' := hL.comp hχ.tendsto_atTop
    have hEntry' := hEntry.subseq hχ.tendsto_atTop
    obtain ⟨hSize,hTime⟩ := restart_limit_size hU (fun n => hd (χ n)) (fun n => hm (χ n))
      (fun n => hi (χ n)) hu (hExact 6) ht
    obtain ⟨θ,hθ,z,hz,hStep⟩ := upper hL' (fun n => hl (χ n)) (fun n => hd (χ n))
      (fun n => hm (χ n)) (fun n => hi (χ n)) (ha.subseq hχ) hEntry'
      (orbit_bounded_shear A hL' (fun n => hl (χ n)) hEntry')
      ⟨m,ε,hε,fun n => hLow (ψ n)⟩ u t hu hSize hTime hExact hFit ht
    exact ⟨χ ∘ θ,hχ.comp hθ,z,hz,hStep⟩

end QG.Scalar.Dynamics.Einstein
