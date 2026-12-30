import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect

/-! A common restart and signed date for an exact marked history
and a fitted incoming sequence. The closed size and time bounds
are retained under every later extraction. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private restart_limit_size from QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}

structure OrbitRestart (e : Canonical.Background X) (U : Set History) (L : ℕ → ℝ)
    (d h : ℕ → History) (i : ℕ) (a : ℕ → Amp) (u : Amp) (t : ℝ) : Prop where
  member : ∀ n, d n ∈ U
  marked : ∀ n, Mark (d n) (h n)
  live : ∀ n, i < (h n).length
  fit : OrbitFit c L a (fun n => Canonical.restart e (h n) i)
  smooth : SmoothEnergy u
  size : xNorm 6 u ≤ e.small
  time : |t| * xNorm 6 u ≤ e.time
  exactLimit : ∀ m, Tendsto (fun n => xNorm m (Canonical.restart e (h n) i - u)) atTop (𝓝 0)
  close : ∀ m, Tendsto (fun n => xNorm m (a n - u)) atTop (𝓝 0)
  date : Tendsto (fun n => waitTime (h n) i) atTop (𝓝 t)

theorem OrbitRestart.subseq (b : OrbitRestart e U L d h i a u t) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OrbitRestart e U (L ∘ φ) (d ∘ φ) (h ∘ φ) i (a ∘ φ) u t :=
  ⟨fun n => b.member (φ n),fun n => b.marked (φ n),fun n => b.live (φ n),b.fit.subseq hφ,
    b.smooth,b.size,b.time,fun m => (b.exactLimit m).comp hφ.tendsto_atTop,
    fun m => (b.close m).comp hφ.tendsto_atTop,b.date.comp hφ.tendsto_atTop⟩

theorem orbit_restart (hs : OrbitStability e) (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hi : ∀ n, i < (h n).length)
    (ha : OrbitFit c L a (fun n => Canonical.restart e (h n) i)) :
    ∃ (φ : ℕ → ℕ) (u : Amp) (t : ℝ), StrictMono φ ∧
      OrbitRestart e U (L ∘ φ) (d ∘ φ) (h ∘ φ) i (a ∘ φ) u t := by
  obtain ⟨φ,u,t,hφ,hu,_,hr,hLimit,ht⟩ := orbit_step_limit hs hU hd hm i ha
  obtain ⟨hSize,hTime⟩ := restart_limit_size hU (fun n => hd (φ n)) (fun n => hm (φ n))
    (fun n => hi (φ n)) hu (hr 6) ht
  exact ⟨φ,u,t,hφ,fun n => hd (φ n),fun n => hm (φ n),fun n => hi (φ n),ha.subseq hφ,
    hu,hSize,hTime,hr,hLimit,ht⟩

theorem OrbitRestart.exit (b : OrbitRestart e U L d h i a u t) (hu : 0 < xNorm 6 u) :
    SmoothEnergy (e.flow u t) :=
  ((e.evolution u (xNorm 6 u) b.smooth le_rfl ⟨hu,b.size⟩).1.2 t
    (abs_le.mp ((le_div_iff₀ hu).mpr b.time))).2.1

end QG.Scalar.Dynamics.Einstein
