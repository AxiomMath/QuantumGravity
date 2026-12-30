import QG.Scalar.Dynamics.Einstein.Transport.OrbitObservation

/-! `sp:II:dy:selected`. The same preselected positions test the labels reached by the
actual marked family. Subsequence closure retains the earlier choices when splitting at a
later clock. -/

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
open QG.Scalar.Geometry (AmpCore tangentId)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}
variable {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

structure OrbitReach (A : Shear c) (w : Windows) (U : Set History)
    (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop where
  zero : ∀ {L}, Tendsto L atTop atTop → (∀ n, 0 < L n) → P L (fun _ => 0)
  subseq : ∀ {L q} {φ : ℕ → ℕ}, P L q → StrictMono φ → P (L ∘ φ) (q ∘ φ)
  kick : ∀ {L : ℕ → ℝ} {d h : ℕ → History} {i : ℕ} {y : ℕ → Amp},
    Tendsto L atTop atTop → (∀ n, 0 < L n) →
    (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) → (∀ n, i < (h n).length) →
    P L (fun n => toAmp c (y n)) → BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n)) →
    P L (fun n => scaleKickCentre A (L n)
      (toAmp c (y n + energyData c ((h n)[i]?.getD (0,0)).1)))
  undo : ∀ {L q}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
    P L q → BroadEntry c L (fun _ => 1) q →
    P L (fun n => toAmp c (toEnergy c (responseUndo A (L n) (q n))))
  free : ∀ {L q}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
    P L q → BroadEntry c L (fun _ => 1) q → OrbitFreeRange c w L q →
    ∀ s : ℕ → ℝ, (∃ B : ℝ, ∀ᶠ n in atTop, |s n| ≤ B) →
    P L (fun n => freeFlight (s n) (q n))

/-- The remaining high clock test concerns nonzero moving dates.
The date limit may itself be zero. -/
def OrbitActiveClock (e : Canonical.Background X) (f : Factors X) (A : Shear c)
    (S : Sectors X.H) (w : Windows) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {L s : ℕ → ℝ} {q : ℕ → Amp} {u : Amp} {t : ℝ}, Tendsto L atTop atTop →
    ∀ hl : ∀ n, 0 < L n, P L q → BroadEntry c L (fun _ => 1) q → OrbitActiveRange c w L q →
    Tendsto s atTop (𝓝 t) → (∀ᶠ n in atTop, s n ≠ 0) →
    AmpCore c u → xNorm 6 u ≤ e.small → |t| * xNorm 6 u ≤ e.time →
    (∀ m, Tendsto (fun n => xNorm m (toEnergy c (responseUndo A (L n) (q n)) - u))
      atTop (𝓝 0)) →
    (xNorm 6 u = 0 → ∀ m, Tendsto (fun n => xNorm m (toEnergy c (q n))) atTop (𝓝 0)) →
    (0 < xNorm 6 u → OrbitGap c q) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (p : ℕ → Amp) (W : ℕ → Tangent),
      P (L ∘ φ) p ∧ OrbitHighFlight e f A S (L := L ∘ φ) (fun n => hl (φ n))
        (s ∘ φ) (q ∘ φ) p W u t

theorem OrbitActiveRange.flight (active : OrbitActiveRange c w L q)
    (clock : OrbitActiveClock e f A S w P) (transport : OrbitTransport e T)
    (reach : OrbitReach A w U P)
    (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (hL : Tendsto L atTop atTop) (b : OrbitRestart e U L d h i a u t)
    (start : OrbitStart f A S hl a q R) (hq : P L q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (p : ℕ → Amp) (W : ℕ → Tangent),
      P (L ∘ φ) p ∧ OrbitHighFlight e f A S (L := L ∘ φ) (fun n => hl (φ n))
        (fun n => waitTime (h (φ n)) i) (q ∘ φ) p W u t := by
  have hCore := orbit_limit_core b.fit.fitted start.input b.smooth (b.close 2)
  have hLimit := start.physical hL b
  by_cases hn : ∀ᶠ n in atTop, waitTime (h n) i ≠ 0
  · exact clock hL hl hq start.entry active b.date hn hCore b.size b.time hLimit
      (start.vanishing w hL b) (fun hu => start.gap hF hOrder w hL b hu start.entry
        (orbit_stationary_cut f S hL q) b.smooth (hLimit 2))
  have often : ∃ᶠ n in atTop, waitTime (h n) i = 0 :=
    (not_eventually.mp hn).mono fun _ hv => not_not.mp hv
  obtain ⟨φ,hφ,hZero⟩ := extraction_of_frequently_atTop often
  have he : (fun n => waitTime (h (φ n)) i) = (fun _ => 0) := funext hZero
  have ht : t = 0 := tendsto_nhds_unique (b.date.comp hφ.tendsto_atTop)
    (tendsto_const_nhds.congr fun n => (hZero n).symm)
  refine ⟨φ,hφ,q ∘ φ,fun _ => tangentId,reach.subseq hq hφ,?_⟩
  rw [he,ht]
  exact orbit_stationary_flight f S A (hL.comp hφ.tendsto_atTop) (fun n => hl (φ n))
    transport (start.entry.subseq hφ.tendsto_atTop) hCore b.size ((hLimit 2).comp hφ.tendsto_atTop)

theorem OrbitFreeRange.subseq (hFree : OrbitFreeRange c w L q) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OrbitFreeRange c w (L ∘ φ) (q ∘ φ) :=
  hFree.imp (fun h => h.comp hφ.tendsto_atTop) (fun h => hφ.tendsto_atTop.eventually h)

end QG.Scalar.Dynamics.Einstein
