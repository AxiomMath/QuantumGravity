import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingTerm

/-! Pass equality on meeting windows and the common supports through
the physical masked series. The actual count cutoff can exceed the
quadratic count of the input, including the order-four opening cut. -/

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A single masked operator gives the action of every meeting row. -/
theorem newton_meeting_series {c : Constants} {N q j₀ : ℕ} {ε Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B)
    {H : Bool → ℕ → ℕ → Op completedHilbert}
    (masked : ∀ b j, NewtonColourAt Z.window U (B j) (newtonRawKeep Z.window.d b j)
      (fun m => H b m j)) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ (b : Bool) {k : ℕ}, k % 2 = (if b then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
        (r j)^(2/3:ℝ) ≤ (2:ℝ)^(k*k) → (r j')^(2/3:ℝ) ≤ (2:ℝ)^(k*k) →
      ∀ {n : ℕ} {v : completedHilbert.E}, (n:ℝ)+1 ≤ K*d^2 → finiteCount (base c) n v →
        (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 3) v = v → QG.Scalar.Laboratory.newtonLocalVacuum k v = v →
      ∀ {m : ℕ}, n ≤ m →
        let y := H b m j v
        y = H b m j' v ∧ finiteCount (base c) (n+1) y ∧
          (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 4) y = y ∧ QG.Scalar.Laboratory.newtonLocalVacuum k y = y := by
  filter_upwards [newton_meeting_term Z hU masks profiles hK] with d compare
  intro j j' hj hj' b k hk hCap hs hs' n v hn hv hBand hVac m hnm y
  let cut : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
  have hCut : cut v = v := finiteCount_mono hnm hv
  let P (l : ℕ) : Op completedHilbert := (base c).F.energy.P (Iic (l : ℝ))
  let value (u l : ℕ) := (P l * H b m u * P l) v
  let term (u l i : ℕ) :=
    if newtonRawKeep Z.window.d b u i then
      B u i (Z.window.datedShell completedSectors (U l) i (B u i v))
    else 0
  have sum (u l : ℕ) : HasSum (term u l) (value u l) := by
    have h := (masked b u).window l (Nat.cast_nonneg _) m
    unfold NewtonColourWindowSum at h
    have applied := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum h
    refine applied.congr_fun fun i => ?_
    change term u l i = (if newtonRawKeep Z.window.d b u i then
      B u i * Z.window.datedShell completedSectors (U l) i * B u i * cut else 0) v
    by_cases hi : newtonRawKeep Z.window.d b u i
    · simp only [term, ite_eq_left hi, mul_apply_eq_comp, hCut]
    · simp only [term, ite_eq_right hi, zero_apply]
  have step (l i : ℕ) := compare j j' hj hj' b hk hCap hs hs' hn hv hBand hVac
    l (Nat.cast_nonneg _) i
  have lim (u : ℕ) : Tendsto (value u) atTop (𝓝 (H b m u v)) := (masked b u).strong m v
  have fixed (Q : Op completedHilbert) (hQ : ∀ l i, Q (term j l i) = term j l i) :
      Q y = y := by
    apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp (lim j))
    refine (lim j).congr fun l => ?_
    exact (sum j l).unique ((Q.hasSum (sum j l)).congr_fun fun i => (hQ l i).symm)
  refine ⟨?_, fixed _ (fun l i => (step l i).2.1),
    fixed _ (fun l i => (step l i).2.2.1), fixed _ (fun l i => (step l i).2.2.2)⟩
  refine tendsto_nhds_unique (lim j) ((lim j').congr fun l => ?_)
  exact ((sum j l).unique ((sum j' l).congr_fun fun i => (step l i).1)).symm

end QG.Scalar.Fields
