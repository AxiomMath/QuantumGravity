import QG.Scalar.Scattering.DatedPackets.DatedGapPhysical
import QG.Scalar.Scattering.DatedPackets.DatedGapIntertwine
import QG.Scalar.Scattering.DatedPackets.DatedGapCompression

/-! Work with a *single* compression of a physical colour, valid at
every count through a chosen degree. Pull the common leg projection
through each spectator lift before removing it on low-energy vectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {i : Fin 2} {U : ℕ → Op x.H} {G : Spectrum x.H}

open private clusterPowerOutside clusterPowerLegCut clusterPowerLegCut_commute
  clusterPowerLegCut_expVec from QG.Scalar.Scattering.Clustering.ClusterPowerDense

private theorem power_leg_fixed {R : ℝ} {f : Amp} (hf : Amplitude f)
    (hs : ∀ k, R < ‖k‖ → f k = 0) (a : ℕ) :
    datedFlightLegCut S R (datedGapPower S a f) = datedGapPower S a f := by
  have h : (clusterPowerOutside R)ᶜ.indicator f = f := by
    ext k i
    by_cases hk : k ∈ clusterPowerOutside R
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hk), hs k hk]
    · rw [indicator_of_mem (mem_compl hk)]
  rw [datedFlightLegCut, datedGapPower, clusterPowerLegCut_commute,
    clusterPowerLegCut_expVec S R hf, h]

/-- One bounded representative of the generator on a common energy
interval and all counts up to two more than the spectator budget. -/
structure DatedGapModel (x : Realized c) (S : Sectors x.H) (G : Spectrum x.H)
    (M : ℕ) (E : ℝ) (B : Op x.H) : Prop where
  graph : ∀ v, v ∈ orderedLow S (2+M) → boundedEnergy x E v → Graph G.operator v (B v)
  up : ∀ m ≤ M, ∀ v, boundedEnergy x E v → orderedCount S (1+m) v = v →
    orderedCount S (2+m) (B v) = datedGapBlock S m B v
  down : ∀ m ≤ M, ∀ v, boundedEnergy x E v → orderedCount S (2+m) v = v →
    orderedCount S (1+m) (B v) = (datedGapBlock S m B).adjoint v

private theorem model_entries (p : Packets x) (hF : x.F = S.fock c.hbar) {R : ℝ} (hR : 0 ≤ R)
    (m : ℕ) (B : Op x.H) (hb : DatedGapLiftOnBall S m R B B)
    (hcomm : ∀ v, datedFlightLegCut S R (B v) = B (datedFlightLegCut S R v))
    (hsym : ∀ u v, datedFlightLegCut S R u = u → datedFlightLegCut S R v = v →
      orderedCount S (2+m) u = u → orderedCount S (1+m) v = v → ⟪u,B v⟫_ℂ = ⟪B u,v⟫_ℂ) :
    ∀ v, datedFlightLegCut S R v = v →
    (orderedCount S (1+m) v = v →
      orderedCount S (2+m) (B v) = datedGapBlock S m B v) ∧
    (orderedCount S (2+m) v = v →
      orderedCount S (1+m) (B v) = (datedGapBlock S m B).adjoint v) := by
  let P := datedFlightLegCut S R
  have hp : P.adjoint = P := (datedFlight_leg_cut p S hF hR).1
  have hi (v) : P (P v) = P v := (datedFlight_leg_cut p S hF hR).2.1 v
  have hc (n) (v) : P (orderedCount S n v) = orderedCount S n (P v) :=
    clusterPowerLegCut_commute S R n v
  have hmove (v w) (hv : P v = v) (hw : P w = w)
      (he : ∀ u, P u = u → ⟪u,v⟫_ℂ = ⟪u,w⟫_ℂ) : v = w := by
    apply ext_inner_left ℂ
    intro u
    have h := he (P u) (hi u)
    rw [← P.adjoint_inner_right, ← P.adjoint_inner_right, hp, hv, hw] at h
    exact h
  obtain ⟨hup,hdown⟩ := datedGap_intertwine p S hF hR m B hcomm
  intro v hv
  have hvB : P (B v) = B v := (hcomm v).trans (congrArg B hv)
  have hvfix (k) : P (orderedCount S k (B v)) = orderedCount S k (B v) := by
    rw [hc, hvB]
  constructor
  · intro hn
    refine hmove _ _ (hvfix _) ((hup v).trans (congrArg _ hv)) ?_
    intro u hu
    have h := datedGap_block p S hF hR m B B hb hu hv
    rwa [hn, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint] at h
  · intro hn
    refine hmove _ _ (hvfix _) ((hdown v).trans (congrArg _ hv)) ?_
    intro u hu
    have h := datedGap_block p S hF hR m B B hb hv hu
    have hpu : datedFlightLegCut S R (orderedCount S (1+m) u) = orderedCount S (1+m) u :=
      (hc _ u).trans (congrArg _ hu)
    have hnu : orderedCount S (1+m) (orderedCount S (1+m) u) = orderedCount S (1+m) u := by
      rw [orderedCount_count, ite_eq_left rfl]
    rw [hn, hsym _ _ hv hpu hn hnu] at h
    rw [← (orderedCount S (1+m)).adjoint_inner_left, orderedCount_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h

end QG.Scalar.Scattering
