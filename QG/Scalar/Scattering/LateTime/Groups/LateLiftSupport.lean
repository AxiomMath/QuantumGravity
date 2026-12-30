import QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
import QG.Scalar.Scattering.Radial.CollisionSupportTransfer
import QG.Scalar.Scattering.LowerClock.LowerClockGate

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical

open private spectator_of_wave_support momentumMask_inner momentumMask_supported
  from QG.Scalar.Scattering.Radial.CollisionSupportTransfer
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

private theorem late_cut_supported {c : Constants} {x : Realized c} {P : ∀ j, Set (Shell j)}
    {u : x.H.E} (hu : CollisionWaveSupported x P u) (B : ℝ) (L : ℕ) :
    CollisionWaveSupported x P (LowerClock.cut x B L u) := by
  intro j
  filter_upwards [LowerClock.cut_wave x B L j u, hu j] with k hcut hsrc hne
  apply hsrc
  intro hz
  exact hne (by rw [hcut, hz, ite_self])

theorem late_lift_degree_support {c : Constants} {x : Realized c} (p : Packets x)
    {r s : ℕ} (K : KernelRS r s) (hr : 2 ≤ r) (hs : 2 ≤ s) (n : ℕ) (B : ℝ) (L : ℕ)
    {N : ℕ} {P : ∀ j, Set (Shell j)} (hP : ∀ j, IsCompact (P j)) (hN : ∀ j > N, P j = ∅)
    {u y : x.H.E} (hu : CollisionWaveSupported x P u)
    (hform : ∀ v, ⟪v,y⟫_ℂ = RadialForms.lifted x (RadialForms.entry p K) n
      (LowerClock.cut x B L u) (LowerClock.cut x B L v)) :
    CollisionWaveSupported x (degreeReachable c (r+s) N P) y := by
  let Q := degreeReachable c (r+s) N P
  let R (j : ℕ) := (Q j)ᶜ
  have hR (j : ℕ) : MeasurableSet (R j) :=
    (degreeReachable_compact (c := c) hP (r+s) N j).isClosed.measurableSet.compl
  have hPerm (j : ℕ) (σ : Equiv.Perm (Fin j)) k : k ∘ σ ∈ R j ↔ k ∈ R j :=
    not_congr (degreeReachable_perm_mem (c := c) P (r+s) N j σ k)
  have hreach (a : Shell r) (b : Shell s) (k : Shell n) (hab : total a = total b)
      (ha : Fin.append (c.hbar⁻¹ • a) k ∈ P (r+n)) :
      Fin.append (c.hbar⁻¹ • b) k ∈ Q (s+n) := by
    by_cases hcount : r+n ≤ N
    · exact degreeReachable_intro hr hs rfl hcount hab ha
    · rw [hN (r+n) (by omega)] at ha
      exact (notMem_empty _ ha).elim
  let U := LowerClock.cut x B L u
  have hU : CollisionWaveSupported x P U := late_cut_supported hu B L
  have htest (w : x.H.E) (hw : CollisionWaveSupported x R w) : ⟪w,y⟫_ℂ = 0 := by
    let V := LowerClock.cut x B L w
    have hV : CollisionWaveSupported x R V := late_cut_supported hw B L
    have hμ := p.coarea r s hr hs
    obtain ⟨hleft, hright⟩ := ae_shell_projections hμ (local_marginals hμ)
    rw [hform w]
    change RadialForms.lifted x (RadialForms.entry p K) n U V = 0
    unfold RadialForms.lifted RadialForms.entry
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    filter_upwards [spectator_of_wave_support hU r n i, spectator_of_wave_support hV s n i]
      with k hUk hVk
    apply integral_eq_zero_of_ae
    filter_upwards [hμ.1, hleft.ae hUk, hright.ae hVk] with z hz hu' hv'
    by_cases hIn : spectator x U k i z.1 = 0
    · simp [contraction, hIn]
    by_cases hOut : spectator x V k i z.2 = 0
    · simp [contraction, hOut]
    exact ((hv' hOut) (hreach z.1 z.2 k hz.2.2 (hu' hIn))).elim
  obtain ⟨z, hz⟩ := exists_collisionMomentumMask R hR hPerm y
  have hzero : z = 0 := by
    apply ext_inner_left ℂ
    intro v
    obtain ⟨w, hw⟩ := exists_collisionMomentumMask R hR hPerm v
    rw [momentumMask_inner hw hz, htest w (momentumMask_supported hw), inner_zero_right]
  intro j
  have hz₀ : x.F.wave j 0 =ᵐ[volume] 0 := by
    simpa only [fockSectorCoordinates, zero_smul] using (fockSectorCoordinates x.F).wave_smul j 0 0
  filter_upwards [hz j, hz₀] with k hk h0 hne
  by_contra hnot
  have hmem : k ∈ R j := hnot
  rw [indicator_of_mem hmem, hzero, h0] at hk
  exact hne hk.symm

end QG.Scalar.Scattering
