import QG.Scalar.Scattering.Radial.CollisionSupportTransfer
import QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Radial.FockSectorStrong

/-! Reachable momentum support for the two directions of the gated hard shift. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.HardShift

open private gatedShiftBlock hardShiftGatedRaising_series
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private spectator_of_wave_support momentumMask_inner momentumMask_supported
  from QG.Scalar.Scattering.Radial.CollisionSupportTransfer
open private activePermutation append_comp_activePermutation
  from QG.Scalar.Scattering.Shifts.HardShiftSpectatorDomain
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem softShift_supported_cut {P : ∀ n, Set (Shell n)} {u : x.H.E}
    (hu : CollisionWaveSupported x P u) (N : ℕ) :
    CollisionWaveSupported x P (LowerClock.cut x B N u) := by
  intro n
  filter_upwards [LowerClock.cut_wave x B N n u, hu n] with k hcut hsrc hne
  apply hsrc
  intro hz
  apply hne
  rw [hcut, hz, ite_self]

private theorem softShift_supported_free {P : ∀ n, Set (Shell n)} {u : x.H.E}
    (hu : CollisionWaveSupported x P u) (t : ℝ) :
    CollisionWaveSupported x P (x.F.free t u) := by
  intro n
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) n u, hu n]
    with k hphase hsrc hne
  apply hsrc
  intro hz
  apply hne
  change x.F.wave n (x.F.free t u) k = _ at hphase
  rw [hphase, hz, smul_zero]

private theorem softShift_supported_of_test {Q : ∀ n, Set (Shell n)}
    (hq : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ Q n ↔ k ∈ Q n)
    (hm : ∀ n, MeasurableSet (Q n)) {y : x.H.E}
    (hTest : ∀ v : x.H.E, CollisionWaveSupported x (fun n => (Q n)ᶜ) v → ⟪v, y⟫_ℂ = 0) :
    CollisionWaveSupported x Q y := by
  let R (n : ℕ) := (Q n)ᶜ
  have hR (n : ℕ) : MeasurableSet (R n) := (hm n).compl
  have hPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) k : k ∘ σ ∈ R n ↔ k ∈ R n :=
    not_congr (hq n σ k)
  obtain ⟨z, hz⟩ := exists_collisionMomentumMask R hR hPerm y
  have hzZero : z = 0 := by
    apply ext_inner_left ℂ
    intro v
    obtain ⟨w, hw⟩ := exists_collisionMomentumMask R hR hPerm v
    rw [momentumMask_inner hw hz, hTest w (momentumMask_supported hw), inner_zero_right]
  intro n
  have hzWave : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [fockSectorCoordinates, zero_smul] using (fockSectorCoordinates x.F).wave_smul n 0 0
  filter_upwards [hz n, hzWave] with k hk h0 hne
  by_contra hOutside
  have hmem : k ∈ R n := hOutside
  rw [indicator_of_mem hmem, hzZero, h0] at hk
  exact hne hk.symm

private theorem softShift_section_indicator {n : ℕ} {P : Set (Shell n)} {f : Sector n}
    (h : ∀ᵐ k ∂volume, f k ≠ 0 → k ∈ P) :
    f =ᵐ[volume] P.indicator f := by
  filter_upwards [h] with k hk
  by_cases hmem : k ∈ P
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem]
    exact not_ne_iff.mp (mt hk hmem)

private theorem softShift_shiftPair_zero (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {P : Set (Shell 2)} {R : Set (Shell 3)}
    (hR : ∀ (σ : Equiv.Perm (Fin 3)) k, k ∘ σ ∈ R ↔ k ∈ R)
    (hApart : ∀ k : Shell 3, massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      ∀ (i : Fin 2) (z : Sample), activeSample k z → incoming c k i z.1 z.2 ∈ P → k ∉ R)
    {f : Sector 2} {g : Sector 3} (hf : ∀ᵐ k ∂volume, f k ≠ 0 → k ∈ P)
    (hg : ∀ᵐ k ∂volume, g k ≠ 0 → k ∈ R) :
    LowerClock.shiftPair (hardShiftData c hB hb) f g = 0 := by
  let d := hardShiftData c hB hb
  rw [lowerClock_shiftPair_congr d (softShift_section_indicator hf) (softShift_section_indicator hg)]
  have hMarked (k : Shell 3) (hk : k ∈ R) (a : Spins 3) :
      HardShift.marked d (P.indicator f) k a = 0 := by
    unfold HardShift.marked
    split_ifs with hGood
    · apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      apply mul_eq_zero_of_right
      apply integral_eq_zero_of_ae
      apply Eventually.of_forall
      intro z
      unfold sample
      split_ifs with hSample
      · have hOutside : incoming c k i z.1 z.2 ∉ P :=
          fun hmem => hApart k hGood.1 hGood.2 i z hSample.1 hmem hk
        simp only [indicator_of_notMem hOutside, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      · rfl
    · rfl
  unfold LowerClock.shiftPair sectorInner
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro q
  apply Finset.sum_eq_zero
  intro a _
  by_cases hq : c.hbar • q ∈ R
  · have hRaise : HardShift.raise d (P.indicator f) (c.hbar • q) a = 0 := by
      unfold HardShift.raise symmetrize
      simp only [hMarked _ ((hR _ _).mpr hq), Finset.sum_const_zero, zero_div, mul_zero]
    simp only [cartesian, hRaise, zero_div, mul_zero]
  · simp only [cartesian, indicator_of_notMem hq, Pi.zero_apply, zero_div, map_zero, zero_mul]

private theorem softShift_raise_pairing_zero (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {P R : ∀ n, Set (Shell n)} (hR : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ R n ↔ k ∈ R n)
    (hApart : ∀ n (s : Shell n) (k : Shell 3),
      massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      ∀ (i : Fin 2) (z : Sample), activeSample k z →
        Fin.append (c.hbar⁻¹ • incoming c k i z.1 z.2) s ∈ P (2+n) →
        Fin.append (c.hbar⁻¹ • k) s ∉ R (3+n))
    {u v : x.H.E} (hu : CollisionWaveSupported x P u) (hv : CollisionWaveSupported x R v) :
    ⟪v, hardShiftGatedRaising hB hb u⟫_ℂ = 0 := by
  rw [hardShiftGatedRaising_series]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro n
  unfold gatedShiftBlock RadialForms.lifted
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro a _
  apply integral_eq_zero_of_ae
  filter_upwards [spectator_of_wave_support (softShift_supported_cut (B := B) hu (n+3)) 2 n a,
    spectator_of_wave_support (softShift_supported_cut (B := B) hv (n+3)) 3 n a]
    with s hs ht
  let P' : Set (Shell 2) := {q | Fin.append (c.hbar⁻¹ • q) s ∈ P (2+n)}
  let R' : Set (Shell 3) := {k | Fin.append (c.hbar⁻¹ • k) s ∈ R (3+n)}
  have hPerm (σ : Equiv.Perm (Fin 3)) (k : Shell 3) : k ∘ σ ∈ R' ↔ k ∈ R' := by
    change Fin.append (c.hbar⁻¹ • (k ∘ σ)) s ∈ R (3+n) ↔
      Fin.append (c.hbar⁻¹ • k) s ∈ R (3+n)
    rw [show c.hbar⁻¹ • (k ∘ σ) = (c.hbar⁻¹ • k) ∘ σ from rfl, ← append_comp_activePermutation]
    exact hR _ _ _
  exact softShift_shiftPair_zero hB hb (P := P') hPerm (hApart n s) hs ht

/-- A forward active sample sends the collision-wave support through gated raising. -/
theorem softShift_raise_reach (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {P Q : ∀ n, Set (Shell n)}
    (hq : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ Q n ↔ k ∈ Q n)
    (hm : ∀ n, MeasurableSet (Q n))
    (hmove : ∀ n (s : Shell n) (k : Shell 3),
      massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      ∀ (i : Fin 2) (z : Sample), activeSample k z →
        Fin.append (c.hbar⁻¹ • incoming c k i z.1 z.2) s ∈ P (2+n) →
        Fin.append (c.hbar⁻¹ • k) s ∈ Q (3+n))
    {u : x.H.E} (hu : CollisionWaveSupported x P u) :
    CollisionWaveSupported x Q (hardShiftGatedRaising hB hb u) := by
  apply softShift_supported_of_test hq hm
  intro v hv
  refine softShift_raise_pairing_zero hB hb (fun n σ k => not_congr (hq n σ k)) ?_ hu hv
  intro n s k hk hMask i z hz hLeft hRight
  exact hRight (hmove n s k hk hMask i z hz hLeft)

/-- The reverse active sample sends the collision-wave support through the actual adjoint. -/
theorem softShift_adjoint_reach (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {P Q : ∀ n, Set (Shell n)}
    (hp : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ P n ↔ k ∈ P n)
    (hq : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ Q n ↔ k ∈ Q n)
    (hm : ∀ n, MeasurableSet (Q n))
    (hmove : ∀ n (s : Shell n) (k : Shell 3),
      massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      ∀ (i : Fin 2) (z : Sample), activeSample k z →
        Fin.append (c.hbar⁻¹ • k) s ∈ P (3+n) →
        Fin.append (c.hbar⁻¹ • incoming c k i z.1 z.2) s ∈ Q (2+n))
    {u : x.H.E} (hu : CollisionWaveSupported x P u) :
    CollisionWaveSupported x Q ((hardShiftGatedRaising hB hb).adjoint u) := by
  apply softShift_supported_of_test hq hm
  intro v hv
  have h : ⟪u, hardShiftGatedRaising hB hb v⟫_ℂ = 0 := by
    refine softShift_raise_pairing_zero hB hb hp ?_ hv hu
    intro n s k hk hMask i z hz hLeft hRight
    exact hLeft (hmove n s k hk hMask i z hz hRight)
  rw [adjoint_inner_right, ← inner_conj_symm, h, map_zero]

/-- At any lab date, the skew shift reaches only shells connected by the
forward or reverse active sample with the same spectators. -/
theorem softShift_reach (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {P Q : ∀ n, Set (Shell n)}
    (hp : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ P n ↔ k ∈ P n)
    (hq : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ Q n ↔ k ∈ Q n)
    (hm : ∀ n, MeasurableSet (Q n))
    (hmove : ∀ n (s : Shell n) (k : Shell 3),
      massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      ∀ (i : Fin 2) (z : Sample), activeSample k z →
        let l := Fin.append (c.hbar⁻¹ • incoming c k i z.1 z.2) s
        let r := Fin.append (c.hbar⁻¹ • k) s
        (l ∈ P (2+n) → r ∈ Q (3+n)) ∧ (r ∈ P (3+n) → l ∈ Q (2+n)))
    {u : x.H.E} (hu : CollisionWaveSupported x P u) (t : ℝ) :
    CollisionWaveSupported x Q (delayFreeConjugate x (hardShiftGatedSkew hB hb) t u) := by
  rw [delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply]
  apply softShift_supported_free
  let V := x.F.free t u
  let R := hardShiftGatedRaising (x := x) hB hb
  have hFree := softShift_supported_free hu t
  have hUp := softShift_raise_reach hB hb hq hm
    (fun n s k hk hMask i z hz => (hmove n s k hk hMask i z hz).1) hFree
  have hDown := softShift_adjoint_reach hB hb hp hq hm
    (fun n s k hk hMask i z hz => (hmove n s k hk hMask i z hz).2) hFree
  intro n
  filter_upwards [fock_wave_sub x.F n (R V) (R.adjoint V), hUp n, hDown n]
    with k hSub h₁ h₂ hne
  by_contra hOutside
  exact hne (hSub.trans (by
    rw [Pi.sub_apply, not_ne_iff.mp (mt h₁ hOutside), not_ne_iff.mp (mt h₂ hOutside), sub_zero]))

end QG.Scalar.Scattering
