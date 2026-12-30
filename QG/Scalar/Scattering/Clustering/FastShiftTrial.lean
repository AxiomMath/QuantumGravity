import QG.Scalar.Scattering.Clustering.FastTwoScalars
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

/-! Exact count and spin support of the fast scalar and tensor trials. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private spinTensorCount spinTensorCount_eq_zero from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private fastFive_mem_of_smooth_ne_zero fastFive_rescaled_summand
  from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

variable {c : Constants} {x : Realized c}

private theorem fastShift_trial_waves (p : Packets x) {n : ℕ} {a : ℝ} (ha : 0 < a)
    {u : Sector n} (hu : Ordered (cartesian c u)) :
    let U := p.trial a u
    x.F.number.P {(n : ℝ)} U = U ∧
      (x.F.wave n U =ᵐ[volume] cartesian c (rescalePacket a (symmetrize u))) ∧
      ∀ m, n ≠ m → x.F.wave m U =ᵐ[volume] 0 := by
  intro U
  have hOrd := ordered_rescale c a ha u hu
  have hOther (m : ℕ) (hm : n ≠ m) : x.F.wave m U =ᵐ[volume] 0 :=
    p.others n (rescalePacket a u) hOrd m hm
  refine ⟨?_, ?_, hOther⟩
  · apply wave_extensionality x.F
    intro m
    have hCount := x.F.count {(n : ℝ)} (measurableSet_singleton _) m U
    by_cases hm : n = m
    · subst m
      change ∀ᵐ k ∂volume, x.F.wave n (x.F.number.P {(n : ℝ)} U) k = x.F.wave n U k
      simpa only [mem_singleton_iff, ite_true] using hCount
    · have hNeNat : m ≠ n := fun h => hm h.symm
      have hNe : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hNeNat
      filter_upwards [hCount, hOther m hm] with k hk hZero
      have hz : x.F.wave m U k = 0 := hZero
      simpa only [mem_singleton_iff, ite_eq_right hNe, hz] using hk
  · have hCommute : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
      funext fun k => funext (symmetrize_rescalePacket a u k)
    rw [← hCommute, fastTimed_cartesian_symmetrize]
    exact p.same n _ hOrd

private theorem fastShift_trial_summand {n : ℕ} {a : ℝ} {u : Sector n} {k : Shell n}
    {i : Spins n} (hne : cartesian c (rescalePacket a (symmetrize u)) k i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), u ((a⁻¹ • (c.hbar • k)) ∘ σ) (i ∘ σ) ≠ 0 := by
  apply fastFive_rescaled_summand
  intro hZero
  exact hne (by simp only [cartesian, hZero, zero_div])

private theorem fastShift_trial_projection_zero {m : ℕ} {W : x.H.E}
    (hZero : x.F.wave m W =ᵐ[volume] 0) :
    x.F.wave m (fastTwoScalars x W) =ᵐ[volume] 0 := by
  filter_upwards [fastTwoScalars_wave x m W, hZero] with k hk hz
  have hz' : x.F.wave m W k = 0 := hz
  rw [hk, hz']
  funext i
  simp

/-- A common positive radius floor works for the dilated tensor trials.
The number and two-scalar projections hold on the exact Fock preparations. -/
theorem fastShift_trial_pos (p : Packets x) {P : Set (Shell 2)} {Q : Set (Shell 3)}
    {F : Set (Sector 2)} {G : Set (Sector 3)} (h : Hard P Q)
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hs : ∀ u ∈ F, Canonical.ScalarPair u) (ht : ∀ v ∈ G, Canonical.TensorTriple v) :
    ∃ δ > (0 : ℝ), ∀ a > (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      let U := p.trial a u
      let V := p.trial a v
      x.F.number.P {2} U = U ∧ x.F.number.P {3} V = V ∧
        fastTwoScalars x U = U ∧ fastTwoScalars x V = 0 ∧
        ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 V k i ≠ 0 →
          ∀ j, i j ≠ sc ∧ a * δ ≤ ‖c.hbar • k j‖ := by
  obtain ⟨_, hQ, δ, hδ, _, hLegs, _⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro a ha u hu v hv U V
  obtain ⟨hNumU, hWaveU, hOtherU⟩ := fastShift_trial_waves p ha (hF.1 u hu).2.1
  obtain ⟨hNumV, hWaveV, hOtherV⟩ := fastShift_trial_waves p ha (hG.1 v hv).2.1
  have hScalar : ∀ᵐ k ∂volume, ∀ i, x.F.wave 2 U k i ≠ 0 → allScalar i := by
    filter_upwards [hWaveU] with k hk i hne
    change x.F.wave 2 (p.trial a u) k i ≠ 0 at hne
    rw [hk] at hne
    obtain ⟨σ, hσ⟩ := fastShift_trial_summand hne
    have hAll : allScalar (i ∘ σ) := by
      by_contra hBad
      exact hσ (hs u hu _ _ hBad)
    intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hAll (σ.symm j)
  have hHard : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 V k i ≠ 0 →
      ∀ j, i j ≠ sc ∧ a * δ ≤ ‖c.hbar • k j‖ := by
    filter_upwards [hWaveV] with k hk i hne
    change x.F.wave 3 (p.trial a v) k i ≠ 0 at hne
    rw [hk] at hne
    obtain ⟨σ, hσ⟩ := fastShift_trial_summand hne
    have hMem := fastFive_mem_of_smooth_ne_zero hQ.isClosed hG hv hσ
    intro j
    refine ⟨?_, ?_⟩
    · intro hj
      exact hσ (ht v hv _ _ ⟨σ.symm j, by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj⟩)
    · have hRadius : δ ≤ ‖a⁻¹ • (c.hbar • k j)‖ := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply] using
          (hLegs _ hMem).1 (σ.symm j)
      calc
        a * δ ≤ a * ‖a⁻¹ • (c.hbar • k j)‖ := mul_le_mul_of_nonneg_left hRadius ha.le
        _ = ‖a • (a⁻¹ • (c.hbar • k j))‖ := by
          rw [norm_smul a (a⁻¹ • (c.hbar • k j)), Real.norm_of_nonneg ha.le]
        _ = ‖c.hbar • k j‖ := by rw [smul_inv_smul₀ ha.ne']
  refine ⟨hNumU, hNumV, ?_, ?_, hHard⟩
  · apply wave_extensionality x.F
    intro m
    by_cases hm : 2 = m
    · subst m
      filter_upwards [fastTwoScalars_wave x 2 U, hScalar] with k hk hSpin
      rw [hk]
      funext i
      by_cases hz : x.F.wave 2 U k i = 0
      · simp [hz]
      · have hi : spinTensorCount i = 0 := (spinTensorCount_eq_zero i).mpr (hSpin i hz)
        simp [hi]
    · exact (fastShift_trial_projection_zero (hOtherU m hm)).trans (hOtherU m hm).symm
  · apply wave_extensionality x.F
    intro m
    have hZero : x.F.wave m (0 : x.H.E) =ᵐ[volume] 0 :=
      Fields.wave_zero ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ m
    refine EventuallyEq.trans ?_ hZero.symm
    by_cases hm : 3 = m
    · subst m
      filter_upwards [fastTwoScalars_wave x 3 V, hHard] with k hk hSpin
      rw [hk]
      funext i
      by_cases hz : x.F.wave 3 V k i = 0
      · simp [hz]
      · have hi : spinTensorCount i = 3 := by
          simp [spinTensorCount, fun j => (hSpin i hz j).1]
        simp [hi]
    · exact fastShift_trial_projection_zero (hOtherV m hm)

theorem fastShift_trial (p : Packets x) {P : Set (Shell 2)} {Q : Set (Shell 3)}
    {F : Set (Sector 2)} {G : Set (Sector 3)} (h : Hard P Q)
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hs : ∀ u ∈ F, Canonical.ScalarPair u) (ht : ∀ v ∈ G, Canonical.TensorTriple v) :
    ∃ δ > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      let U := p.trial a u
      let V := p.trial a v
      x.F.number.P {2} U = U ∧ x.F.number.P {3} V = V ∧
        fastTwoScalars x U = U ∧ fastTwoScalars x V = 0 ∧
        ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 V k i ≠ 0 →
          ∀ j, i j ≠ sc ∧ a * δ ≤ ‖c.hbar • k j‖ := by
  obtain ⟨δ,hδ,hall⟩ := fastShift_trial_pos p h hF hG hs ht
  exact ⟨δ,hδ,Filter.eventually_of_mem self_mem_nhdsWithin (fun a ha => hall a ha)⟩

end QG.Scalar.Scattering
