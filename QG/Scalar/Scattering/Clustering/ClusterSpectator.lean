import QG.Scalar.Scattering.Products.OrderedPower
import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Scalar.Scattering.Clustering.NoSpectators

/-! Exact spectator factorization of a lifted coherent-power entry. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private ae_wave_append_dilate from QG.Scalar.Scattering.PhaseSpace.Spectator
open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem cluster_power_inner_sector (S : Sectors H) {g f : Amp}
    (hg : Amplitude g) (hf : Amplitude f) (n : ℕ) :
    ⟪orderedCount S n (S.expVec g), orderedCount S n (S.expVec f)⟫_ℂ =
      sectorInner (exponentialSector g n) (exponentialSector f n) := by
  rw [← (S.inner (orderedCount S n (S.expVec g)) (orderedCount S n (S.expVec f))).tsum_eq,
    tsum_eq_single n]
  · exact sectorInner_congr ((orderedCount_wave_same S n _).trans (S.exponential hg n))
      ((orderedCount_wave_same S n _).trans (S.exponential hf n))
  · intro m hm
    apply integral_eq_zero_of_ae
    filter_upwards [orderedCount_wave_other S hm (S.expVec g)] with k hk
    simp [hk]

/-- The exact homogeneous coherent pairing has its exponential-series
factorial normalization. -/
theorem cluster_power_inner (S : Sectors H) {g f : Amp}
    (hg : Amplitude g) (hf : Amplitude f) (n : ℕ) :
    ⟪orderedCount S n (S.expVec g), orderedCount S n (S.expVec f)⟫_ℂ =
      pairAmp g f ^ n / n.factorial := by
  rw [cluster_power_inner_sector S hg hf, exponential_inner]

private def clusterSpectator_weight (r n : ℕ) : ℝ :=
  Real.sqrt r.factorial * Real.sqrt n.factorial / Real.sqrt (r+n).factorial

private theorem clusterSpectator_root_pos (n : ℕ) : 0 < Real.sqrt (n.factorial : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)

private theorem clusterSpectator_append (f : Amp) {r n : ℕ} (p : Shell r) (k : Shell n)
    (j : Spins r) (i : Spins n) :
    exponentialSector f (r+n) (Fin.append p k) (Fin.append j i) =
      (clusterSpectator_weight r n : ℂ) * exponentialSector f n k i * exponentialSector f r p j := by
  simp only [exponentialSector, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    clusterSpectator_weight, Complex.ofReal_mul, Complex.ofReal_div]
  have hNe (m : ℕ) : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (clusterSpectator_root_pos m).ne'
  field_simp [hNe]

private theorem clusterSpectator_wave (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Amplitude f) {r n : ℕ} (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume,
      spectator (r := r) x (orderedCount S (r+n) (S.expVec f)) k i =ᵐ[volume]
        ((clusterSpectator_weight r n : ℂ) * exponentialSector f n k i) •
          invariant c (exponentialSector f r) := by
  have hw : x.F.wave (r+n) (orderedCount S (r+n) (S.expVec f)) =ᵐ[volume]
      exponentialSector f (r+n) := by
    rw [hF]
    exact (orderedCount_wave_same S (r+n) _).trans (S.exponential hf (r+n))
  filter_upwards [ae_wave_append_dilate c hw] with k hk
  filter_upwards [hk] with p hp
  funext j
  simp only [spectator, invariant, hp, Pi.smul_apply, smul_eq_mul, clusterSpectator_append]
  ring

private theorem clusterSpectator_no_spectators (p : Packets x) (M : BlockLaw)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u v : x.H.E) :
    lifted p M r s 0 u v =
      ∫ z, contraction (M r s) (invariant c (x.F.wave r u))
        (invariant c (x.F.wave s v)) z ∂p.measure r s := by
  have hnorm : Real.sqrt (r.factorial * s.factorial : ℝ) ≠ 0 := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ r.factorial)]
    exact mul_ne_zero (clusterSpectator_root_pos r).ne' (clusterSpectator_root_pos s).ne'
  simp only [lifted, ite_eq_left (And.intro hr hs), Nat.add_zero, Nat.factorial_zero, Nat.cast_one,
    one_mul, div_self hnorm, Complex.ofReal_one]
  rw [Fintype.sum_eq_single (Fin.elim0 : Spins 0) (fun _ hi => (hi (Subsingleton.elim _ _)).elim),
    Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0), integral_dirac]
  simp only [spectator, append_empty]
  rfl

private theorem clusterSpectator_coherent_base (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (p : Packets x) (M : BlockLaw) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    lifted p M r s 0 (orderedCount S r (S.expVec f)) (orderedCount S s (S.expVec g)) =
      ∫ z, contraction (M r s) (invariant c (exponentialSector f r))
        (invariant c (exponentialSector g s)) z ∂p.measure r s := by
  rw [clusterSpectator_no_spectators p M hr hs]
  have he {u : Amp} (hu : Amplitude u) (n : ℕ) :
      invariant c (x.F.wave n (orderedCount S n (S.expVec u))) =ᵐ[volume]
        invariant c (exponentialSector u n) := by
    rw [hF]
    have hWave := (orderedCount_wave_same S n _).trans (S.exponential hu n)
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
      (inv_ne_zero c.quantum.ne')).ae hWave] with k hk
    funext i
    change (jac c k : ℂ) * S.wave n (orderedCount S n (S.expVec u)) (c.hbar⁻¹ • k) i =
      (jac c k : ℂ) * exponentialSector u n (c.hbar⁻¹ • k) i
    rw [hk]
  have hμ := p.coarea r s hr hs
  obtain ⟨hπ, hρ⟩ := ae_shell_projections hμ (local_marginals hμ)
  apply integral_congr_ae
  filter_upwards [hπ.ae (he hf r), hρ.ae (he hg s)] with z hL hR
  simp only [contraction, hL, hR]

private theorem clusterSpectator_weight_cancel (r s n : ℕ) :
    (Real.sqrt ((r+n).factorial * (s+n).factorial : ℝ) /
        (n.factorial * Real.sqrt (r.factorial * s.factorial : ℝ))) *
      (clusterSpectator_weight s n * clusterSpectator_weight r n) = 1 := by
  have hNe (j : ℕ) : Real.sqrt (j.factorial : ℝ) ≠ 0 := (clusterSpectator_root_pos j).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  calc
    _ = Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) / n.factorial := by
      unfold clusterSpectator_weight
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (r+n).factorial),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ r.factorial)]
      field_simp [hNe, hn]
    _ = _ := by rw [Real.mul_self_sqrt (by positivity), div_self hn]

/-- An exact homogeneous lifted entry factors into the zero-spectator entry
and the homogeneous pairing of its unchanged spectator legs. -/
theorem cluster_lifted_coherent (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (p : Packets x) (M : BlockLaw) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (r s n : ℕ) :
    lifted p M r s n (orderedCount S (r+n) (S.expVec f)) (orderedCount S (s+n) (S.expVec g)) =
      lifted p M r s 0 (orderedCount S r (S.expVec f)) (orderedCount S s (S.expVec g)) *
        ⟪orderedCount S n (S.expVec g), orderedCount S n (S.expVec f)⟫_ℂ := by
  by_cases hArity : 2 ≤ r ∧ 2 ≤ s
  · rw [clusterSpectator_coherent_base S hF p M hf hg hArity.1 hArity.2,
      cluster_power_inner_sector S hg hf]
    let G := contraction (M r s) (invariant c (exponentialSector f r))
      (invariant c (exponentialSector g s))
    let B := ∫ z, G z ∂p.measure r s
    let d (i : Spins n) (k : Shell n) := conj (exponentialSector g n k i) * exponentialSector f n k i
    let κ : ℂ := (clusterSpectator_weight s n : ℂ) * clusterSpectator_weight r n
    let w : ℂ := ↑(Real.sqrt ((r+n).factorial * (s+n).factorial : ℝ) /
      (n.factorial * Real.sqrt (r.factorial * s.factorial : ℝ)))
    have hCancel : w * κ = 1 := by
      simp only [w, κ, ← Complex.ofReal_mul, clusterSpectator_weight_cancel, Complex.ofReal_one]
    have hμ := p.coarea r s hArity.1 hArity.2
    obtain ⟨hπ, hρ⟩ := ae_shell_projections hμ (local_marginals hμ)
    have hTerm (i : Spins n) :
        (∫ k, ∫ z, contraction (M r s)
          (spectator (r := r) x (orderedCount S (r+n) (S.expVec f)) k i)
          (spectator (r := s) x (orderedCount S (s+n) (S.expVec g)) k i) z ∂p.measure r s) =
          κ * (∫ k, d i k) * B := by
      have hPull : (∫ k, (κ * d i k) * B) = κ * (∫ k, d i k) * B := by
        rw [integral_mul_const, integral_const_mul]
      rw [← hPull]
      apply integral_congr_ae
      filter_upwards [clusterSpectator_wave S hF hf (r := r) i,
        clusterSpectator_wave S hF hg (r := s) i] with k hkf hkg
      rw [show (κ * d i k) * B = ∫ z, (κ * d i k) * G z ∂p.measure r s by
        rw [integral_const_mul]]
      apply integral_congr_ae
      filter_upwards [hπ.ae hkf, hρ.ae hkg] with z hz₁ hz₂
      simp only [contraction, hz₁, hz₂, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
        κ, d, G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [lifted, ite_eq_left hArity]
    change w * (∑ i, ∫ k, ∫ z, contraction (M r s)
      (spectator (r := r) x (orderedCount S (r+n) (S.expVec f)) k i)
      (spectator (r := s) x (orderedCount S (s+n) (S.expVec g)) k i) z ∂p.measure r s) =
      B * (∫ k, ∑ i, d i k)
    simp_rw [hTerm]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← integral_finsetSum]
    · calc
        _ = (w * κ) * ((∫ k, ∑ i, d i k) * B) := by ring
        _ = _ := by rw [hCancel, one_mul, mul_comm]
    · intro i _
      exact ((exponential_valid hg n).1 i).star.integrable_mul ((exponential_valid hf n).1 i)
  · simp [lifted, hArity]

end QG.Scalar.Scattering
