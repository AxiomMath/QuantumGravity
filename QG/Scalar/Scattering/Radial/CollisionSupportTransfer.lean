import QG.Scalar.Scattering.SoftLimits.Packets.HardLift
import QG.Scalar.Scattering.LowerClock.LiftCoreForm
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Support transfer under a conserving collision form, with a measurable
momentum mask built directly in the physical Fock representation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {c : Constants} {x : Realized c}

/-- Support in Cartesian Fock coordinates, sector by sector. -/
def CollisionWaveSupported (x : Realized c) (P : ∀ n, Set (Shell n)) (u : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂(volume : Measure (Shell n)), x.F.wave n u k ≠ 0 → k ∈ P n

private theorem symmetricSector_indicator {n : ℕ} {P : Set (Shell n)} {f : Sector n}
    (hP : MeasurableSet P)
    (hPerm : ∀ (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ P ↔ k ∈ P)
    (hf : SymmetricSector f) :
    SymmetricSector (P.indicator f) := by
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · convert (hf.1 i).indicator hP.nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ P <;> simp [hk]
  · filter_upwards [hf.2.1 σ] with k hk i
    by_cases h : k ∈ P
    · simpa only [indicator_of_mem h, indicator_of_mem ((hPerm σ k).mpr h)] using hk i
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hPerm σ k).mp h)]
      rfl
  · filter_upwards [hf.2.2] with k hk i j
    by_cases h : k ∈ P
    · simpa only [indicator_of_mem h] using hk i j
    · simp [indicator_of_notMem h, Screen]

/-- The physical Fock space contains the wave obtained by a measurable
symmetric multiplication mask on each sector. -/
theorem exists_collisionMomentumMask (P : ∀ n, Set (Shell n))
    (hP : ∀ n, MeasurableSet (P n))
    (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ P n ↔ k ∈ P n) (u : x.H.E) :
    ∃ v : x.H.E, ∀ n, x.F.wave n v =ᵐ[volume] (P n).indicator (x.F.wave n u) := by
  let f (n : ℕ) := (P n).indicator (x.F.wave n u)
  have hf (n : ℕ) : SymmetricSector (f n) :=
    symmetricSector_indicator (hP n) (hPerm n) (x.F.valid n u)
  have hi (n : ℕ) : (sectorInner (f n) (f n)).re ≤
      (sectorInner (x.F.wave n u) (x.F.wave n u)).re := by
    rw [sectorInner_diag_re, sectorInner_diag_re]
    apply integral_mono
    · exact integrable_finsetSum _ fun i _ => ((hf n).1 i).integrable_norm_pow (p := 2) (by decide)
    · exact integrable_finsetSum _ fun i _ => ((x.F.valid n u).1 i).integrable_norm_pow (p := 2) (by decide)
    intro k
    by_cases hk : k ∈ P n
    · simp [f, hk]
    · simp only [f, indicator_of_notMem hk, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  exact x.F.full f hf ((fock_sector_diagonal_hasSum x.F u).summable.of_nonneg_of_le
    (fun n => sectorInner_diag_nonneg (f n)) hi)

private theorem momentumMask_core {P : ∀ n, Set (Shell n)} {u v : x.H.E}
    (h : ∀ n, x.F.wave n v =ᵐ[volume] (P n).indicator (x.F.wave n u))
    (hu : u ∈ collisionCore x) :
    v ∈ collisionCore x := by
  obtain ⟨N, D, hD, hN⟩ := hu
  refine ⟨N, D, (boundedEnergy_iff _ _).2 (fun n => ?_),
    (finiteCount_iff _ _).2 (fun n hn => ?_)⟩
  · filter_upwards [h n, (boundedEnergy_iff _ _).1 hD n] with k hk hzero hDk
    rw [hk]
    simp [indicator_apply, hzero hDk]
  · filter_upwards [h n, (finiteCount_iff _ _).1 hN n hn] with k hk hzero
    rw [hk]
    simp [indicator_apply, hzero]

private theorem momentumMask_inner {P : ∀ n, Set (Shell n)} {u y v w : x.H.E}
    (hv : ∀ n, x.F.wave n v =ᵐ[volume] (P n).indicator (x.F.wave n u))
    (hw : ∀ n, x.F.wave n w =ᵐ[volume] (P n).indicator (x.F.wave n y)) :
    ⟪u, w⟫_ℂ = ⟪v, y⟫_ℂ := by
  have he : (fun n => sectorInner (x.F.wave n u) (x.F.wave n w)) =
      fun n => sectorInner (x.F.wave n v) (x.F.wave n y) := by
    funext n
    unfold sectorInner
    apply integral_congr_ae
    filter_upwards [hv n, hw n] with k hk hl
    by_cases h : k ∈ P n <;> simp [hk, hl, h]
  exact (he ▸ x.F.inner u w).unique (x.F.inner v y)

private theorem momentumMask_supported {P : ∀ n, Set (Shell n)} {u v : x.H.E}
    (h : ∀ n, x.F.wave n v =ᵐ[volume] (P n).indicator (x.F.wave n u)) :
    CollisionWaveSupported x P v := by
  intro n
  filter_upwards [h n] with k hk hne
  by_contra hnot
  exact hne (hk.trans (indicator_of_notMem hnot _))

private theorem spectator_of_wave_support {P : ∀ n, Set (Shell n)} {u : x.H.E}
    (hu : CollisionWaveSupported x P u) (r n : ℕ) (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ q : Shell r ∂volume,
      spectator (r := r) x u k i q ≠ 0 → Fin.append (c.hbar⁻¹ • q) k ∈ P (r+n) := by
  have hprod : ∀ᵐ z : Shell r × Shell n ∂(volume : Measure (Shell r)).prod volume,
      x.F.wave (r+n) u (Fin.append z.1 z.2) ≠ 0 → Fin.append z.1 z.2 ∈ P (r+n) :=
    (fin_append_volume_preserving (V := Space3) r n).quasiMeasurePreserving.ae (hu (r+n))
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  refine (Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hprod)).mono fun k hk => ?_
  have hdilated := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')).ae hk
  filter_upwards [hdilated] with q hq hne
  apply hq
  intro hzero
  change x.F.wave (r+n) u (Fin.append (c.hbar⁻¹ • q) k) = 0 at hzero
  apply hne
  funext j
  change (jac c q : ℂ) * x.F.wave (r+n) u (Fin.append (c.hbar⁻¹ • q) k) (Fin.append j i) = 0
  rw [hzero]
  exact mul_zero _

/-- If every conserved active block leads from the input support into the
target support, its pairing with the complementary support is zero. -/
theorem lifted_zero_of_disjoint_reachable (p : Packets x) (M : BlockLaw)
    {P Q : ∀ n, Set (Shell n)} {u v : x.H.E}
    (hu : CollisionWaveSupported x P u) (hv : CollisionWaveSupported x (fun n => (Q n)ᶜ) v)
    (hmove : ∀ r s n, 2 ≤ r → 2 ≤ s → M r s ≠ 0 →
      ∀ (a : Shell r) (b : Shell s) (k : Shell n), total a = total b →
        Fin.append (c.hbar⁻¹ • a) k ∈ P (r+n) → Fin.append (c.hbar⁻¹ • b) k ∈ Q (s+n))
    (r s n : ℕ) : lifted p M r s n u v = 0 := by
  by_cases hz : M r s = 0
  · exact lifted_zero_block p M r s n u v hz
  unfold lifted
  split
  · rename_i he
    have hμ := p.coarea r s he.1 he.2
    obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    filter_upwards [spectator_of_wave_support hu r n i, spectator_of_wave_support hv s n i]
      with k hleft hright
    apply integral_eq_zero_of_ae
    filter_upwards [hμ.1, hL.ae hleft, hR.ae hright] with z hz' hp hq
    by_cases h1 : spectator x u k i z.1 = 0
    · simp [contraction, h1]
    by_cases h2 : spectator x v k i z.2 = 0
    · simp [contraction, h2]
    exact ((hq h2) (hmove r s n he.1 he.2 hz z.1 z.2 k hz'.2.2 (hp h1))).elim
  · rfl

/-- A vector represented by the conserving lift on the collision core is
supported in the reachable shell set. The proof uses the complementary
momentum projection and does not require pointwise representatives of the image. -/
theorem collisionCoreElement_support_transfer (p : Packets x) (M : BlockLaw)
    {P Q : ∀ n, Set (Shell n)} (u : collisionCoreSubmodule x) {y : x.H.E}
    (hu : CollisionWaveSupported x P u)
    (hQ : ∀ n, MeasurableSet (Q n))
    (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ Q n ↔ k ∈ Q n)
    (hform : ∀ v : collisionCoreSubmodule x, ⟪(v : x.H.E), y⟫_ℂ = collisionCoreElement p M u v)
    (hmove : ∀ r s n, 2 ≤ r → 2 ≤ s → M r s ≠ 0 →
      ∀ (a : Shell r) (b : Shell s) (k : Shell n), total a = total b →
        Fin.append (c.hbar⁻¹ • a) k ∈ P (r+n) → Fin.append (c.hbar⁻¹ • b) k ∈ Q (s+n)) :
    CollisionWaveSupported x Q y := by
  let B (n : ℕ) := (Q n)ᶜ
  have hB (n : ℕ) : MeasurableSet (B n) := (hQ n).compl
  have hPB (n : ℕ) (σ : Equiv.Perm (Fin n)) k : k ∘ σ ∈ B n ↔ k ∈ B n :=
    not_congr (hPerm n σ k)
  obtain ⟨z, hz⟩ := exists_collisionMomentumMask B hB hPB y
  have htest (v : x.H.E) (hv : v ∈ collisionCore x) : ⟪v, z⟫_ℂ = 0 := by
    obtain ⟨w, hw⟩ := exists_collisionMomentumMask B hB hPB v
    let w' : collisionCoreSubmodule x := ⟨w, momentumMask_core hw hv⟩
    calc
      _ = ⟪w, y⟫_ℂ := momentumMask_inner hw hz
      _ = collisionCoreElement p M u w' := hform w'
      _ = _ := by
        unfold collisionCoreElement liftElement
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          lifted_zero_of_disjoint_reachable p M hu (momentumMask_supported hw) hmove _ _ _
  have hzero : z = 0 := by
    apply ext_inner_left ℂ
    exact congrFun (Continuous.ext_on (dense_collisionCore x)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (fun v hv => (htest v hv).trans (inner_zero_right v).symm))
  intro n
  have hz₀ : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa [fockSectorCoordinates] using (fockSectorCoordinates x.F).wave_smul n 0 0
  filter_upwards [hz n, hz₀] with k hk h0 hne
  by_contra hnot
  have hmem : k ∈ B n := hnot
  rw [indicator_of_mem hmem, hzero, h0] at hk
  exact hne hk.symm

end QG.Scalar.Scattering
