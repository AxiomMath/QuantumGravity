import QG.Scalar.Scattering.PhaseSpace.CollisionBoostCore
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostMeasure
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostSpin
import QG.Scalar.Scattering.LowerClock.LiftCoreForm

/-! Lorentz invariance of the full signed lift from its on-shell entries.
The only integrability required is that of the nested spectator columns
in the generator construction. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

variable {c : Constants} {x : Realized c} {r s n : ℕ}

private theorem integral_physical_spectator (c : Constants) (f : Shell n → ℂ) :
    (∫ k, f k) = ∫ k, (jac c k ^ 2 : ℝ) * f (c.hbar⁻¹ • k) ∂spectatorMomentumMeasure n := by
  let S : Shell n ≃ₜ Shell n := Homeomorph.smulOfNeZero c.hbar c.quantum.ne'
  let w (k : Shell n) := ENNReal.ofReal (jac c k ^ 2)
  let g (k : Shell n) := f (c.hbar⁻¹ • k)
  have hw : Measurable w := by unfold w jac; fun_prop
  have ht : ∀ᵐ k ∂spectatorMomentumMeasure n, w k < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  calc
    _ = ∫ k, g (S k) := by simp only [g, S, Homeomorph.smulOfNeZero_apply,
        inv_smul_smul₀ c.quantum.ne']
    _ = ∫ k, g k ∂(volume.map S) := (S.measurableEmbedding.integral_map g).symm
    _ = ∫ k, (w k).toReal • g k ∂spectatorMomentumMeasure n := by
      rw [← integral_withDensity_eq_integral_toReal_smul hw ht, spectatorMomentumMeasure_withDensity_jac_sq]
      rfl
    _ = _ := by simp only [w, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, g]

private def physicalColumn (x : Realized c) (M : BlockLaw) (r s n : ℕ)
    (u v : x.H.E) (k : Shell n) (z : Shell r × Shell s) : ℂ :=
  spectatorBracket (M r s z.1 z.2) n
    (invariant c (x.F.wave (r+n) u) (Fin.append z.1 k))
    (invariant c (x.F.wave (s+n) v) (Fin.append z.2 k))

private theorem spectator_append (x : Realized c) (u : x.H.E)
    (p : Shell r) (k : Shell n) (i : Spins r) (l : Spins n) :
    invariant c (x.F.wave (r+n) u) (Fin.append p k) (Fin.append i l) =
      (jac c k : ℂ) * spectator x u (c.hbar⁻¹ • k) l p i := by
  have he : c.hbar⁻¹ • Fin.append p k = Fin.append (c.hbar⁻¹ • p) (c.hbar⁻¹ • k) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  have hj : jac c (Fin.append p k) = jac c p * jac c k := by
    simp only [jac, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simp only [spectator, invariant, hj, he, Complex.ofReal_mul]
  ring

private theorem physicalColumn_eq (M : BlockLaw) (u v : x.H.E)
    (k : Shell n) (z : Shell r × Shell s) :
    physicalColumn x M r s n u v k z = (jac c k ^ 2 : ℝ) *
      ∑ l : Spins n, spectatorColumn (x := x) M r s n u v l (c.hbar⁻¹ • k) z := by
  simp only [physicalColumn, spectatorBracket, spinBracket, spectator_append,
    spectatorColumn, contraction, map_mul, Complex.conj_ofReal, Complex.ofReal_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem integral_physicalColumn (p : Packets x) (M : BlockLaw)
    (hI : CollisionLiftIntegrable p M) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (n : ℕ) (u v : collisionCoreSubmodule x) :
    (∑ l : Spins n, ∫ k, ∫ z, spectatorColumn (x := x) M r s n u v l k z ∂p.measure r s) =
      ∫ k, ∫ z, physicalColumn x M r s n u v k z ∂p.measure r s ∂spectatorMomentumMeasure n := by
  have hi := hI r s n hr hs u v
  rw [← integral_finsetSum _ (fun l _ => (hi l).2)]
  let f (k : Shell n) := ∫ z, ∑ l : Spins n, spectatorColumn (x := x) M r s n u v l k z
    ∂p.measure r s
  trans ∫ k, f k
  · refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun l => (hi l).1] with k hk
    exact (integral_finsetSum _ fun l _ => hk l).symm
  · rw [integral_physical_spectator c f]
    apply integral_congr_ae
    filter_upwards with k
    simp only [physicalColumn_eq, integral_const_mul, f]

private theorem ae_invariant_wave_append (x : Realized c) (L : Lorentz)
    (r n : ℕ) (u : x.H.E) :
    ∀ᵐ k : Shell n ∂spectatorMomentumMeasure n, ∀ᵐ q : Shell r ∂volume,
      SpinScreened (Fin.append q k) (invariant c (x.F.wave (r+n) u) (Fin.append q k)) ∧
      invariant c (x.F.wave (r+n) (x.F.boost L u))
          (Fin.append (boostShell L r q) (boostShell L n k)) =
        transport L.L (Fin.append q k) (invariant c (x.F.wave (r+n) u) (Fin.append q k)) := by
  have hs : ∀ᵐ p : Shell (r+n) ∂volume, SpinScreened p (invariant c (x.F.wave (r+n) u) p) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (r+n)))
      (inv_ne_zero c.quantum.ne')).ae (x.F.valid (r+n) u).2.2] with p hp
    exact spinScreened_const_mul _ ((spinScreened_smul_momenta_iff
      (inv_ne_zero c.quantum.ne') (p := p) (v := x.F.wave (r+n) u (c.hbar⁻¹ • p))).mp
        fun l i => hp i l)
  have h := hs.and (invariant_wave_boost x L (r+n) u)
  have ha : MeasurePreserving (fun z : Shell n × Shell r => Fin.append z.2 z.1)
      ((volume : Measure (Shell n)).prod volume) volume :=
    (fin_append_volume_preserving (V := Space3) r n).comp Measure.measurePreserving_swap
  have he := Measure.ae_ae_of_ae_prod (ha.quasiMeasurePreserving.ae h)
  refine (he.filter_mono (withDensity_absolutelyContinuous volume _).ae_le).mono fun k hk =>
    hk.mono fun q hq => ⟨hq.1, ?_⟩
  have e : Fin.append (boostShell L r q) (boostShell L n k) = momentumMap L ∘ Fin.append q k := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply] <;> rfl
  rw [e]
  exact hq.2

theorem lifted_boost (p : Packets x) (M : BlockLaw) (hI : CollisionLiftIntegrable p M)
    (L : Lorentz) (r s n : ℕ)
    (hM : 2 ≤ r → 2 ≤ s → ∀ᵐ z ∂p.measure r s, KernelBoostAt (M r s) L z.1 z.2)
    (u v : collisionCoreSubmodule x) :
    lifted p M r s n (x.F.boost L u) (x.F.boost L v) = lifted p M r s n u v := by
  by_cases h : 2 ≤ r ∧ 2 ≤ s
  swap
  · simp only [lifted, ite_eq_right h]
  have hB (w : collisionCoreSubmodule x) : x.F.boost L w ∈ collisionCoreSubmodule x := by
    obtain ⟨N,D,hE,hN⟩ := w.property
    exact ⟨N, _, boundedEnergy_boost L hE, finiteCount_boost L hN⟩
  let a : collisionCoreSubmodule x := ⟨_,hB u⟩
  let b : collisionCoreSubmodule x := ⟨_,hB v⟩
  simp only [lifted, ite_eq_left h]
  congr 1
  refine (integral_physicalColumn p M hI h.1 h.2 n a b).trans ?_
  refine Eq.trans ?_ (integral_physicalColumn p M hI h.1 h.2 n u v).symm
  rw [← (boostShell_spectator_preserving L n).integral_comp']
  apply integral_congr_ae
  have hlegs : ∀ᵐ k : Shell n ∂spectatorMomentumMeasure n, ∀ i, k i ≠ 0 :=
    (ae_shell_leg_ne_zero n).filter_mono (withDensity_absolutelyContinuous volume _).ae_le
  filter_upwards [ae_invariant_wave_append x L r n u, ae_invariant_wave_append x L s n v, hlegs]
    with k hu hv hk
  rw [← (boostShell_packets_preserving p L h.1 h.2).integral_comp']
  obtain ⟨hL,hR⟩ := ae_shell_projections (p.coarea r s h.1 h.2)
    (local_marginals (p.coarea r s h.1 h.2))
  apply integral_congr_ae
  filter_upwards [hM h.1 h.2, hL.ae hu, hR.ae hv] with z hz h₁ h₂
  change physicalColumn x M r s n (x.F.boost L u) (x.F.boost L v) (boostShell L n k)
      (boostShell L r z.1, boostShell L s z.2) = _
  simp only [physicalColumn, h₁.2, h₂.2]
  exact hz.spectator hk _ h₁.1

theorem generator_boost_of_kernel {p : Packets x} {A : CollisionData} {full : Bool}
    (g : GeneratorLaw p A full) (hI : CollisionLiftIntegrable p (prescribedBlock A c full))
    (L : Lorentz)
    (hM : ∀ r s, 2 ≤ r → 2 ≤ s → ∀ᵐ z ∂p.measure r s,
      KernelBoostAt (prescribedBlock A c full r s) L z.1 z.2) :
    ∀ u v, Graph x.K.operator u v → Graph x.K.operator (x.F.boost L u) (x.F.boost L v) := by
  refine generator_boost_of_lift g L fun N D u v hu hv huN hvN => ?_
  unfold liftElement
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun n _ => ?_
  exact lifted_boost p _ hI L _ _ _ (hM _ _)
    ⟨u,N,D,hu,huN⟩ ⟨v,N,D,hv,hvN⟩

end QG.Scalar.Scattering
