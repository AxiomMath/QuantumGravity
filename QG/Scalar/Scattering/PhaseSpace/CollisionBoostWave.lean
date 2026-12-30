import QG.Scalar.Scattering.AnnularFrames.CellAnnularCoherentBoost
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.Reserves.ReserveClosed
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostMeasure

/-! The Lorentz action on invariant amplitudes in every occupation,
including the shared spectators of the signed Wick lift. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass AnnularFrame

open private reserve_wave_subsequence from QG.Scalar.Scattering.Reserves.ReserveClosed
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

theorem momentumMap_shell_quasi (A : Lorentz) (n : ℕ) :
    QuasiMeasurePreserving (fun p : Shell n => momentumMap A ∘ p) volume volume := by
  have hvol : (volume : Measure (Shell n)) ≪ spectatorMomentumMeasure n := by
    apply withDensity_absolutelyContinuous'
    · apply Measurable.aemeasurable
      unfold onShell legMeasure
      fun_prop
    · filter_upwards [ae_shell_leg_ne_zero n] with p hp
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      exact Finset.prod_pos fun j _ => by
        unfold legMeasure
        exact inv_pos.mpr (by positivity [norm_pos_iff.mpr (hp j)])
  exact ((boostShell_spectator_preserving A n).quasiMeasurePreserving.mono_left hvol).mono_right
    (withDensity_absolutelyContinuous volume _)

variable {c : Constants} (x : Realized c)

private theorem invariant_wave_span (A : Lorentz) (n : ℕ) (v : x.H.E)
    (hv : v ∈ Submodule.span ℂ (x.F.expVec '' {f | Amplitude f})) :
    ∀ᵐ p : Shell n ∂volume,
      invariant c (x.F.wave n (x.F.boost A v)) (momentumMap A ∘ p) =
        transport A.L p (invariant c (x.F.wave n v) p) := by
  let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
  have h₀ := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')
  have h₁ := h₀.comp (momentumMap_shell_quasi A n)
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨f,hf,rfl⟩ := h
    rw [x.F.helicity A f hf]
    filter_upwards [h₀.ae (x.F.exponential f hf n),
      h₁.ae (x.F.exponential _ (transform_valid A hf) n), ae_shell_leg_ne_zero n] with p h h' hp
    change x.F.wave n _ (c.hbar⁻¹ • (momentumMap A ∘ p)) = _ at h'
    funext i
    simp only [Function.comp_apply] at h h'
    simpa only [invariant, transport, h, h'] using congrFun (invariant_coherentBoost c A f hp) i
  | zero =>
    have hz : x.F.wave n 0 =ᵐ[volume] 0 := by simpa [S] using S.wave_smul n 0 0
    rw [map_zero]
    filter_upwards [h₀.ae hz,h₁.ae hz] with p h h'
    change x.F.wave n 0 (c.hbar⁻¹ • (momentumMap A ∘ p)) = 0 at h'
    funext i
    simp [invariant,transport,h,h']
  | add u v _ _ hu hv =>
    rw [map_add]
    filter_upwards [h₀.ae (S.wave_add n u v),
      h₁.ae (S.wave_add n (x.F.boost A u) (x.F.boost A v)),hu,hv] with p h h' hu hv
    change x.F.wave n (u+v) (c.hbar⁻¹ • p) = _ at h
    change x.F.wave n _ (c.hbar⁻¹ • (momentumMap A ∘ p)) = _ at h'
    funext i
    simp only [Function.comp_apply] at h h'
    have hsum := congrArg (fun f : Spins n → ℂ => f i) (congrArg₂ (· + ·) hu hv)
    simpa only [invariant,transport,h,h',S,Pi.add_apply,mul_add,Finset.sum_add_distrib] using hsum
  | smul z v _ hv =>
    rw [map_smul]
    filter_upwards [h₀.ae (S.wave_smul n z v),
      h₁.ae (S.wave_smul n z (x.F.boost A v)),hv] with p h h' hv
    change x.F.wave n (z • v) (c.hbar⁻¹ • p) = _ at h
    change x.F.wave n _ (c.hbar⁻¹ • (momentumMap A ∘ p)) = _ at h'
    funext i
    simp only [Function.comp_apply] at h h'
    have hsmul := congrArg (fun f : Spins n → ℂ => z * f i) hv
    simpa only [invariant,transport,h,h',S,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum, mul_left_comm z] using hsmul

/-- The full product of screen maps acts on the invariant wave at the
boosted physical momenta. This equality uses Cartesian Lebesgue measure
and hence passes through the conserving marginals. -/
theorem invariant_wave_boost (A : Lorentz) (n : ℕ) (v : x.H.E) :
    ∀ᵐ p : Shell n ∂volume,
      invariant c (x.F.wave n (x.F.boost A v)) (momentumMap A ∘ p) =
        transport A.L p (invariant c (x.F.wave n v) p) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (x.F.total v)
  obtain ⟨a,ha,h₀⟩ := reserve_wave_subsequence x n ht
  obtain ⟨b,hb,h₁⟩ := reserve_wave_subsequence x n
    (((x.F.boost A).continuous.tendsto v).comp (ht.comp ha.tendsto_atTop))
  have hd := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')
  filter_upwards [hd.ae h₀, (hd.comp (momentumMap_shell_quasi A n)).ae h₁,
    ae_all_iff.mpr fun k => invariant_wave_span x A n (w (a (b k))) (hw _)] with p h h' heq
  have hc : Continuous (fun z : Spins n → ℂ => transport A.L p
      (fun i => (jac c p : ℂ) * z i)) := by
    unfold transport
    fun_prop
  have hc' : Continuous (fun z : Spins n → ℂ =>
      fun i => (jac c (momentumMap A ∘ p) : ℂ) * z i) := by fun_prop
  exact tendsto_nhds_unique ((hc'.tendsto _).comp h')
    (((hc.tendsto _).comp (h.comp hb.tendsto_atTop)).congr fun k => (heq k).symm)

/-- An arbitrary a.e. zero of the wave at a configuration remains a
zero at its image. This includes vacuum and one-particle sectors. -/
theorem wave_boost_vanishes (A : Lorentz) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k : Shell n ∂volume, x.F.wave n v k = 0 →
      x.F.wave n (x.F.boost A v) (momentumMap A ∘ k) = 0 := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne').ae
    (invariant_wave_boost x A n v)
  filter_upwards [h,ae_shell_leg_ne_zero n] with k h₁ hk
  intro hzero
  have h' : momentumMap A ∘ (c.hbar • k) = c.hbar • (momentumMap A ∘ k) :=
    funext fun i => momentumMap_smul_positive A c.quantum _
  have hz : invariant c (x.F.wave n v) (c.hbar • k) = 0 := by
    funext i
    simp [invariant,inv_smul_smul₀ c.quantum.ne',hzero]
  rw [h', hz] at h₁
  have hn : ∀ i, (c.hbar • (momentumMap A ∘ k)) i ≠ 0 :=
    fun i => smul_ne_zero c.quantum.ne' (momentum_ne_zero A (hk i))
  funext i
  have hi := congrFun h₁ i
  simp only [invariant,inv_smul_smul₀ c.quantum.ne',transport,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hn).ne')

end QG.Scalar.Scattering
