import QG.Scalar.Scattering.Radial.OccupationRadialStrong
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Scattering.Products.PoleSpace
import QG.Scalar.Scattering.Products.ResidueInverse
import QG.Scalar.Scattering.Radial.RadialSingleWaves
import QG.Scalar.Fields.Operators.Poisson

/-! Removing the vacuum and the pole leaves precisely occupations at
least two. The removed terms have the same null spatial phase. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private vacuum_projection from QG.Scalar.Fields.Operators.Poisson
open private low_phase nullPhase from QG.Scalar.Scattering.Radial.RadialSingleWaves

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}

theorem field_spectral_vacuum (ha : Assigned x f) : x.energyMap x.o = x.F.o := by
  have hP := (f.symmetries f.particle (by simp)).1
  have hR := (f.symmetries f.radial (by simp)).1
  rw [ha.1, show x.o = x.F.o from x.Q.vacuum, LinearIsometryEquiv.trans_apply,
    f.particle.symm_apply_eq.mpr hP.symm, hR]

theorem field_high (x : Realized c) (v : x.H.E) :
    v - x.F.energy.P {0} v - x.F.number.P {1} v = fockHighCountProjection x.F v := by
  apply wave_extensionality x.F
  intro n
  have he : ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P {0} v) k =
      if n = 0 then x.F.wave n v k else 0 := by
    rw [x.F.totalEnergy _ (measurableSet_singleton _)]
    have h := x.F.particles _ (measurable_fst (measurableSet_singleton (0 : ℝ))) n v
    by_cases hn : n = 0
    · subst n
      simpa [freeTotal] using h
    · filter_upwards [h, positive_energy_ae c.quantum hn] with k hk ht
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, ite_eq_right ht.ne',
        ite_eq_right hn] using hk
  have hc := x.F.count {1} (measurableSet_singleton _) n v
  have hm : ∀ᵐ k ∂volume, x.F.wave n (fockHighCountProjection x.F v) k =
      if 2 ≤ n then x.F.wave n v k else 0 := by
    by_cases hn : 2 ≤ n
    · simp only [ite_eq_left hn]
      exact fockHighCountProjection_wave_high x.F hn v
    · simp only [ite_eq_right hn]
      exact fockHighCountProjection_wave_low x.F (lt_of_not_ge hn) v
  filter_upwards [fock_wave_sub x.F n (v - x.F.energy.P {0} v) (x.F.number.P {1} v),
    fock_wave_sub x.F n v (x.F.energy.P {0} v), he, hc, hm] with k h h' h₀ h₁ h₂
  rw [h, Pi.sub_apply, h', Pi.sub_apply, h₀, h₁, h₂]
  simp only [Set.mem_singleton_iff, Nat.cast_eq_one]
  rcases n with _|_|n <;> simp

theorem field_single_pole (z : Residues p f w) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    x.F.number.P {1} (x.energyMap (z.vacuum j (z.undo j g))) = p.single g := by
  have hu := (z.positive j g hg).2.1
  rw [← pole_energyMap, z.image _ _ hu, z.spectral _ (z.positive j _ hu).1]
  exact (single_eq_iff p (z.positive j _ hu).1 hg).mpr (z.positive j g hg).2.2.1

theorem field_centered_phase (ha : Assigned x f) (t : ℝ) (d v : x.H.E)
    (h : x.energyMap d = x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖) v)
    {g : Amp} (hg : Amplitude g) (hp : x.F.number.P {1} v = p.single g) :
    x.energyMap (d - ⟪x.o,d⟫_ℂ • x.o) - x.F.free t (p.single g) =
      x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖) (fockHighCountProjection x.F v) := by
  let B (P : Four) := forward c.hbar t ‖P.2‖
  have hb : IsBoundedBorel B := bb_comp (g := fun P : Four => ‖P.2‖)
    (forwardBB c.hbar t) measurable_snd.norm
  have hc (u : x.H.E) : x.F.energy.P {0} (x.F.charge.bounded B u) =
      x.F.charge.bounded B (x.F.energy.P {0} u) := by
    have hm : MeasurableSet ((Prod.fst : Four → ℝ) ⁻¹' {0}) :=
      measurable_fst (measurableSet_singleton _)
    rw [x.F.totalEnergy _ (measurableSet_singleton _), ← boundedInd _ hm,
      boundedMul _ (indBB hm) hb, boundedMul _ hb (indBB hm), mul_comm]
  rw [map_sub, map_smul, ← x.energyMap.inner_map_map x.o d, field_spectral_vacuum ha,
    ← vacuum_projection x.F c.quantum, h, ← field_high, hp, map_sub, map_sub,
    low_phase (single_count p hg)]
  rw [hc]
  rfl

end QG.Scalar.Scattering
