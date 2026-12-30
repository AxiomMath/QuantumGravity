import QG.Scalar.BlackHoles.Binding.Receipts.ReservedMoment
import QG.Scalar.Fields.Newton.Cubic.NewtonTrialOpening
import QG.Scalar.Integration.Propagation.RegisteredQuietTail
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! A free upper-band approximation of the actual Newton entrance. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields QG.Spectral
open private moment_compl from QG.Scalar.BlackHoles.Binding.Receipts.ReservedMoment

set_option autoImplicit false

/-- At every positive cutoff exponent, the regular frame sends a vector
of norm at most one in the selected band to an approximation of the actual launch. -/
theorem newton_weight_initial (weight : NewtonWeight) {c : Constants} {x : Realized c}
    (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) {θ : ℝ} (hθ : 0 < θ) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ v : x.H.E,
      (weight.spectrum c S).P (Iic (L^θ)) v = v ∧ ‖v‖ ≤ 1 ∧
      ‖newtonParticleEntry F A S B L z S.vac -
        newtonRegularFrame F A S hL (amplitude c.hbar z) v‖ ≤ δ := by
  intro δ hδ
  have hDecay := tendsto_rpow_neg_atTop (half_pos hθ)
  filter_upwards [
    newton_initial_residual_graph A S B {z} isCompact_singleton 1 (θ / 2) (half_pos hθ),
    hDecay.eventually_le_const hδ] with L hQuadratic hSmall hL
  let Q := (responseLargeKickQuadratic A hL (amplitude c.hbar z)).action S B (-1 / c.hbar)
  let U := newtonRegularFrame F A S hL (amplitude c.hbar z)
  let u := Q S.vac
  let E := weight.spectrum c S
  let t := L^θ
  let P := E.P (Iic t)
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  let ev := (fromSpectral E).toEvents
  obtain ⟨ζ, hζ, hFrame⟩ := newton_particle_entry_frame F A S B z hL
  have hEntry : newtonParticleEntry F A S B L z S.vac = ζ • U u := hFrame S.vac
  obtain ⟨w, hw, hwNorm⟩ := hQuadratic hL z rfl S.vac S.vac
    (relativeEntry_vacuum_joint_graph S c.hbar ((1 : ℕ) : ℝ))
  rw [S.vac_norm, mul_one] at hwNorm
  have huGraph : (S.jointEnergy c.hbar 1).graphBound 1 u (L^(θ / 2)) :=
    ⟨w, by simpa only [Nat.cast_one] using hw, hwNorm⟩
  obtain ⟨y, hy, hyNorm⟩ := weight.of_joint (c := c) (S := S) zero_le_one huGraph
  have hTail := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail E (m := 1) ht (v := u) (w := y)
    (by simpa only [Nat.cast_one] using hy)
  have hDiff : u - P u = E.P (Ioi t) u := by
    change u - E.P (Iic t) u = _
    rw [sub_eq_iff_eq_add, add_comm]
    exact (moment_compl E t u).symm
  have hNested : E.P (Ioi t) u = E.P (Ioi t) (E.P (Ici t) u) := by
    have h := E.inter (Ioi t) (Ici t) measurableSet_Ioi measurableSet_Ici
    rw [inter_eq_left.mpr Ioi_subset_Ici_self] at h
    exact DFunLike.congr_fun h u
  have hCut : ‖u - P u‖ ≤ δ := calc
    ‖u - P u‖ = ‖E.P (Ioi t) (E.P (Ici t) u)‖ := by rw [hDiff, hNested]
    _ ≤ ‖E.P (Ici t) u‖ := ev.contract measurableSet_Ioi _
    _ ≤ t⁻¹ * ‖y‖ := by simpa only [pow_one] using hTail
    _ ≤ t⁻¹ * L^(θ / 2) :=
      mul_le_mul_of_nonneg_left hyNorm (inv_nonneg.mpr ht.le)
    _ = L^(-(θ / 2)) := by
      dsimp only [t]
      rw [← Real.rpow_neg hL.le, ← Real.rpow_add hL, show -θ + θ / 2 = -(θ / 2) by ring]
    _ ≤ δ := hSmall
  refine ⟨ζ • P u, ?_, ?_, ?_⟩
  · have h := E.inter (Iic t) (Iic t) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    have hProj : P (P u) = P u := (DFunLike.congr_fun h u).symm
    change P (ζ • P u) = _
    rw [map_smul, hProj]
  · rw [norm_smul, hζ, one_mul]
    exact (ev.contract measurableSet_Iic u).trans ((Q.norm_map S.vac).le.trans S.vac_norm.le)
  · change ‖newtonParticleEntry F A S B L z S.vac - U (ζ • P u)‖ ≤ δ
    rw [hEntry, map_smul, ← smul_sub, ← map_sub, norm_smul, hζ, one_mul, U.norm_map]
    exact hCut

/-- Specialize the initial approximation to the free energy band. -/
theorem newton_initial_band {c : Constants} {x : Realized c}
    (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) {θ : ℝ} (hθ : 0 < θ) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ v : x.H.E,
      (S.fock c.hbar).energy.P (Iic (L^θ)) v = v ∧ ‖v‖ ≤ 1 ∧
      ‖newtonParticleEntry F A S B L z S.vac -
        newtonRegularFrame F A S hL (amplitude c.hbar z) v‖ ≤ δ :=
  newton_weight_initial .energy F A S B z hθ

end QG.Scalar.Laboratory
