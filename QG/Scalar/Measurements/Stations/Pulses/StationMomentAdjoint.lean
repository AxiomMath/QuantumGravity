import QG.Scalar.Measurements.Stations.Pulses.StationMomentQuadratic

/-! Adjoint identities for centred quadratics on an invariant submodule. -/

noncomputable section
open scoped InnerProductSpace Classical Matrix ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H : Hilbert} {a : ℕ}

private theorem stationMomentCov_conj (a : ℕ) (q : Option Bit) (s t : Bool) :
    conj (stationMomentCov a q s t) = stationMomentCov a q t s := by
  cases s <;> cases t <;> cases q <;> simp [stationMomentCov, Complex.conj_ofNat]

theorem stationMomentAdjoint (ha : 14 ≤ a) (q : ι → Option Bit)
    (V : Submodule ℂ H.E) (R : ι × Bool → Module.End ℂ H.E)
    (hR : ∀ i v, v ∈ V → R i v ∈ V ∧ ∀ z ∈ V, ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ)
    (M : Matrix (ι × Bool) (ι × Bool) ℝ) :
    let Q := stationMomentQuadratic R (fun i => stationMomentEntry a (q i) (q i))
    ∀ v ∈ V, Q M v ∈ V ∧ ∀ z ∈ V, ⟪Q M v,z⟫_ℂ = ⟪v,Q Mᵀ z⟫_ℂ := by
  let μ (i j : ι × Bool) : ℂ :=
    if j.1 = i.1 then stationMomentEntry a (q j.1) (q j.1) [j.2,i.2] else 0
  have hμ (i j : ι × Bool) : conj (μ i j) = μ j i := by
    obtain ⟨i, s⟩ := i
    obtain ⟨j, t⟩ := j
    by_cases hij : j = i
    · subst j
      simp [μ, (stationMomentEntry_low ha (q i)).2.2, stationMomentCov_conj]
    · simp [μ, hij, Ne.symm hij]
  have hQ (N : Matrix (ι × Bool) (ι × Bool) ℝ) (w : H.E) :
      stationMomentQuadratic R (fun i => stationMomentEntry a (q i) (q i)) N w =
        ∑ i, ∑ j, (N i j : ℂ) • (R i (R j w) - μ i j • w) := by
    simp only [stationMomentQuadratic, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, μ]
  dsimp only
  intro v hv
  rw [hQ]
  constructor
  · exact V.sum_mem fun i _ => V.sum_mem fun j _ =>
      V.smul_mem _ (V.sub_mem (hR i _ (hR j v hv).1).1 (V.smul_mem _ hv))
  · intro z hz
    rw [hQ]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, Complex.conj_ofReal, Matrix.transpose_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(hR i _ (hR j v hv).1).2 z hz, (hR j v hv).2 _ (hR i z hz).1, hμ i j]

end QG.Scalar.Measurements.Stations
