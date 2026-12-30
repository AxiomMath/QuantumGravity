import QG.Scalar.Scattering.Delay.DelayCanonicalPulse

/-! The fast-window pulse fixes the protected low-energy subspace. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private Piece P correction correction_support from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private delayPulsePiece delayPulsePiece_support from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private activeMeshGenerator activeMeshGenerator_support from QG.Scalar.Scattering.Delay.DelayPhysicalPulse

private theorem delayPna_low_energy (d : Design c M) (habove : M.B < d.windows.high)
    (i : Piece) (v : x.H.E) : P d i (x.F.energy.P (Iio (c.mass * M.B)) v) = 0 := by
  let E := Iio (c.mass * M.B)
  have hE : MeasurableSet E := measurableSet_Iio
  let u := x.F.energy.P E v
  apply wave_extensionality x.F
  intro m
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have h0 : x.F.wave m (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa [S] using S.wave_smul m 0 v
  have hu : ∀ᵐ k ∂volume, x.F.wave m u k =
      if (freeTotal c.hbar k).1 < c.mass * M.B then x.F.wave m v k else 0 := by
    change ∀ᵐ k ∂volume, x.F.wave m (x.F.energy.P E v) k = _
    rw [x.F.totalEnergy E hE]
    exact x.F.particles (Prod.fst ⁻¹' E) (measurable_fst hE) m v
  filter_upwards [delayPna_wave x d i.1 i.2 u m, h0, hu] with k hk hz hku
  rw [hk, hz]
  by_cases hm : i.1 = m
  · obtain ⟨n,a⟩ := i
    change n = m at hm
    subst m
    simp only [delaySinglePieceSet, dite_true]
    by_cases hp : k ∈ pieceSet c d.windows n a
    · have hW : c.mass * d.windows.high ≤ (freeTotal c.hbar k).1 := by
        rw [mul_comm]
        exact (le_div_iff₀ (delayMass_pos c)).mp hp.1.2.1
      have he : c.mass * M.B < (freeTotal c.hbar k).1 :=
        (mul_lt_mul_of_pos_left habove (delayMass_pos c)).trans_le hW
      rw [indicator_of_mem hp, hku, ite_eq_right he.not_gt]
      rfl
    · exact indicator_of_notMem hp _
  · simp [delaySinglePieceSet, hm]

theorem delayCanonicalPulse_below (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff)
    (habove : M.B < d.windows.high) (v : x.H.E) :
    let u := x.F.energy.P (Iio (c.mass * M.B)) v
    (delayCanonicalPulse p A d ϑ).apply u = u := by
  rw [delayCanonicalPulse_apply]
  let u := x.F.energy.P (Iio (c.mass * M.B)) v
  let X := activeMeshGenerator p A d ϑ
  let U := delayPulsePiece p A d ϑ X false
  have hzero (i : Piece) : correction U i u = 0 := by
    rw [← DFunLike.congr_fun
      (correction_support d U (delayPulsePiece_support p A d ϑ X (activeMeshGenerator_support p A d ϑ) false) i).2 u,
      mul_apply_eq_comp, show P d i u = 0 from delayPna_low_energy d habove i v, map_zero]
  change u + ∑' i, correction U i u = u
  simp only [hzero, tsum_zero, add_zero]

end QG.Scalar.Scattering
