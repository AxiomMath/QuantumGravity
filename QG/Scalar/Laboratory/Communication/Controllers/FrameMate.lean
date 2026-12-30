import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! Conjugate reflection of both momentum blocks gives the physical mate on the position read. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private labelSectors splitHigh_pull positionRow_integrable from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem frameNeg_measurePreserving (m : ℕ) :
    MeasurePreserving (fun p : Shell m => -p) volume volume :=
  volume_preserving_pi (f := fun _ : Fin m => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)

private theorem frameHighSupport_neg (p : Forty) :
    highSupport c j (-p) ↔ highSupport c j p := by
  simp only [highSupport, Pi.neg_apply, norm_neg]

private theorem frameMultiplier_neg {m : ℕ} (k : Shell m) (a : Spins m) :
    multiplier c j (-k) a ↔ multiplier c j k a := by
  have hMomentum : (freeTotal c.hbar (-k)).2 = -(freeTotal c.hbar k).2 := by
    simp [freeTotal, Prod.snd_sum, smul_neg]
  simp only [multiplier, highSupport, Function.comp_apply, Pi.neg_apply, norm_neg, hMomentum]

private theorem frameSelection_mate (D : Labels x j) (v : x.H.E) :
    D.U (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (D.U v) := by
  let T := x.θ.boundary.symmetry
  apply (labelSectors x).ext
  intro m
  change x.F.wave m (D.U (T.mate v)) =ᵐ[volume] x.F.wave m (T.mate (D.U v))
  filter_upwards [D.selects m (T.mate v), QG.Scalar.Binding.vacancyFock_wave_mate x.F T (D.U v) m,
    QG.Scalar.Binding.vacancyFock_wave_mate x.F T v m,
    (frameNeg_measurePreserving m).quasiMeasurePreserving.ae (D.selects m v)] with k hLeft hRight hMate hSelect
  funext a
  have hSelected := hSelect a
  change x.F.wave m (D.U v) (-k) a = _ at hSelected
  rw [hLeft a, congrFun hRight a, congrFun hMate a]
  simp only [mateSector, hSelected, frameMultiplier_neg]
  split_ifs <;> simp

private theorem frameMomentum_mate (D : Labels x j) (v : x.H.E) :
    D.momentum (x.θ.boundary.symmetry.mate v) =ᵐ[volume]
      fun p => x.θ.boundary.symmetry.mate (D.momentum v (-p)) := by
  let T := x.θ.boundary.symmetry
  have hSector (m : ℕ) : ∀ᵐ p : Forty ∂volume,
      x.F.wave m (D.momentum (T.mate v) p) =ᵐ[volume] x.F.wave m (T.mate (D.momentum v (-p))) := by
    filter_upwards [(D.reads (T.mate v)).2.2 m,
      (frameNeg_measurePreserving 40).quasiMeasurePreserving.ae ((D.reads v).2.2 m),
      splitHigh_pull (QG.Scalar.Binding.vacancyFock_wave_mate x.F T (D.U v) (40 + m))] with p hReadMate hRead hSource
    have hReadNeg : x.F.wave m (D.momentum v (-p)) =ᵐ[volume] splitHigh x j (D.U v) (-p) m := hRead
    filter_upwards [hReadMate, (frameNeg_measurePreserving m).quasiMeasurePreserving.ae hReadNeg,
      hSource, QG.Scalar.Binding.vacancyFock_wave_mate x.F T (D.momentum v (-p)) m] with k hReadMate hReadNeg hSource hMate
    have hAppend : Fin.append (-p) (-k) = -(Fin.append p k) := by
      funext i
      refine Fin.addCases ?_ ?_ i <;> intro l <;>
        simp only [Fin.append_left, Fin.append_right, Pi.neg_apply]
    funext a
    rw [congrFun hReadMate a, congrFun hMate a]
    change _ = conj (x.F.wave m (D.momentum v (-p)) (-k) a)
    rw [congrFun hReadNeg a]
    rw [frameSelection_mate D v]
    simp only [splitHigh, frameHighSupport_neg, hAppend]
    split_ifs
    · rw [congrFun hSource]
      simp only [mateSector, map_mul, Complex.conj_ofReal]
    · exact (map_zero _).symm
  exact (ae_all_iff.mpr hSector).mono fun p hp => (labelSectors x).ext hp

private theorem framePositionRow_conj_neg (S : ℝ) (p X : Forty) :
    conj (positionRow c S (-p) X) = positionRow c S p X := by
  have hPhase : S * c.length * (∑ i, ⟪(-p) i, X i⟫_ℝ) =
      -(S * c.length * ∑ i, ⟪p i, X i⟫_ℝ) := by
    simp only [Pi.neg_apply, inner_neg_left, Finset.sum_neg_distrib, mul_neg]
  simp only [positionRow, hPhase, map_mul, Complex.conj_ofReal, cis, ← Complex.exp_conj,
    Complex.conj_I, Complex.ofReal_neg, map_neg, neg_mul_neg]

/-- The position read commutes with the realized conjugate reflection. -/
theorem atFrame_mate (D : Labels x j) (v : x.H.E) (X : Forty) :
    D.atFrame (x.θ.boundary.symmetry.mate v) X =
      x.θ.boundary.symmetry.mate (D.atFrame v X) := by
  let T := x.θ.boundary.symmetry
  let M := QG.Scalar.Binding.RowMate.mateOp T
  let g : Forty → x.H.E := fun p => positionRow c (physicalS j) p X • D.momentum v p
  have hReal (r : ℝ) (a : ℂ) : conj (r • a) = r • conj a := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  change (∫ p : Forty, positionRow c (physicalS j) p X • D.momentum (T.mate v) p) = M (∫ p, g p)
  calc
    _ = ∫ p : Forty, M (g (-p)) := by
      apply integral_congr_ae
      filter_upwards [frameMomentum_mate D v] with p hp
      rw [hp]
      change _ = M (positionRow c (physicalS j) (-p) X • D.momentum v (-p))
      rw [map_smulₛₗ M, framePositionRow_conj_neg]
      rfl
    _ = ∫ p : Forty, M (g p) :=
      (frameNeg_measurePreserving 40).integral_comp (MeasurableEquiv.neg Forty).measurableEmbedding
        (fun p => M (g p))
    _ = _ := ContinuousLinearMap.integral_comp_commSL hReal M (positionRow_integrable D v X)

end QG.Scalar.Measurements.Laboratory
