import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! The forty scalar legs have even sign, so the position read intertwines the physical sign. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private labelSectors splitHigh_pull from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem frameWeight_append {m : ℕ} (a : Spins m) :
    QG.Scalar.Binding.RowSign.weight (Fin.append (fun _ : Fin 40 => sc) a) = QG.Scalar.Binding.RowSign.weight a := by
  unfold QG.Scalar.Binding.RowSign.weight
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, ite_true, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

private theorem frameMomentum_sign (D : Labels x j) (v : x.H.E) :
    D.momentum (x.θ.boundary.symmetry.sign v) =ᵐ[volume]
      fun p => x.θ.boundary.symmetry.sign (D.momentum v p) := by
  let T := x.θ.boundary.symmetry
  have hSector (m : ℕ) : ∀ᵐ p : Forty ∂volume,
      x.F.wave m (D.momentum (T.sign v) p) =ᵐ[volume] x.F.wave m (T.sign (D.momentum v p)) := by
    filter_upwards [(D.reads (T.sign v)).2.2 m, (D.reads v).2.2 m,
      splitHigh_pull (D.selects (40 + m) (T.sign v)), splitHigh_pull (D.selects (40 + m) v),
      splitHigh_pull (QG.Scalar.Binding.RowSign.wave_sign T (40 + m) v)] with p hReadSign hRead hSelectSign hSelect hSource
    filter_upwards [hReadSign, hRead, hSelectSign, hSelect, hSource,
      QG.Scalar.Binding.RowSign.wave_sign T m (D.momentum v p)] with k hReadSign hRead hSelectSign hSelect hSource hSign
    funext a
    rw [congrFun hReadSign a, hSign a, congrFun hRead a]
    simp only [splitHigh]
    split_ifs with hp
    · rw [hSelectSign, hSelect]
      split_ifs
      · rw [hSource, frameWeight_append]
        ring
      · simp
    · simp
  exact (ae_all_iff.mpr hSector).mono fun p hp => (labelSectors x).ext hp

/-- Reading the selected frame commutes with the actual scalar reflection. -/
theorem atFrame_sign (D : Labels x j) (v : x.H.E) (X : Forty) :
    D.atFrame (x.θ.boundary.symmetry.sign v) X =
      x.θ.boundary.symmetry.sign (D.atFrame v X) := by
  let T := x.θ.boundary.symmetry
  unfold Labels.atFrame
  calc
    _ = ∫ p : Forty, T.sign.toLinearIsometry
        (positionRow c (physicalS j) p X • D.momentum v p) := by
      apply integral_congr_ae
      filter_upwards [frameMomentum_sign D v] with p hp
      rw [hp]
      exact (map_smul T.sign.toLinearIsometry _ _).symm
    _ = _ := T.sign.toLinearIsometry.integral_comp_comm _

end QG.Scalar.Measurements.Laboratory
