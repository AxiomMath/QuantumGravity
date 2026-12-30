import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificate

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

theorem recoil_at_packet_centre_of_rat
    (h : recoilClearedValue (99 / 100 : ℚ) (1 / 2) (1 / 4) =
      recoilClearedTarget (99 / 100 : ℚ) (1 / 4))
    (c : Constants) (d : ℝ) (hd : 0 < d) :
    tree c (fiveShape d (199 / 10000)) (fiveScreen (199 / 10000)) =
      fiveCoefficient c d (199 / 10000) := by
  have hreal := congrArg (Rat.castHom ℝ) h
  rw [map_recoilClearedValue, map_recoilClearedTarget] at hreal
  have hreal' : recoilClearedValue (99 / 100 : ℝ) (1 / 2) (1 / 4) =
      recoilClearedTarget (99 / 100 : ℝ) (1 / 4) := by
    simpa only [Rat.coe_castHom, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hreal
  have hr : (99 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [Set.mem_Ioo]
  have hu := recoilUnit_of_cleared hr hreal'
  rw [show (1 - (99 / 100 : ℝ) ^ 2) = 199 / 10000 by norm_num] at hu
  rw [fiveShape_dilate _ _ hd, tree_dilate c d hd, tree_unit_vertex _ _ _ (by simp [PairIndex]), hu]
  rw [Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  simp only [fiveCoefficient, unitVertexConstants_vertex, one_pow, one_mul,
    show Fintype.card (PairIndex 2 3) = 5 by simp [PairIndex]]
  ring

theorem recoil_at_packet_centre (c : Constants) (d : ℝ) (hd : 0 < d) :
    tree c (fiveShape d (199 / 10000)) (fiveScreen (199 / 10000)) =
      fiveCoefficient c d (199 / 10000) :=
  recoil_at_packet_centre_of_rat recoilClearedValue_at_centre c d hd

end QG.Scalar.Scattering
