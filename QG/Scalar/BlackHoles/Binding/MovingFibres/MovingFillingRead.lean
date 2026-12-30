import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerFilling
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
import QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

/-! Occupation reads for the primary-marker-weighted filling. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.ReserveFibre
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.MovingFillingRead

open MovingFilling MovingFillingFamilies
open private ae_occupation_iff branch from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)

private def vector (i : Fin (N (rowCell a))) : x.H.E :=
  (vacancyFock_singleSector x.F (MovingMarkerFilling.family_valid F c a i)).choose

private theorem vector_on (i : Fin (N (rowCell a))) :
    x.F.wave (size a.val) (vector x F a i) =ᵐ[volume]
      MovingMarkerFilling.fill F c a (size a.val) i :=
  (vacancyFock_singleSector x.F (MovingMarkerFilling.family_valid F c a i)).choose_spec.1

private theorem vector_off (i : Fin (N (rowCell a))) (l : ℕ) (hl : l ≠ size a.val) :
    x.F.wave l (vector x F a i) =ᵐ[volume] 0 :=
  (vacancyFock_singleSector x.F (MovingMarkerFilling.family_valid F c a i)).choose_spec.2 l hl

/-- Read the fixed filling digit on the canonical full occupation measure. -/
def profile (i : Fin (N (rowCell a))) : Lp ℂ 2 occupationMeasure :=
  OccupationRead.read x (vector x F a i)

theorem profile_ae (i : Fin (N (rowCell a))) :
    profile x F a i =ᵐ[occupationMeasure] fun q =>
      MovingMarkerFilling.fill F c a q.1 i q.2.1 q.2.2 := by
  refine (OccupationRead.read_ae x (vector x F a i)).trans (ae_occupation_iff.mpr ?_)
  rintro ⟨l,σ⟩
  by_cases hl : l = size a.val
  · subst l
    exact (vector_on x F a i).mono fun _ h => congrFun h σ
  · filter_upwards [vector_off x F a i l hl] with k hk
    simpa [branch, MovingMarkerFilling.fill, hl] using congrFun hk σ

theorem profile_orthonormal : Orthonormal ℂ (profile x F a) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [profile, profile, (OccupationRead.read x).inner_map_map,
    vacancyFock_pairing x.F (vector_on x F a i) (vector_on x F a j) (vector_off x F a j)]
  split_ifs with hij
  · subst j
    exact MovingMarkerFilling.family_unit F c a i
  · exact MovingMarkerFilling.family_pairing_zero F c
      (Or.inr fun h => hij (Fin.ext h)) (size a.val)

include x in
/-- The raw filling wave has the same full occupation class. -/
theorem memLp (i : Fin (N (rowCell a))) :
    MemLp (fun q : Occupation => MovingMarkerFilling.fill F c a q.1 i q.2.1 q.2.2)
      2 occupationMeasure :=
  (Lp.memLp (profile x F a i)).ae_eq (profile_ae x F a i)

theorem toLp_eq_profile (i : Fin (N (rowCell a))) :
    (memLp x F a i).toLp _ = profile x F a i :=
  Lp.ext ((memLp x F a i).coeFn_toLp.trans (profile_ae x F a i).symm)

theorem recoil_of_nonzero {first : ℕ} {d : ℝ} {P : Space3}
    (hz : a.val.fibreDomain first d P)
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    (i : Fin (N (rowCell a))) (q : Occupation)
    (h : MovingMarkerFilling.fill F c a q.1 i q.2.1 q.2.2 ≠ 0) :
    q ∈ HardFibreProduct.recoilCut c d P := by
  have hf := (MovingMarkerFilling.fill_nonzero_iff F c a q.1 i q.2.1 q.2.2).mp h
  change MovingFilling.fill c (rowCell a).val C τ (F.bin a) q.1 i q.2.1 q.2.2 ≠ 0 at hf
  have hs := MovingFilling.fill_reads p c (F.bands (rowCell a)) F.constant_pos
    (fun j => F.bin_spec a j) q.1 i q.2.1 q.2.2 hf
  have hr : ‖HardFibreProduct.remainderMomentum c q‖ ≤ C * a.val.scale ^ (-1 + 2 * τ : ℝ) :=
    hs.2.2.2.2.1
  have hP := hz.2.2.2.2
  have hd := hz.2.2.1.1
  have hm := norm_sub_le P (HardFibreProduct.remainderMomentum c q)
  exact (show ‖P - HardFibreProduct.remainderMomentum c q‖ < d / 100 by linarith)

end QG.Scalar.Binding.MovingFillingRead
