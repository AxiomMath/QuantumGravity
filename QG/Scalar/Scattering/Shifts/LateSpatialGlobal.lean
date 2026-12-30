import QG.Scalar.Scattering.Shifts.LateSpatialZoneBounds
import QG.Scalar.Scattering.Shifts.LateSpatialTransfer
import QG.Scalar.Scattering.LateTime.Angles.LateLocal
import QG.Scalar.Scattering.Shifts.LateShiftTruncate

/-! Local secant bounds on the active region give global Cartesian
kernel prices. Either nonzero endpoint can supply the local estimate. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem lateSpatial_args_dist (ε : ℝ) (k k' : Shell 3) (p p' : Shell 2) :
    ‖((ε,k,p) : LateSpatialArgs) - (ε,k',p')‖ = max ‖k-k'‖ ‖p-p'‖ := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  rw [max_eq_right ((norm_nonneg _).trans (le_max_left _ _))]

set_option maxHeartbeats 650000 in
theorem late_spatial_global {c : Constants} {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (h : ∀ i a s, LateLocal (fun η => {z | LateSpatialZone c η z})
      (fun η z => lateSpatialFormula c B z.1 η i a s z.2.1 z.2.2)) : LateSpatialPrices c B := by
  have hGrow (i : Fin 2) (a : Spins 3) (s : Spins 2) := (h i a s).grow
  choose exponent hexponent using hGrow
  let e (j : Fin 2 × Spins 3 × Spins 2) := exponent j.1 j.2.1 j.2.2
  let n := Finset.univ.sup e
  have hn (i : Fin 2) (a : Spins 3) (s : Spins 2) : exponent i a s ≤ n :=
    Finset.le_sup (f := e) (Finset.mem_univ (i,a,s))
  have hAll := eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun s =>
    hexponent i a s n (hn i a s)
  let M := 2 * max 1 c.hbar
  have hM : 0 < M := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨n+n+1,?_⟩
  filter_upwards [hAll,late_spatial_zone hB hb,Ioc_mem_nhdsGT one_pos,
    Ioc_mem_nhdsGT (inv_pos.mpr hM)] with η hlocal hzone hη hηM
  intro ε hε N i a s
  let F := lateSpatialFormula c B ε η i a s
  let R := (η^n)⁻¹
  let A := 2*R*R
  have hR : 0 ≤ R := inv_nonneg.mpr (pow_nonneg hη.1.le _)
  have hRone : 1 ≤ R := (one_le_inv₀ (pow_pos hη.1 _)).mpr (pow_le_one₀ hη.1.le hη.2)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) hR) hR
  have hRA : R ≤ A := by
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_right hRone hR, hR]
  have hMinv : M ≤ η⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hη.1 hηM.2
  have hPrice (t : ℝ) (ht : t ≤ max 1 c.hbar) : A*t ≤ (η^(n+n+1))⁻¹ := by
    have hD : (η^(n+n+1))⁻¹ = (R*R)*η⁻¹ := by rw [pow_succ,pow_add,mul_inv,mul_inv]
    rw [hD, show A*t = (R*R)*(2*t) by dsimp only [A]; ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)).trans hMinv)
      (mul_nonneg hR hR)
  have hAD : A ≤ (η^(n+n+1))⁻¹ := by
    simpa only [mul_one] using hPrice 1 (le_max_left _ _)
  have hSize (k p) (htot : (total p).2 = (total k).2) : |F k p| ≤ R := by
    by_cases hf : F k p = 0
    · rw [hf,abs_zero]
      exact hR
    have hx := (hzone ε hε i a s k p htot hf).1
    have hdiag : ‖((ε,k,p) : LateSpatialArgs) - (ε,k,p)‖ ≤ η^n := by
      rw [sub_self,norm_zero]
      exact pow_nonneg hη.1.le _
    have hbound := (hlocal i a s (ε,k,p) hx (ε,k,p) hdiag).left
    exact (Real.norm_eq_abs (F k p)).symm.trans_le hbound
  have hNear (k p k' p') (htot : (total p).2 = (total k).2) (hf : F k p ≠ 0)
      (hd : max ‖k-k'‖ ‖p-p'‖ ≤ η^n) : |F k p - F k' p'| ≤ A * max ‖k-k'‖ ‖p-p'‖ := by
    have hx := (hzone ε hε i a s k p htot hf).1
    have hdist := lateSpatial_args_dist ε k k' p p'
    have hbound := (hlocal i a s (ε,k,p) hx (ε,k',p') (hdist.trans_le hd)).diff
    change ‖F k p - F k' p'‖ ≤ R * ‖((ε,k,p) : LateSpatialArgs) - (ε,k',p')‖ at hbound
    rw [Real.norm_eq_abs,hdist] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hRA ((norm_nonneg _).trans (le_max_left _ _)))
  have hLip (k p k' p') (htot : (total p).2 = (total k).2) (htot' : (total p').2 = (total k').2) :
      |F k p - F k' p'| ≤ A * max ‖k-k'‖ ‖p-p'‖ := by
    by_cases hd : max ‖k-k'‖ ‖p-p'‖ ≤ η^n
    · by_cases hf : F k p = 0
      · by_cases hf' : F k' p' = 0
        · rw [hf,hf',sub_self,abs_zero]
          exact mul_nonneg hA ((norm_nonneg _).trans (le_max_left _ _))
        · rw [abs_sub_comm, norm_sub_rev k k', norm_sub_rev p p']
          exact hNear k' p' k p htot' hf' (by
            rw [norm_sub_rev k' k, norm_sub_rev p' p]
            exact hd)
      · exact hNear k p k' p' htot hf hd
    · have hfar : 1 ≤ R * max ‖k-k'‖ ‖p-p'‖ := by
        calc
          1 = R * η^n := (inv_mul_cancel₀ (pow_pos hη.1 n).ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hd) hR
      calc
        _ ≤ |F k p| + |F k' p'| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (F k p) (F k' p')
        _ ≤ R+R := add_le_add (hSize k p htot) (hSize k' p' htot')
        _ = (2*R)*1 := by ring
        _ ≤ (2*R)*(R*max ‖k-k'‖ ‖p-p'‖) :=
          mul_le_mul_of_nonneg_left hfar (mul_nonneg (by norm_num) hR)
        _ = A * max ‖k-k'‖ ‖p-p'‖ := (mul_assoc _ _ _).symm
  refine late_spatial_transfer F hA hAD (hPrice c.hbar (le_max_right _ _)) ?_
    (fun k p ht => (hSize k p ht).trans hRA) hLip (fun k p ht hn => (hzone ε hε i a s k p ht hn).2) ?_
  · intro b o z hne
    refine fieldShiftKernel_support (c := c) (B := B) (ε := ε) (i := i) (a := a) (s := s) b o z ?_
    intro hz
    exact hne (by simp only [lateSpatialKernel,hz,mul_zero])
  · exact fun b o z hz ho => late_spatial_eval hB hb hη.1 N i a s b o z hz ho

end QG.Scalar.Scattering
