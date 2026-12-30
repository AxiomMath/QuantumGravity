import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoff
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The analytic estimates used between adjacent smooth cutoffs. -/

noncomputable section
open MeasureTheory Filter Set QG.ScalarModel QG.Geometry
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 800000

open private lpNorm_pow_eq_moment from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterpolation

private theorem lpNorm_four_square {f : Function3} (hf : Continuous f) :
    lpNorm (fun x => f x ^ 2) 4 volume = lpNorm f 8 volume ^ 2 := by
  have h₄ : lpNorm (fun x => f x ^ 2) 4 volume ^ 4 = ∫ x, ‖f x ^ 2‖ ^ 4 :=
    lpNorm_pow_eq_moment (show Continuous (fun x => f x ^ 2) from hf.pow 2) 4 (by decide)
  have h₈ : lpNorm f 8 volume ^ 8 = ∫ x, ‖f x‖ ^ 8 := lpNorm_pow_eq_moment hf 8 (by decide)
  have he : lpNorm (fun x => f x ^ 2) 4 volume ^ 4 = (lpNorm f 8 volume ^ 2) ^ 4 := by
    rw [h₄, ← pow_mul, h₈]
    apply integral_congr_ae
    exact .of_forall fun x => by simp only [norm_pow, ← pow_mul]
  exact (pow_left_inj₀ lpNorm_nonneg (sq_nonneg _) (by decide)).mp he

private theorem lpNorm_norm_sum_le {ι : Type*} [Fintype ι] (f : ι → Function3) (p : ℝ≥0∞)
    (h₁ : 1 ≤ p) (hf : ∀ i, MemLp (f i) p volume) :
    lpNorm (fun x => ∑ i, ‖f i x‖) p volume ≤ ∑ i, lpNorm (f i) p volume := by
  rw [show (fun x => ∑ i, ‖f i x‖) = (∑ i, fun x => ‖f i x‖) by
    funext x; rw [Finset.sum_apply]]
  exact (lpNorm_sum_le (fun i _ => (hf i).norm) h₁).trans_eq
    (Finset.sum_congr rfl fun i _ => lpNorm_norm (hf i).aestronglyMeasurable p)

private def auxCutoffTest {χ : Function3} (hχ : ContDiff ℝ ∞ χ) (hχK : HasCompactSupport χ)
    {a : Aux} (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j)) (j : AuxiliarySlot) : Test :=
  hχK.mul_right.toSchwartzMap (hχ.mul (ha j))

/-- The (L^4) norm of the eight-slot cutoff Hessian is controlled by the
sum of cutoff source norms for the same physical operator. -/
theorem exists_cutoff_hessian_L4 (c : Constants) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ : Function3} {a : Aux}, ContDiff ℝ ∞ χ →
      HasCompactSupport χ → (∀ j, ContDiff ℝ ∞ (auxiliarySlot a j)) →
      ∑ l : (AuxiliarySlot × Axis) × Axis,
          lpNorm (partialD (partialD (auxiliarySlot (cutAux χ a) l.1.1) l.1.2) l.2) 4 volume ≤
        C * ∑ j : AuxiliarySlot, lpNorm
          (divergence (fun i x => physicalVacuumFlux c (cutAux χ a) x i j)) 4 volume := by
  obtain ⟨C,hC,hEst⟩ := physicalVacuum_hessian_L4 c
  let N : ℝ := Fintype.card ((AuxiliarySlot × Axis) × Axis)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨N * C, mul_pos hN hC, ?_⟩
  intro χ a hχ hχK ha
  let u := auxCutoffTest hχ hχK ha
  have hTest (j : AuxiliarySlot) : ⇑(u j) = auxiliarySlot (cutAux χ a) j := by
    rw [auxiliarySlot_cutAux]
    rfl
  have hAux : ((⇑(u (false,none)), fun l => ⇑(u (false,some l))),
        (⇑(u (true,none)), fun l => ⇑(u (true,some l)))) = cutAux χ a := by
    simp only [hTest, cutAux, auxiliarySlot]
  let M := ∑ j : AuxiliarySlot,
    lpNorm (divergence (fun i x => physicalVacuumFlux c (cutAux χ a) x i j)) 4 volume
  have hBound (l : (AuxiliarySlot × Axis) × Axis) :
      lpNorm (partialD (partialD (auxiliarySlot (cutAux χ a) l.1.1) l.1.2) l.2) 4 volume ≤ C * M := by
    have h := hEst u l.1.1 l.2 l.1.2
    dsimp only at h
    rw [hTest, hAux] at h
    exact h
  refine (Finset.sum_le_sum fun l _ => hBound l).trans_eq ?_
  simp only [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, mul_assoc]

/-- Mixed gradient norms of a compact outer cutoff. Each first derivative
in (L^4) costs a tunable fraction of its diagonal Hessian. The square of
the sum of gradient magnitudes in (L^4) costs only the compact cutoff
supremum times its (L^4) Hessian. -/
theorem cutoff_gradient_L4_and_L8 {χ : Function3} {a : Aux} (hχ : ContDiff ℝ 2 χ)
    (hχK : HasCompactSupport χ) (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hSup : ∀ j x, ‖auxiliarySlot (cutAux χ a) j x‖ ≤ M) :
    let b := cutAux χ a
    let g : (AuxiliarySlot × Axis) → Function3 := fun l => partialD (auxiliarySlot b l.1) l.2
    let G : Function3 := fun x => ∑ l, ‖g l x‖
    let H := ∑ l : AuxiliarySlot × Axis, lpNorm (partialD (g l) l.2) 4 volume
    let V := ∑ j : AuxiliarySlot, lpNorm (auxiliarySlot b j) 4 volume
    lpNorm G 4 volume ≤ ε * H + (9 / (4 * ε)) * V ∧
      lpNorm (fun x => G x ^ 2) 4 volume ≤
        7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M * H := by
  dsimp only
  let b := cutAux χ a
  let g : (AuxiliarySlot × Axis) → Function3 := fun l => partialD (auxiliarySlot b l.1) l.2
  let G : Function3 := fun x => ∑ l, ‖g l x‖
  let H := ∑ l : AuxiliarySlot × Axis, lpNorm (partialD (g l) l.2) 4 volume
  let V := ∑ j : AuxiliarySlot, lpNorm (auxiliarySlot b j) 4 volume
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b j) := by
    rw [auxiliarySlot_cutAux]
    exact hχ.mul (ha j)
  have hbK (j : AuxiliarySlot) : HasCompactSupport (auxiliarySlot b j) := by
    rw [auxiliarySlot_cutAux]
    exact hχK.mul_right
  have hg (l : AuxiliarySlot × Axis) : Continuous (g l) :=
    partialD_continuous ((hb l.1).of_le (by decide)) l.2
  have hgLp (l : AuxiliarySlot × Axis) (p : ℝ≥0∞) : MemLp (g l) p volume :=
    (hg l).memLp_of_hasCompactSupport ((hbK l.1).fderiv_apply ℝ (axis l.2))
  have hG : Continuous G := continuous_finsetSum _ fun l _ => (hg l).norm
  change lpNorm G 4 volume ≤ ε * H + (9 / (4 * ε)) * V ∧
    lpNorm (fun x => G x ^ 2) 4 volume ≤
      7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M * H
  constructor
  · refine (lpNorm_norm_sum_le g 4 (by norm_num) (fun l => hgLp l 4)).trans ?_
    calc
      _ ≤ ∑ l : AuxiliarySlot × Axis, (ε * lpNorm (partialD (g l) l.2) 4 volume +
          (3 / (4 * ε)) * lpNorm (auxiliarySlot b l.1) 4 volume) :=
        Finset.sum_le_sum fun l _ => compact_partialD_lpNorm_four_interpolate (hb l.1) (hbK l.1) l.2 hε
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_prod_type (fun l : AuxiliarySlot × Axis => lpNorm (auxiliarySlot b l.1) 4 volume)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by decide,
          Nat.cast_ofNat, ← Finset.mul_sum, V]
        ring
  · rw [lpNorm_four_square hG]
    calc
      _ ≤ (∑ l, lpNorm (g l) 8 volume) ^ 2 :=
        pow_le_pow_left₀ lpNorm_nonneg (lpNorm_norm_sum_le g 8 (by norm_num) (fun l => hgLp l 8)) _
      _ ≤ (Fintype.card (AuxiliarySlot × Axis) : ℝ) * ∑ l, lpNorm (g l) 8 volume ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun l => lpNorm (g l) 8 volume)
      _ ≤ (Fintype.card (AuxiliarySlot × Axis) : ℝ) *
          ∑ l : AuxiliarySlot × Axis, 7 * M * lpNorm (partialD (g l) l.2) 4 volume := by
        gcongr with l
        exact compact_partialD_lpNorm_eight_sq_le (hb l.1) (hbK l.1) hM (hSup l.1) l.2
      _ = _ := by simp only [← Finset.mul_sum, H]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
