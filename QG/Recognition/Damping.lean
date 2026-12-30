import QG.Recognition.Blocks

/-! A continuous spectral contraction. At energy e > b it reduces amplitude by
b/e, so every cost truncation after damping is bounded by the original cost at b. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K : Hilbert} {b d : ℝ}

def attenuation (b e : ℝ) := b / max b e

def damp (b e : ℝ) : ℂ := attenuation b e

theorem attenuationPos (hb : 0 < b) (e : ℝ) : 0 < attenuation b e :=
  div_pos hb (lt_max_of_lt_left hb)

theorem attenuationLe (hb : 0 < b) (e : ℝ) : attenuation b e ≤ 1 :=
  (div_le_one (lt_max_of_lt_left hb)).mpr (le_max_left _ _)

theorem dampBound (hb : 0 < b) (e : ℝ) : ‖damp b e‖ ≤ 1 := by
  rw [damp, Complex.norm_real, Real.norm_of_nonneg (attenuationPos hb e).le]
  exact attenuationLe hb e

theorem dampCont (hb : 0 < b) : Continuous (damp b) :=
  Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_id)
    fun _ => (lt_max_of_lt_left hb).ne')

theorem dampBB (hb : 0 < b) : IsBoundedBorel (damp b) :=
  ⟨(dampCont hb).measurable, 1, dampBound hb⟩

theorem attenuationCost (hb : 0 < b) (d e : ℝ) :
    attenuation b e * (clip d e * attenuation b e) ≤ clip b e := by
  have ha := (attenuationPos hb e).le
  have hu := attenuationLe hb e
  have hc := clipNonneg d e
  refine (mul_le_of_le_one_left (mul_nonneg hc ha) hu).trans ?_
  rcases le_total e b with he | he
  · apply (mul_le_of_le_one_right hc hu).trans
    exact max_le_max le_rfl ((min_le_left e d).trans (min_eq_left he).ge)
  have heq : clip b e = b := by rw [clip, min_eq_right he, max_eq_right hb.le]
  rw [heq]
  apply (mul_le_mul_of_nonneg_right (clipLtId (hb.le.trans he) d) ha).trans
  rw [attenuation, max_eq_right he, mul_comm, div_mul_cancel₀ _ (hb.trans_le he).ne']

theorem dampedCost (B : Spectrum H) (hb : 0 < b) (hd : 0 < d) (v : H.E) :
    (⟪B.bounded (damp b) v, B.bounded (cost d) (B.bounded (damp b) v)⟫_ℂ).re ≤
      (⟪v, B.bounded (cost b) v⟫_ℂ).re := by
  let := B.finite v
  let g (e : ℝ) := attenuation b e * (clip d e * attenuation b e)
  have hg : star (damp b) * (cost d * damp b) = fun e => (g e : ℂ) := by
    ext e
    simp [damp, cost, g]
  have hm := dampBB hb
  have hk := bbMul (costBB hd.le) hm
  rw [boundedMul B (costBB hd.le) hm, boundedPair B hm hk, boundedDiag B (bbMul (bbStar hm) hk),
    hg, integral_complex_ofReal, Complex.ofReal_re, costDiag B hb.le]
  have hi : Integrable g (B.law v) := by
    have h := bbInt (B.law v) (bbMul (bbStar hm) hk)
    rw [hg] at h
    exact h.re
  exact integral_mono hi (clipInt _ hb.le) (attenuationCost hb d)

theorem dampKernel (B : Spectrum H) (hb : 0 < b) (v : H.E) (hv : B.bounded (damp b) v = 0) :
    v = 0 := by
  have h : Graph (B.mult (damp b)) v 0 := by
    rw [B.agrees _ (dampBB hb), everywhereGraph]
    exact hv
  have he : ∀ᵐ e ∂B.law v, damp b e = 0 := (graphZero B (dampBB hb).1).mp h
  have hz : B.law v Set.univ = 0 := by
    rw [ae_iff] at he
    exact measure_mono_null (fun e _ => Complex.ofReal_ne_zero.mpr (attenuationPos hb e).ne') he
  simpa only [B.unit, one_apply_eq_self] using (lawZero B MeasurableSet.univ v).mp hz

variable {R : Type}

theorem jointKernel (J : Unitary K H) (B : Spectrum K) (hb : 0 < b) (x : Idle H R)
    (hx : jointCarry R J B (damp b) x = 0) : x = 0 := by
  apply lp.ext
  funext j
  have he := congrArg (fun y : Idle H R => y j) hx
  change carry J (B.bounded (damp b)) (x j) = 0 at he
  rw [carryApply, map_eq_zero_iff J J.injective] at he
  exact (map_eq_zero_iff J.symm J.symm.injective).mp (dampKernel B hb _ he)

theorem jointCost (J : Unitary K H) (B : Spectrum K) (hb : 0 < b) (hd : 0 < d) (v : Idle H R) :
    let F := jointCarry R J B (damp b)
    (⟪F v, jointCarry R J B (cost d) (F v)⟫_ℂ).re ≤ (⟪v, jointCarry R J B (cost b) v⟫_ℂ).re := by
  intro F
  refine hasSum_le ?_ (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) _ _))
    (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) _ _))
  intro j
  simp only [F, jointCarry, amplifyApply, carryInner]
  rw [carryApply, J.symm_apply_apply]
  exact dampedCost B hb hd _

end QG.Recognition
