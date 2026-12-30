import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
import QG.Scalar.Integration.Emission.RegisteredPolygonContinuation

/-! Propagation of the pre-cut age comparison through the original
coherent join and common translation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening Feed RecoilSpace fieldContinued travelling seed moving)
open QG.Canonical.BH.OldSource (fly)
open QG.Witness (pairNorm pairWith)
open QG.Scalar.Integration (registeredPolygonMoving_norm_le)
open private polygonSeed_read_norm_le from QG.Scalar.Integration.Emission.RegisteredPolygonContinuation
open private restore_le free_le op_le_apply lifted_action forward_continuous restore_continuous
  moving_aestronglyMeasurable pair_aestronglyMeasurable
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private energy_eq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge
open scoped Classical InnerProductSpace

namespace QG.Scalar.Evaporation.ClockContinuedAge

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {P : Opening B s} {b : Radius} {p : Body.Calibration b}

local notation "Signs" => QG.Canonical.PartnerFrame.Signs

private def slotWave (G : Feed p P) (g : Mat3) (a : Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (q : Four) (l : Option P.partnerFrame.Index) (j : Fin P.orient) : x.H.E :=
  P.axes.rotate g a (moving P G.E z (q.1 - opens s) l (seed G g a j))

/-- The original field continuation with an explicit input array for
the old legs. The other legs and the common recoil translation are
the same for every array. -/
def continuedWithOld (G : Feed p P) (g : Mat3) (a : Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : Fin P.orient → RecoilSpace x.H) (q : Four) : x.H.E :=
  restore x 0 q.2 (∑ l, G.place z l
    (∑ j, P.join.mix (q.1 - opens s)
      (P.join.joint.pair (fly x q.1 (v j q)) (slotWave G g a z q l j))))

theorem continue_actual (G : Feed p P) (g : Mat3) (a : Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : x.H.E) :
    continuedWithOld G g a z (fun j => G.precut.apply (G.old j v)) = fieldContinued G v g a z := rfl

private theorem continue_measurable (G : Feed p P)
    (M : QG.Scalar.Microscopic.PhysicalPackedContinuationL2.MeasurableInputs G)
    (g : Mat3) (a : Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : Fin P.orient → RecoilSpace x.H) :
    AEStronglyMeasurable (continuedWithOld G g a z v) volume := by
  let t (q : Four) := q.1 - opens s
  have ht : Measurable t := measurable_fst.sub measurable_const
  unfold continuedWithOld
  refine lifted_action (T := fun v X => restore x 0 X v)
    (fun _ => ContinuousLinearMap.continuous _)
    (fun v => (restore_continuous v).stronglyMeasurable) measurable_snd ?_
  apply Finset.aestronglyMeasurable_fun_sum
  intro l _
  apply (G.place z l).continuous.comp_aestronglyMeasurable
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  refine lifted_action (T := fun v t => P.join.mix t v)
    (fun _ => ContinuousLinearMap.continuous _) M.join ht ?_
  apply pair_aestronglyMeasurable
  · exact lifted_action (T := fun v t => x.F.free (c.length * t) v)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun v => ((forward_continuous x.F.energy c.hbar v).comp
        (continuous_const.mul continuous_id)).stronglyMeasurable)
      measurable_fst (Lp.aestronglyMeasurable _)
  · exact (P.axes.rotate g a).continuous.comp_aestronglyMeasurable
      (moving_aestronglyMeasurable P G.E z l ht aestronglyMeasurable_const)

private theorem continue_norm_le (G : Feed p P) {g : Mat3} (hg : spinFrame g)
    (a : Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : Fin P.orient → RecoilSpace x.H) (q : Four) :
    ‖continuedWithOld G g a z v q‖ ≤ (∑ l, ‖G.place z l‖) * ∑ j, ‖v j q‖ := by
  let S := ∑ j, ‖v j q‖
  have hTravel (l : Option P.partnerFrame.Index) :
      ‖∑ j, P.join.mix (q.1 - opens s)
        (P.join.joint.pair (fly x q.1 (v j q)) (slotWave G g a z q l j))‖ ≤ S := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (op_le_apply _ (P.join.Γ _).1 _).trans ?_
    rw [pairNorm]
    have hOld := free_le (c.length * q.1) (v j q)
    have hnew := registeredPolygonMoving_norm_le G.E z (q.1 - opens s) l (seed G g a j)
    have hseed := polygonSeed_read_norm_le G hg a j
    have hSlot : ‖slotWave G g a z q l j‖ ≤ 1 := by
      rw [slotWave, LinearIsometryEquiv.norm_map]
      linarith
    exact (mul_le_of_le_one_right (norm_nonneg _) hSlot).trans hOld
  unfold continuedWithOld
  refine (restore_le _ _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ =>
    ((G.place z l).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hTravel l) (norm_nonneg _))

private theorem continue_norm_sub_le (G : Feed p P) {g : Mat3} (hg : spinFrame g)
    (a : Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v v' : Fin P.orient → RecoilSpace x.H) :
    ∀ᵐ q ∂volume, ‖continuedWithOld G g a z v q - continuedWithOld G g a z v' q‖ ≤
      (∑ l, ‖G.place z l‖) * ∑ j, ‖(v j - v' j) q‖ := by
  filter_upwards [ae_all_iff.mpr (fun j => Lp.coeFn_sub (v j) (v' j))] with q hq
  have hEq : continuedWithOld G g a z v q - continuedWithOld G g a z v' q =
      continuedWithOld G g a z (v - v') q := by
    unfold continuedWithOld
    rw [← map_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [← map_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply, hq j]
    rw [← map_sub]
    congr 1
    change pairWith P.join.joint (slotWave G g a z q l j) (fly x q.1 (v j q)) -
      pairWith P.join.joint (slotWave G g a z q l j) (fly x q.1 (v' j q)) =
      pairWith P.join.joint (slotWave G g a z q l j) (fly x q.1 (v j q - v' j q))
    simp only [fly, map_sub]
  rw [hEq]
  exact continue_norm_le G hg a z (v-v') q

/-- Continue the original guarded old sections with their translating
cut removed. This yields an age-supported reference and bounds the
squared difference from the actual continued column by the omitted
translating spectrum of the original old sections. -/
theorem exists_age_comparison (G : Feed p P)
    (M : QG.Scalar.Microscopic.PhysicalPackedContinuationL2.MeasurableInputs G)
    {g : Mat3} (hg : spinFrame g) (a : Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : x.H.E) :
    ∃ u : RecoilSpace x.H,
      (∀ᵐ q ∂volume, q.1 ∉ radialWindow s → u q = 0) ∧
      (∫ q, ‖fieldContinued G v g a z q - u q‖ ^ 2) ≤
        (∑ l, ‖G.place z l‖) ^ 2 * (P.orient : ℝ) *
          ∑ j, ∫ η in (QG.Canonical.Precut.translatingWindow s)ᶜ,
            ‖G.precut.fourier (G.precut.guarded (G.old j v)) η‖ ^ 2 := by
  have hguard : tsupport P.radial ⊆ radialWindow s := by
    have hH := ((B.clock.s.slow B.clock.s.h (by simp)).2.2 s.1)
    have hR : 0 < r s.1 := by unfold r; positivity
    have hL : 0 ≤ 4 * r s.1 * B.clock.s.h s.1 := by positivity
    intro t ht
    have h := P.guard.2.2.2 ht
    exact ⟨le_trans (by linarith [pow_nonneg hR.le 4]) (hL.trans h.1), h.2⟩
  let old (j : Fin P.orient) := G.precut.apply (G.old j v)
  let age (j : Fin P.orient) := ClockPrecutAge.ageOnly G.precut (G.old j v)
  let C := ∑ l, ‖G.place z l‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have mem (a' : Fin P.orient → RecoilSpace x.H) :
      MemLp (continuedWithOld G g a z a') 2 volume := by
    have hSum : MemLp (fun q => ∑ j, ‖a' j q‖) 2 volume :=
      memLp_finsetSum _ fun j _ => (Lp.memLp (a' j)).norm
    refine (hSum.const_smul C).mono' (continue_measurable G M g a z a') ?_
    exact ae_of_all _ (continue_norm_le G hg a z a')
  let u := (mem age).toLp (continuedWithOld G g a z age)
  have hu : u =ᵐ[volume] continuedWithOld G g a z age := (mem age).coeFn_toLp
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [hu, ae_all_iff.mpr (fun j => ClockPrecutAge.ageOnly_support G.precut
      (G.old j v) hguard)] with q hq hAge hOut
    rw [hq]
    unfold continuedWithOld
    have hzero (l : Option P.partnerFrame.Index) (j : Fin P.orient) :
        P.join.joint.pair 0 (slotWave G g a z q l j) = 0 :=
      (pairWith P.join.joint (slotWave G g a z q l j)).map_zero
    simp [age, fun j : Fin P.orient => hAge j hOut, fly, hzero]
  · have hd : MemLp (fun q => fieldContinued G v g a z q - u q) 2 volume := by
      rw [← continue_actual]
      exact (mem old).sub (Lp.memLp u)
    have hδ (j : Fin P.orient) : Integrable (fun q => ‖(old j - age j) q‖ ^ 2) volume :=
      (Lp.memLp (old j - age j)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hBudget (j : Fin P.orient) :
        (∫ q, ‖(old j - age j) q‖ ^ 2) ≤ ∫ η in (QG.Canonical.Precut.translatingWindow s)ᶜ,
          ‖G.precut.fourier (G.precut.guarded (G.old j v)) η‖ ^ 2 := by
      rw [← energy_eq]
      exact ClockPrecutAge.apply_ageOnly_error G.precut (G.old j v)
    calc
      _ ≤ ∫ q, (C ^ 2 * (P.orient : ℝ)) * ∑ j, ‖(old j - age j) q‖ ^ 2 := by
        apply integral_mono_ae (hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
          ((integrable_finsetSum _ fun j _ => hδ j).const_mul _)
        filter_upwards [hu, continue_norm_sub_le G hg a z old age] with q hq h
        rw [hq, ← continue_actual]
        refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
        rw [mul_pow, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin P.orient => ‖(old j-age j) q‖))
      _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => hδ j)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hBudget j) (by positivity)

end QG.Scalar.Evaporation.ClockContinuedAge
