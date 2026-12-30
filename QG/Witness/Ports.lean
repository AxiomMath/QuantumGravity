import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import QG.Witness.Continuation

/-! Volume V · Trials. Complete a contraction to an isometry on the direct sum of success
and failure ports. The binary read keeps the vector in its actual port for subsequent
operations. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace Classical
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert}

/-- The failure port retains the input system. -/
abbrev ports (K H : Hilbert) : Hilbert where
  E := WithLp 2 (K.E × H.E)

def defect (L : Between H K) : Op H := CFC.sqrt (1 - L.adjoint.comp L)

theorem defectPositive (L : Between H K) : 0 ≤ defect L := CFC.sqrt_nonneg _

theorem residualPositive {L : Between H K} (h : ‖L‖ ≤ 1) :
    0 ≤ 1 - L.adjoint.comp L := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨?_,fun v => ?_⟩
  · rw [IsSelfAdjoint,star_sub,star_one,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  change 0 ≤ RCLike.re ⟪(1 - L.adjoint.comp L) v,v⟫_ℂ
  rw [sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left,map_sub,inner_self_eq_norm_sq,
    inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
    ((L.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h)) 2)

theorem defectMass {L : Between H K} (h : ‖L‖ ≤ 1) (v : H.E) :
    ‖L v‖ ^ 2 + ‖defect L v‖ ^ 2 = ‖v‖ ^ 2 := by
  have he : defect L (defect L v) = (1 - L.adjoint.comp L) v := congrArg
    (fun B : Op H => B v) (CFC.sqrt_mul_sqrt_self _ (residualPositive h))
  have hs : ⟪defect L v,defect L v⟫_ℂ = ⟪v,defect L (defect L v)⟫_ℂ :=
    (defectPositive L).isSelfAdjoint.isSymmetric v _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (defect L v),hs,he,sub_apply,one_apply_eq_self,
    ContinuousLinearMap.comp_apply,inner_sub_right,ContinuousLinearMap.adjoint_inner_right,
    map_sub,inner_self_eq_norm_sq,inner_self_eq_norm_sq,add_sub_cancel]

def kept (L : Between H K) : Between H (ports K H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K.E H.E).symm.toContinuousLinearMap.comp (L.prod 0)

def lost (L : Between H K) : Between H (ports K H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K.E H.E).symm.toContinuousLinearMap.comp ((0 : Between H K).prod
    (defect L))

theorem keptMass (L : Between H K) (v : H.E) : ‖kept L v‖ ^ 2 = ‖L v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖L v‖ ^ 2 + ‖(0 : H.E)‖ ^ 2 = _
  simp

theorem lostMass (L : Between H K) (v : H.E) : ‖lost L v‖ ^ 2 = ‖defect L v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : K.E)‖ ^ 2 + ‖defect L v‖ ^ 2 = _
  simp

def portInstrument (L : Between H K) (h : ‖L‖ ≤ 1) :
    Instrument H (ports K H) Unit Bool :=
  binaryInstrument (kept L) (lost L) fun v => by rw [keptMass,lostMass,defectMass h]

theorem portRead (L : Between H K) (h : ‖L‖ ≤ 1) (b : Bool) (T : Op (ports K H)) :
    ((portInstrument L h).event () {b}).pull T =
      sandwich (if b then kept L else lost L) T := by
  cases b <;> simp [portInstrument,binaryInstrument,twoBranch,selected,add_apply,sandwichZero]

def portColumn (L : Between H K) (h : ‖L‖ ≤ 1) : Iso H (ports K H) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (K.E × H.E)).symm.toLinearMap.comp
    (L.toLinearMap.prod (defect L).toLinearMap)
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact defectMass h v

theorem portDifference {L M : Between H K} (hl : ‖L‖ ≤ 1) (hm : ‖M‖ ≤ 1) (v : H.E) :
    ‖portColumn L hl v - portColumn M hm v‖ ^ 2 =
      ‖L v - M v‖ ^ 2 + ‖defect L v - defect M v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

variable {ι : Type} {l : Filter ι} {A : ι → Between H K} {B : Between H K}

/-- On any reached input where the comparison is lossless, the
error of the detected arm alone suffices. -/
theorem portLimitAt (ha : ∀ i, ‖A i‖ ≤ 1) (hb : ‖B‖ ≤ 1) (v : H.E) (hv : ‖B v‖ = ‖v‖)
    (h : Tendsto (fun i => A i v) l (𝓝 (B v))) :
    Tendsto (fun i => portColumn (A i) (ha i) v) l (𝓝 (portColumn B hb v)) := by
  have hz : defect B v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by have := defectMass hb v; rw [hv] at this; exact add_left_cancel (this.trans (add_zero _).symm)))
  have hd : Tendsto (fun i => ‖defect (A i) v‖ ^ 2) l (𝓝 0) := by
    have ht := tendsto_const_nhds (x := ‖v‖ ^ 2) |>.sub (h.norm.pow 2)
    rw [hv,sub_self] at ht
    exact ht.congr fun i => sub_eq_of_eq_add' (defectMass (ha i) v).symm
  have ht := ((h.sub_const (B v)).norm.pow 2).add hd
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs : Tendsto (fun i => Real.sqrt (‖A i v - B v‖ ^ 2 + ‖defect (A i) v‖ ^ 2))
      l (𝓝 0) := by simpa using ht.sqrt
  refine hs.congr ?_
  intro i
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (portColumn (A i) (ha i) v - portColumn B hb v)),
    portDifference,hz,sub_zero]

end QG.Witness
