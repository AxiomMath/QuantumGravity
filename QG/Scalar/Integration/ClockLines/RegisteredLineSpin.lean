import QG.Scalar.Integration.ClockLines.RegisteredLineSections
import QG.Scalar.Integration.ClockLines.RegisteredLineAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSpinCut

/-! Rest rotation of the screened and packed coefficient on the original line. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.MovingCellInternal (Allowed basis complement split)
open QG.Scalar.Binding.MovingReleaseFibre (extension)
open QG.Scalar.Binding (vacancyIsometryTotals vacancyIsometryTotals_measurePreserving)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.OccupiedTravel (cut)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift withMagnetic signedSpinEntry internalRotate
  internalRotate_apply sectionRotate sectionRotate_ae)
open private lineSection from QG.Scalar.Integration.ClockLines.RegisteredLineExtraction
open private lineSections_ae from QG.Scalar.Integration.ClockLines.RegisteredLineSections

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (S : Split x.H x.H x.H)

local notation "base" => (volume : Measure (ℝ × Space3))
local notation "axis" => (μ.prod (volume : Measure ℝ))
local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

private theorem lineRightCutRotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hpair : ∀ q t, x.F.boost A (S.pair q t) = S.pair (x.F.boost A q) (x.F.boost A t))
    (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    S.right.pull (cut x a d P) (x.F.boost A v) =
      x.F.boost A (S.right.pull (cut x a d ((restLift A hA).momentum.symm P)) v) := by
  let U := x.F.boost A
  let K := S.right.pull (cut x a d P)
  let K' := S.right.pull (cut x a d ((restLift A hA).momentum.symm P))
  have h : K.comp (unitaryOp U) = (unitaryOp U).comp K' := by
    apply ContinuousLinearMap.ext_on S.full
    rintro _ ⟨q, t, rfl⟩
    change K (x.F.boost A (S.pair q t)) = x.F.boost A (K' (S.pair q t))
    simp only [K, K', hpair, S.second, QG.Scalar.Binding.OccupiedSpinCut.cut_rotate x A hA]
  exact DFunLike.congr_fun h v

private theorem lineSection_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hpair : ∀ q t, x.F.boost A (S.pair q t) = S.pair (x.F.boost A q) (x.F.boost A t))
    (a : Cell) (b : ℝ) (u u' : Carrier x μ)
    (hu : ∀ᵐ p : JointIndex ∂joint, u' p = x.F.boost A
      (u (p.1, p.2.1, p.2.2.1, (restLift A hA).momentum.symm p.2.2.2))) :
    ∀ᵐ z ∂base, ∀ᵐ e ∂axis, lineSection x μ S a b u' z e =
      x.F.boost A (lineSection x μ S a b u (vacancyIsometryTotals (restLift A hA).momentum.symm z) e) := by
  let R := (restLift A hA).momentum.symm
  let P := vacancyIsometryTotals R
  have hbase := (vacancyIsometryTotals_measurePreserving R).quasiMeasurePreserving
  filter_upwards [lineSection_ae x μ S a b u', hbase.ae (lineSection_ae x μ S a b u),
    lineSections_ae μ hu] with z hnew hold hjoint
  filter_upwards [hnew, hold, hjoint] with e h' h he
  change a.phase b z.1 • lineSection x μ S a b u (P z) e =
    (if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then
      S.right.pull (cut x a z.1 (R z.2)) (u (e.1, z.1, e.2, R z.2)) else 0) at h
  change u' (e.1, z.1, e.2, z.2) = x.F.boost A (u (e.1, z.1, e.2, R z.2)) at he
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • lineSection x μ S a b u' z e =
    a.phase b z.1 • x.F.boost A (lineSection x μ S a b u (P z) e)
  rw [← map_smul (x.F.boost A), h', h]
  by_cases hcell : e.1.1.1 = a.dyad ∧ a.good z.1 e.2
  · rw [ite_eq_left hcell, ite_eq_left hcell, he]
    exact lineRightCutRotate x S A hA hpair a z.1 z.2 _
  · simp only [ite_eq_right hcell, map_zero]

omit [IsFiniteMeasure μ] in
private theorem lineAdjoint_rotate {N : ℕ} (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 axis)
    (a : Cell) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hpair : ∀ q t, x.F.boost A (S.pair q t) = S.pair (x.F.boost A q) (x.F.boost A t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂axis, (x.F.boost A).symm (read (basis N i) e) =
      ∑ k : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 k •
        read (basis N (withMagnetic i k)) e)
    (v v' : Lp x.H.E 2 axis) (hv : ∀ᵐ e ∂axis, v' e = x.F.boost A (v e)) :
    (extension (split x.H N) S read).toContinuousLinearMap.adjoint v' =
      internalRotate x a A hA N ((extension (split x.H N) S read).toContinuousLinearMap.adjoint v) := by
  let V := (extension (split x.H N) S read).toContinuousLinearMap
  let U := x.F.boost A
  change V.adjoint v' = internalRotate x a A hA N (V.adjoint v)
  apply lp.ext
  funext i
  apply ext_inner_left ℂ
  intro t
  let t₀ := U.symm t
  let P := QG.Witness.pairWith S t₀
  let spin (k : Fin (2 * i.1.2.2.1 + 1)) :=
    signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 k
  let g (k : Fin (2 * i.1.2.2.1 + 1)) (e : Front.Fine × ℝ) :=
    ⟪S.pair (read (basis N (withMagnetic i k)) e) t₀, v e⟫_ℂ
  have hg (k : Fin (2 * i.1.2.2.1 + 1)) : Integrable (g k) axis := by
    let d := read (basis N (withMagnetic i k))
    refine (L2.integrable_inner (𝕜 := ℂ) (P.compLpL 2 axis d) v).congr ?_
    filter_upwards [P.coeFn_compLpL d] with e he
    exact congrArg (fun p => ⟪p, v e⟫_ℂ) he
  calc
    _ = ∫ e, ⟪S.pair (read (basis N i) e) t, v' e⟫_ℂ ∂axis :=
      lineAxis_test x μ S read i t v'
    _ = ∫ e, ∑ k, conj (spin k) * g k e ∂axis := by
      apply integral_congr_ae
      filter_upwards [hv, hread i] with e he hr
      have hp : U (P (U.symm (read (basis N i) e))) = S.pair (read (basis N i) e) t := by
        change x.F.boost A (S.pair ((x.F.boost A).symm (read (basis N i) e)) t₀) = _
        rw [hpair, (x.F.boost A).apply_symm_apply, show x.F.boost A t₀ = t from U.apply_symm_apply t]
      change v' e = U (v e) at he
      rw [he, ← hp, U.inner_map_map]
      change U.symm (read (basis N i) e) = ∑ k, spin k • read (basis N (withMagnetic i k)) e at hr
      rw [hr, map_sum]
      simp only [map_smul, sum_inner, inner_smul_left, g]
      rfl
    _ = ∑ k, conj (spin k) * ⟪t₀, V.adjoint v (withMagnetic i k)⟫_ℂ := by
      rw [integral_finsetSum _ (fun k _ => (hg k).const_mul (conj (spin k)))]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [V]
      rw [integral_const_mul, lineAxis_test x μ S read (withMagnetic i k) t₀ v]
    _ = _ := by
      rw [internalRotate_apply, inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_smul_right]
      congr 1
      simpa only [t₀, U.apply_symm_apply] using
        (U.inner_map_map t₀ (V.adjoint v (withMagnetic i k))).symm

/-- The rest rotation acts on the packed line coefficient through the spin
rotation and the inverse momentum pullback in its original sections. -/
theorem lineCoefficient_rotate {N : ℕ} (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 axis)
    (a : Cell) (b : ℝ) (first : ℕ) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hpair : ∀ q t, x.F.boost A (S.pair q t) = S.pair (x.F.boost A q) (x.F.boost A t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂axis, (x.F.boost A).symm (read (basis N i) e) =
      ∑ k : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 k •
        read (basis N (withMagnetic i k)) e)
    (u u' : Carrier x μ)
    (hu : ∀ᵐ p : JointIndex ∂joint, u' p = x.F.boost A
      (u (p.1, p.2.1, p.2.2.1, (restLift A hA).momentum.symm p.2.2.2))) :
    QG.Scalar.Binding.MovingCellSections.curry x (lineCoefficient x μ S a b read first u') =
      sectionRotate x a A hA N (QG.Scalar.Binding.MovingCellSections.curry x (lineCoefficient x μ S a b read first u)) := by
  apply Lp.ext
  have hbase := (vacancyIsometryTotals_measurePreserving (restLift A hA).momentum.symm).quasiMeasurePreserving
  filter_upwards [lineCoefficient_curry x μ S a b read first hfirst hband u',
    hbase.ae (lineCoefficient_curry x μ S a b read first hfirst hband u),
    sectionRotate_ae x a A hA (QG.Scalar.Binding.MovingCellSections.curry x (lineCoefficient x μ S a b read first u)),
    lineSection_rotate x μ S A hA hpair a b u u' hu] with z hv' hv hrot hz
  rw [hv', hrot, hv]
  exact lineAdjoint_rotate x μ S read a A hA hpair hread _ _ hz

end QG.Scalar.Integration.RegisteredClockBlocks
