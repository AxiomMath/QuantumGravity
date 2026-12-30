import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAxisTest
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation

/-! Rest-rotation covariance of the occupied adjoint and the packed section. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Witness
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (Placement)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedSpinRead

open MovingCellInternal (Allowed basis)
open MovingAttachmentRotation (restLift withMagnetic signedSpinEntry internalRotate
  internalRotate_apply sectionRotate sectionRotate_ae)
open OccupiedExtract (MeasureAxis Read embed coefficient recover readSection_ae)
open OccupiedFourier (Carrier)
open OccupiedSection (sectionMap)
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ) {N : ℕ} (read : Read I j N)
    (a : Cell) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))

local notation "residual" => (Placement.residual (I.released.placement (r j)))

/-- The inverse spin law of the axes yields the physical rotation of every adjoint coordinate. -/
theorem adjoint_rotate (T : Front.Fine × ℝ → Front.Fine × ℝ)
    (hT : MeasurePreserving T (MeasureAxis I j) (MeasureAxis I j))
    (S U : Unitary x.H x.H)
    (hpair : ∀ q t, U ((residual).pair q t) = (residual).pair (S q) (x.F.boost A t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂MeasureAxis I j,
      S.symm (read (basis N i) e) =
        ∑ k : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 k •
          read (basis N (withMagnetic i k)) (T e))
    (v v' : Lp x.H.E 2 (MeasureAxis I j))
    (hv : ∀ᵐ e ∂MeasureAxis I j, v' e = U (v (T e))) :
    (embed I j read).adjoint v' =
      internalRotate x a A hA N ((embed I j read).adjoint v) := by
  apply lp.ext
  funext i
  apply ext_inner_left ℂ
  intro t
  let t₀ := (x.F.boost A).symm t
  let P := pairWith residual t₀
  let spin (k : Fin (2 * i.1.2.2.1 + 1)) :=
    signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 k
  let g (k : Fin (2 * i.1.2.2.1 + 1)) (e : Front.Fine × ℝ) :=
    ⟪(residual).pair (read (basis N (withMagnetic i k)) e) t₀, v e⟫_ℂ
  let G (e : Front.Fine × ℝ) := ∑ k, conj (spin k) * g k e
  have hg (k : Fin (2 * i.1.2.2.1 + 1)) : Integrable (g k) (MeasureAxis I j) := by
    let d := read (basis N (withMagnetic i k))
    refine (L2.integrable_inner (𝕜 := ℂ) (P.compLpL 2 (MeasureAxis I j) d) v).congr ?_
    filter_upwards [P.coeFn_compLpL d] with e he
    exact congrArg (fun p => ⟪p, v e⟫_ℂ) he
  have hG : Integrable G (MeasureAxis I j) :=
    integrable_finsetSum _ fun k _ => (hg k).const_mul (conj (spin k))
  have hmap : (∫ e, G (T e) ∂MeasureAxis I j) = ∫ e, G e ∂MeasureAxis I j := by
    have hm : AEStronglyMeasurable G (Measure.map T (MeasureAxis I j)) := by
      rw [hT.map_eq]
      exact hG.aestronglyMeasurable
    rw [← integral_map hT.measurable.aemeasurable hm, hT.map_eq]
  calc
    _ = ∫ e, ⟪(residual).pair (read (basis N i) e) t, v' e⟫_ℂ ∂MeasureAxis I j :=
      OccupiedAxisTest.adjoint_axis_test I j read i t v'
    _ = ∫ e, G (T e) ∂MeasureAxis I j := by
      apply integral_congr_ae
      filter_upwards [hv, hread i] with e he hr
      have hp : U (P (S.symm (read (basis N i) e))) = (residual).pair (read (basis N i) e) t := by
        change U ((residual).pair (S.symm (read (basis N i) e)) t₀) = _
        rw [hpair, S.apply_symm_apply, show x.F.boost A t₀ = t from (x.F.boost A).apply_symm_apply t]
      rw [he, ← hp, U.inner_map_map]
      change ⟪P (S.symm (read (basis N i) e)), v (T e)⟫_ℂ = G (T e)
      change S.symm (read (basis N i) e) =
        ∑ k, spin k • read (basis N (withMagnetic i k)) (T e) at hr
      rw [hr, map_sum]
      simp only [map_smul, sum_inner, inner_smul_left, G, g]
      rfl
    _ = ∫ e, G e ∂MeasureAxis I j := hmap
    _ = ∑ k, conj (spin k) * ⟪t₀, (embed I j read).adjoint v (withMagnetic i k)⟫_ℂ := by
      change (∫ e, ∑ k, conj (spin k) * g k e ∂MeasureAxis I j) = _
      rw [integral_finsetSum _ (fun k _ => (hg k).const_mul (conj (spin k)))]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul, OccupiedAxisTest.adjoint_axis_test I j read (withMagnetic i k) t₀ v]
    _ = _ := by
      rw [internalRotate_apply, inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_smul_right]
      congr 1
      simpa only [t₀, (x.F.boost A).apply_symm_apply] using
        ((x.F.boost A).inner_map_map t₀ ((embed I j read).adjoint v (withMagnetic i k))).symm

variable [SFinite (I.released.placement (r j)).labelMeasure]

/-- On the installed screened section, rotation of the physical input lifts through the adjoint and packing. -/
theorem curry_coefficient_rotate (T : Front.Fine × ℝ → Front.Fine × ℝ)
    (hT : MeasurePreserving T (MeasureAxis I j) (MeasureAxis I j))
    (S U : Unitary x.H x.H)
    (hpair : ∀ q t, U ((residual).pair q t) = (residual).pair (S q) (x.F.boost A t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂MeasureAxis I j,
      S.symm (read (basis N i) e) =
        ∑ k : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 k •
          read (basis N (withMagnetic i k)) (T e))
    (b : ℝ) (first : ℕ) (hfirst : first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) (u u' : Carrier I j)
    (hu : ∀ᵐ z ∂(volume : Measure (ℝ × Space3)), ∀ᵐ e ∂MeasureAxis I j,
      sectionMap I j a b u' z e =
        U (sectionMap I j a b u (vacancyIsometryTotals (restLift A hA).momentum.symm z) (T e))) :
    MovingCellSections.curry x (coefficient I j read b a first u') =
      sectionRotate x a A hA N (MovingCellSections.curry x (coefficient I j read b a first u)) := by
  rw [recover I j read b a first hfirst hband u', recover I j read b a first hfirst hband u]
  apply Lp.ext
  have hbase := vacancyIsometryTotals_measurePreserving (restLift A hA).momentum.symm
  filter_upwards [hu, readSection_ae I j read b a u',
    hbase.quasiMeasurePreserving.ae (readSection_ae I j read b a u),
    sectionRotate_ae x a A hA (OccupiedExtract.readSection I j read b a u)] with z hz hv' hv hrot
  rw [hv', hrot, hv]
  exact adjoint_rotate I j read a A hA T hT S U hpair hread _ _ hz

end QG.Scalar.Binding.OccupiedSpinRead
