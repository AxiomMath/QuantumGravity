import QG.Scalar.Scattering.Transport.FieldFittedTarget
import QG.Scalar.Scattering.AnnularFrames.FieldFrameImage
import QG.Scalar.Scattering.Products.FieldExcessFamilies
import QG.Scalar.Scattering.Transport.FieldTransport
import QG.Scalar.Scattering.UpperClock.Operators.PhysicalRadialComparison
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedReference

/-! The lower group and upper insertion fix the complementary images.
Both parts of the frame exchange disappear on these images in norm. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay UpperClock LogMass
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private lower_apply_cell from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedReference

variable {c : Constants} {x : Realized c} {M : Canonical.RadialDelay.UpperMesh} {ϑ : Cutoff}
  {V : CellReserve.Data x M ϑ} {j : ℕ} {T : Op x.H} {u : ℝ → x.H.E}
  {d : Design c M} {p : Packets x} {A : CollisionData} {f : Factors x}
  {L : LowerClock.Data p A ϑ canonicalActiveBands (c.mass * M.B)}
  {U : UpperClock.Data d V}

theorem FieldReserveMap.cell (h : FieldReserveMap V j T) (v : x.H.E) :
    cellProjection x M j (T v) = T v := by
  have he := DFunLike.congr_fun (V.inCell j) (T v)
  rwa [mul_apply_eq_comp, h.fixed] at he

private theorem fieldFrame_on_reserve (h : FieldReserveMap V j T)
    (B : CellFrame.FibreFrame c M) (Q : Op x.H) (hQ : CellFrame.IsProjection Q)
    (hp : B.projects x Q) (hc : Commute Q (cellProjection x M j))
    (hu : u ∈ fieldFamilies x) :
    Tendsto (fun t => Q (T (u t))) (cocompact ℝ) (𝓝 0) := by
  unfold fieldFamilies at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k,e,v,rfl⟩ := hu
    refine (fieldFrameImage B Q hQ hp j hc T h.vacuum h.spatial e v).congr fun t => ?_
    have he := DFunLike.congr_fun hc.eq.symm (T (e.family x v t))
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, h.cell] at he
  | zero => simp
  | add u v _ _ hu hv => simpa only [Pi.add_apply, map_add, zero_add] using hu.add hv
  | smul z u _ hu => simpa only [Pi.smul_apply, map_smul, smul_zero] using hu.const_smul z

theorem FieldReserveMap.swap (h : FieldReserveMap V j T) {X : Op x.H}
    (F : CellFrame.Data x M X) (hu : u ∈ fieldFamilies x) :
    Tendsto (fun t => F.swap (T (u t)) - T (u t)) (cocompact ℝ) (𝓝 0) := by
  have hq := fieldFrame_on_reserve h F.sourceFrame F.Qa F.sourceProjection F.sourceFibres
    (F.cells j).1 hu
  have ha := fieldFrame_on_reserve h F.activeFrame F.Pa F.activeProjection F.activeFibres
    (F.cells j).2.1 hu
  have ht := ((((F.Jw.continuous.tendsto 0).comp hq).add
    ((F.Jw.adjoint.continuous.tendsto 0).comp ha)).sub hq).sub ha
  simp only [map_zero, zero_add, sub_zero] at ht
  refine ht.congr fun t => ?_
  simp only [Function.comp_apply, F.swap_apply]
  abel

/-- The actual tail fixes radial terms modulo an error tending to zero. -/
theorem FieldReserveMap.tail (h : FieldReserveMap V j T)
    (hl : ∀ i v, L.apply (cellProjection x M i v) = cellProjection x M i v)
    (U : UpperClock.Data d V) (hu : u ∈ fieldFamilies x) :
    Tendsto (fun t => U.insert.run 1 (U.frame.swap (L.apply (T (u t)))) - T (u t))
      (cocompact ℝ) (𝓝 0) := by
  have hL (v : x.H.E) : L.apply (T v) = T v := by
    simpa only [h.cell] using hl j (T v)
  have hU (v : x.H.E) : U.insert.run 1 (T v) = T v := by
    have hp := DFunLike.congr_fun (protectedSpace_reserve V U.frame j) (T v)
    rw [mul_apply_eq_comp, h.fixed] at hp
    simpa only [hp] using U.fixed j (T v)
  have ht := ((U.insert.run 1).continuous.tendsto 0).comp (h.swap U.frame hu)
  rw [map_zero] at ht
  exact ht.congr fun t => by rw [Function.comp_apply, map_sub, hU, hL]

theorem PhysicalRadialBounds.fieldFittedTail (h : PhysicalRadialBounds L U)
    (hf : f.radial = RadialProduct.comparison L U) (out : Bool) :
    FieldAction out (fieldFittedTarget V) (fieldFittedTarget V)
      (unitaryOp ((L.apply.trans U.frame.swap).trans (U.insert.run 1))) := by
  let R := RadialProduct.assemble L U h.mass h.above h.outside h.shift hf
  intro u hu
  change FieldFitted V u at hu
  induction hu with
  | split hu => exact fieldFamilies_to_fitted V (h.fieldAfterFit out _ hu)
  | radial hT hu =>
    apply fieldClose_of_sub (fieldClose_base out (P := fieldFittedTarget V) (FieldFitted.radial hT hu))
    exact (hT.tail (L := L) (lower_apply_cell R) U hu).mono_left (times_le_cocompact out)
  | add _ _ ih ik =>
    simp only [Pi.add_apply, map_add]
    exact (fieldClose out (fieldFittedTarget V)).add_mem ih ik

/-- Reduction of the remaining transport premise of splitting_fieldLimits
to the fitted comparison and the outer regular factor, on the same cut. -/
theorem PhysicalRadialBounds.fieldOuter (h : PhysicalRadialBounds L U)
    (hf : f.radial = RadialProduct.comparison L U) (Q : Unitary x.H x.H)
    (hQ : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp Q))
    (hfit : ∀ out, FieldAction out (fieldFamilies x) (fieldFittedTarget V) (unitaryOp U.fit.map))
    (n : ℕ) (hn : 2 ≤ n) (out : Bool) (u : ℝ → x.H.E) (hu : FieldExcess x n u) :
    FieldApproximation x (FieldOutput x ϑ) out
      (fun t => Scattering.fieldOuter x f Q t (u t)) := by
  unfold Scattering.fieldOuter
  rw [hf]
  apply fieldFittedOutput (V := V)
  exact (h.fieldFittedTail hf out).close ((hfit out).close
    ((fieldBeforeFit p A d ϑ out).close (hQ out u (hu.families hn))))

end QG.Scalar.Scattering
