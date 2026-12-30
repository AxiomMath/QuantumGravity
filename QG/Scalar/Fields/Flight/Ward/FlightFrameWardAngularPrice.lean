import QG.Scalar.Fields.Flight.Ward.FlightFrameWardAngularJets
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardMixedJet

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null

set_option autoImplicit false

theorem flight_frame_ward_angular_price {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {L : Set F} (hL : IsCompact L)
    {U : Set QuotientPoint} (hU : IsCompact U)
    {g : E × QuotientPoint × Space3 → ℝ}
    (hg : ∀ x ∈ K, ∀ q ∈ U, ∀ n : Space3, ContDiffAt ℝ ∞ g (x,q,n))
    {v : F × QuotientPoint × Space3 → ℝ}
    (hv : ∀ x ∈ L, ∀ q ∈ U, ∀ n : Space3, ContDiffAt ℝ ∞ v (x,q,n))
    {A : ModeIndex → ℝ} {p : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ j, |A j| ≤ B * (1+(j.degree:ℝ))^p)
    (n k m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ y ∈ L,
      ∀ (j : ModeIndex) (d : Option (Axis × Option Axis)), ∀ q ∈ U,
      (1+(j.degree:ℝ))^m *
        |flightFrameWardMixedJet n k (fun z => A j * ∫ u : Angle,
          g (x,z,u.val) * v (y,z,u.val) * flightFrameWardHarmonic j d u.val ∂solid) q| ≤ C := by
  let H (w : (E × F) × QuotientPoint × Space3) := g (w.1.1,w.2) * v (w.1.2,w.2)
  have hH (w : E × F) (hw : w ∈ K ×ˢ L) (q : QuotientPoint) (hq : q ∈ U) (a : Space3) :
      ContDiffAt ℝ ∞ H (w,q,a) :=
    ((hg w.1 hw.1 q hq a).comp (w,q,a) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).mul
      ((hv w.2 hw.2 q hq a).comp (w,q,a) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  obtain ⟨C,hC,hJet⟩ := flight_frame_ward_angular_jets (hK.prod hL) hU hH n k (m+p)
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro x hx y hy j d q hq
  let W : ℝ := 1 + (j.degree:ℝ)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let P (z : QuotientPoint) :=
    ∫ u : Angle, g (x,z,u.val) * v (y,z,u.val) * flightFrameWardHarmonic j d u.val ∂solid
  have hP : W^(m+p) * |flightFrameWardMixedJet n k P q| ≤ C :=
    hJet (x,y) ⟨hx,hy⟩ j d q hq
  change W^m * |flightFrameWardMixedJet n k (fun z => A j * P z) q| ≤ B*C
  rw [flight_frame_ward_mixed_scale, abs_mul]
  calc
    _ ≤ W^m * ((B*W^p) * |flightFrameWardMixedJet n k P q|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA j) (abs_nonneg _)) (pow_nonneg hW _)
    _ = B * (W^(m+p) * |flightFrameWardMixedJet n k P q|) := by rw [pow_add]; ring
    _ ≤ B*C := mul_le_mul_of_nonneg_left hP hB

end QG.Scalar.Fields
