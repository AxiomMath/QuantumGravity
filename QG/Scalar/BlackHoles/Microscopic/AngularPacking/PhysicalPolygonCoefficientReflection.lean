import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange

/-! Physical reflection of a residual coefficient on the original polygon law. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Opening polygonMeasure)
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalPolygonCoefficientReflection

open PhysicalPolygonRead (Coefficients baseCharge rowMask)
open PhysicalPolygonRowClosure (rowMaskCLM rowMaskCLM_ae)
open PhysicalPolygonPackedMate (reflectBase reflectedCoefficient reflectedCoefficient_reflect_ae)
open PhysicalOrderedFocusedRange (Fibre)
open PhysicalPolygonResidualSupport (ClockFree)
open QG.Scalar.Binding.RowMate (mateOp)
open private reflectBase_preserving reflectBase_involutive from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate
open private shellNeg_preserving from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {P : Opening B s}
  (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)

local notation "μ" => polygonMeasure P.frame.μ
local notation "R" => reflectBase P.polygonChart.mirror

/-- The chart mirror and the residual mate give a bounded conjugate-linear
action on the original coefficient space. -/
def reflect : Coefficients P →SL[starRingEnd ℂ] Coefficients P :=
  let pull := Lp.compMeasurePreservingₗᵢ ℂ R (reflectBase_preserving hm)
  ((mateOp x.θ.boundary.symmetry).compLpL 2 μ).comp pull.toContinuousLinearMap

theorem reflect_ae (V : Coefficients P) :
    ∀ᵐ q ∂μ, reflect hm V q = mate x (V (R q)) := by
  let hR := reflectBase_preserving hm
  let T := mateOp x.θ.boundary.symmetry
  filter_upwards [T.coeFn_compLpL (Lp.compMeasurePreserving R hR V),
    Lp.coeFn_compMeasurePreserving V hR] with q hq hp
  change _ = T (V (R q))
  exact hq.trans (congrArg T hp)

theorem reflect_eq (V : Coefficients P) : reflect hm V = reflectedCoefficient hm V := by
  apply Lp.ext
  have h := (reflectBase_preserving hm).quasiMeasurePreserving.ae (reflectedCoefficient_reflect_ae hm V)
  filter_upwards [reflect_ae hm V, h] with q hq hp
  exact hq.trans (by simpa only [reflectBase_involutive (P := P) q] using hp.symm)

theorem reflect_involutive : Function.Involutive (reflect hm) := by
  intro V
  apply Lp.ext
  filter_upwards [reflect_ae hm (reflect hm V),
    (reflectBase_preserving hm).quasiMeasurePreserving.ae (reflect_ae hm V)] with q hq hp
  rw [hq, hp, reflectBase_involutive (P := P) q]
  exact x.θ.boundary.symmetry.involutive _

/-- The charge remembers the same energy and reversed momentum. -/
def flipCharge (u : Four) : Four := (u.1, -u.2)

private theorem flipCharge_measurable : Measurable flipCharge :=
  measurable_fst.prodMk measurable_snd.neg

theorem reflect_mask {S : Set Four} (hS : MeasurableSet S) (V : Coefficients P) :
    reflect hm (rowMaskCLM hS V) =
      rowMaskCLM (flipCharge_measurable hS) (reflect hm V) := by
  apply Lp.ext
  filter_upwards [reflect_ae hm (rowMaskCLM hS V),
    (reflectBase_preserving hm).quasiMeasurePreserving.ae (rowMaskCLM_ae hS V),
    rowMaskCLM_ae (flipCharge_measurable hS) (reflect hm V), reflect_ae hm V] with q h1 h2 h3 h4
  have he : baseCharge (R q) = flipCharge (baseCharge q) := rfl
  rw [h1, h2, h3]
  simp only [rowMask, he, Set.mem_preimage, h4]
  by_cases hq : flipCharge (baseCharge q) ∈ S
  · rw [ite_eq_left hq, ite_eq_left hq]
  · rw [ite_eq_right hq, ite_eq_right hq]
    exact map_zero (mateOp x.θ.boundary.symmetry)

theorem reflect_inner (U V : Coefficients P) :
    ⟪reflect hm U,reflect hm V⟫_ℂ = conj ⟪U,V⟫_ℂ := by
  simp only [L2.inner_def]
  rw [← integral_conj]
  have hR := reflectBase_preserving hm
  have hmeas : AEStronglyMeasurable (fun q => conj ⟪U q,V q⟫_ℂ) (Measure.map R μ) := by
    rw [hR.map_eq]
    exact Complex.continuous_conj.comp_aestronglyMeasurable (L2.integrable_inner U V).aestronglyMeasurable
  have hIntegral := integral_map hR.measurable.aemeasurable hmeas
  rw [hR.map_eq] at hIntegral
  rw [hIntegral]
  apply integral_congr_ae
  filter_upwards [reflect_ae hm U, reflect_ae hm V] with q hU hV
  rw [hU, hV]
  exact x.θ.boundary.symmetry.anti _ _

private theorem reflected_fibre (g : Mat3) (k : Space3) (ζ : ℝ) (y : Shape41)
    (hF : P.polygonChart.hasScalarFiber g k ζ y) :
    P.polygonChart.hasScalarFiber g (-k) ζ (P.polygonChart.mirror y) := by
  let A := P.polygonChart
  unfold Chart.hasScalarFiber at hF ⊢
  rw [A.reflectedOdd]
  ext ξ
  have he : (g,-k,ζ,A.mirror y,ξ) ∈ A.domain (A.oddShape y) ↔
      (g,k,ζ,y,-ξ) ∈ A.domain (A.oddShape y) := by
    constructor <;> intro h <;>
      simpa [QG.Canonical.PolygonView.reflect, Row.frame, Row.momentum, Row.energy,
        Row.shape, Row.scalar, A.reflection y] using (A.reflected _ _ h).1
  change (g,-k,ζ,A.mirror y,ξ) ∈ A.domain (A.oddShape y) ↔ _
  rw [he, ← mem_ofPred_eq (p := fun ξ => (g,k,ζ,y,ξ) ∈ A.domain (A.oddShape y)), hF]
  cases A.oddShape y
  · simp
  · change (A.scalarWave (-ξ) ≠ 0) ↔ A.scalarWave ξ ≠ 0
    rw [A.scalarProfile.2.1 ξ]

private theorem reflected_arm (g : Mat3) (k : Space3) (ζ : ℝ) (y : Shape41)
    (hf : P.polygonChart.hasScalarFiber g k ζ y) :
    P.polygonChart.armAt (P.polygonChart.mirror y) = P.polygonChart.armAt y := by
  let A := P.polygonChart
  have hex : ∃ ξ, (g,k,ζ,y,ξ) ∈ A.domain (A.oddShape y) := by
    change {ξ | (g,k,ζ,y,ξ) ∈ A.domain (A.oddShape y)} =
      (if A.oddShape y then {ξ | A.scalarWave ξ ≠ 0} else {0}) at hf
    by_cases h : A.oddShape y
    · have hne : ∃ ξ, A.scalarWave ξ ≠ 0 := by
        by_contra hn
        push Not at hn
        have hNorm := A.scalarProfile.2.2.2.1
        simp [hn] at hNorm
      obtain ⟨ξ, hξ⟩ := hne
      refine ⟨ξ, ?_⟩
      change ξ ∈ {ξ | (g,k,ζ,y,ξ) ∈ A.domain (A.oddShape y)}
      rw [hf, ite_eq_left h]
      exact hξ
    · refine ⟨0, ?_⟩
      change (0 : Space3) ∈ {ξ | (g,k,ζ,y,ξ) ∈ A.domain (A.oddShape y)}
      rw [hf, ite_eq_right h]
      exact mem_singleton 0
  obtain ⟨ξ, hξ⟩ := hex
  exact (A.reflected _ _ hξ).2.2

theorem reflect_fibre {z : IdleLaw.Slot} {V : Coefficients P} (h : Fibre z V) :
    Fibre z (reflect hm V) := by
  filter_upwards [reflect_ae hm V, (reflectBase_preserving hm).quasiMeasurePreserving.ae h]
    with q hq hp hn
  have hne : V (R q) ≠ 0 := by
    intro hzero
    apply hn
    rw [hq, hzero]
    exact (mateOp x.θ.boundary.symmetry).map_zero
  obtain ⟨hArm,hFibre⟩ := hp hne
  rcases q with ⟨g,k,ζ,y⟩
  change P.polygonChart.armAt (P.polygonChart.mirror y) = arm z at hArm
  change P.polygonChart.hasScalarFiber g (-k) ζ (P.polygonChart.mirror y) at hFibre
  exact ⟨by simpa only [P.polygonChart.reflection y] using
      (reflected_arm g (-k) ζ (P.polygonChart.mirror y) hFibre).trans hArm,
    by simpa only [neg_neg, P.polygonChart.reflection y] using
      reflected_fibre g (-k) ζ (P.polygonChart.mirror y) hFibre⟩

theorem clockFree_mate {v : x.H.E} (h : ClockFree x s v) : ClockFree x s (mate x v) := by
  intro n
  filter_upwards [QG.Scalar.Binding.vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
    (shellNeg_preserving n).quasiMeasurePreserving.ae (h n)] with k hk hs σ hn
  have hρ : x.F.wave n v (-k) σ ≠ 0 := by
    intro hz
    exact hn ((congrFun hk σ).trans (by simp only [QG.Boson.mateSector, hz, map_zero]))
  have he : clockParticles c (r s.1) (-k) σ = clockParticles c (r s.1) k σ := by
    unfold clockParticles
    exact Finset.filter_congr (fun i _ => by simp only [Pi.neg_apply, frequency, norm_neg])
  exact he.symm.trans (hs σ hρ)

theorem reflect_clockFree {V : Coefficients P} (h : ∀ᵐ q ∂μ, ClockFree x s (V q)) :
    ∀ᵐ q ∂μ, ClockFree x s (reflect hm V q) := by
  filter_upwards [reflect_ae hm V, (reflectBase_preserving hm).quasiMeasurePreserving.ae h]
    with q hq hp
  exact hq ▸ clockFree_mate hp

end QG.Scalar.Microscopic.PhysicalPolygonCoefficientReflection
