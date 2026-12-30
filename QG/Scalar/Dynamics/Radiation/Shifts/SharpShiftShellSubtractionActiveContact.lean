import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveBands
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Exact-count joined contacts can be tested against every exterior
spin event before making the total-energy compression. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open private spin_commutes_shell_event from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows
open private position_join_left from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

private theorem exact_exterior_join_ext {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T S : completedHilbert.E →L[ℂ] E)
    (h : ∀ {u v : completedHilbert.E} (hu : InRegion (base c) Vᶜ u)
      (hv : InRegion (base c) V v) {k : ℕ},
      (base c).F.number.P {(k : ℝ)} u = u → T (join hV hu hv) = S (join hV hu hv)) :
    T = S := by
  let N := (base c).F.number
  let R (n : ℕ) := N.P (Iic (n : ℝ))
  have hC (n : ℕ) : T.comp (R n) = S.comp (R n) := by
    apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
    rintro _ ⟨u,v,hu,hv,rfl⟩
    change T (R n (join hV hu hv)) = S (R n (join hV hu hv))
    rw [show R n (join hV hu hv) = _ from join_count hV hu hv n, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let B : Set ℝ := {(k.val : ℝ)}
    let hB : MeasurableSet B := measurableSet_singleton _
    let hC := measurableSet_Iic (a := ((n-k.val : ℕ) : ℝ))
    apply h (k := k.val) (inRegion_project hu ShellObservable.number hB)
      (inRegion_project hv ShellObservable.number hC)
    change (N.P B * N.P B) u = N.P B u
    rw [← N.inter _ _ hB hB, inter_self]
  apply ContinuousLinearMap.ext
  intro v
  have ht := spectrum_Iic_tendsto N v
  refine tendsto_nhds_unique ((T.continuous.tendsto v).comp ht) ?_
  exact ((S.continuous.tendsto v).comp ht).congr
    (fun n => DFunLike.congr_fun (hC n).symm v)

theorem shell_subtraction_contact_event {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {Y : Type} [MeasurableSpace Y]
    (O : SpinShellObservable Y) (hO : O.ignoresActive V) {F : Set Y} (hF : MeasurableSet F)
    (T : Op completedHilbert) (f : ℕ → ℕ → completedHilbert.E → completedHilbert.E → ℂ)
    (hContact : ∀ {u v w z : completedHilbert.E}
      (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
      (hw : InRegion (base c) Vᶜ w) (hz : InRegion (base c) V z)
      {k l : ℕ}, (base c).F.number.P {(k : ℝ)} u = u →
      (base c).F.number.P {(l : ℝ)} w = w →
      ⟪join hV hu hv, T (join hV hw hz)⟫_ℂ = ⟪u,w⟫_ℂ * f k l v z) :
    Commute ((O.spectral completedSectors).P F) T := by
  let P := (O.spectral completedSectors).P F
  have hSelf : P.adjoint = P := (O.spectral completedSectors).symm F hF
  have hCount {k : ℕ} {u : completedHilbert.E}
      (hu : (base c).F.number.P {(k : ℝ)} u = u) :
      (base c).F.number.P {(k : ℝ)} (P u) = P u := by
    let N : Op completedHilbert := (base c).F.number.P {(k : ℝ)}
    have hN : Commute P N :=
      spin_commutes_shell_event O hF ShellObservable.number (measurableSet_singleton _)
    change (N * P) u = P u
    rw [← hN.eq]
    exact congrArg P hu
  change P.comp T = T.comp P
  apply exact_exterior_join_ext (c := c) hV
  intro w z hw hz l hl
  let y := join hV hw hz
  change P (T y) = T (P y)
  have hMat :
      innerSL ℂ (P (T y)) = innerSL ℂ (T (P y)) := by
    apply exact_exterior_join_ext (c := c) hV
    intro u v hu hv k hk
    let x := join hV hu hv
    change ⟪P (T y), x⟫_ℂ = ⟪T (P y), x⟫_ℂ
    apply (star_injective (R := ℂ))
    change (starRingEnd ℂ) ⟪P (T y), x⟫_ℂ = (starRingEnd ℂ) ⟪T (P y), x⟫_ℂ
    rw [inner_conj_symm, inner_conj_symm]
    obtain ⟨hPu, hX⟩ := position_join_left hV O hO hF hu hv
    obtain ⟨hPw, hY⟩ := position_join_left hV O hO hF hw hz
    change P x = _ at hX
    change P y = _ at hY
    rw [← ContinuousLinearMap.adjoint_inner_left P, hSelf, hX, hY,
      hContact hPu hv hw hz (hCount hk) hl,
      hContact hu hv hPw hz hk (hCount hl),
      ← ContinuousLinearMap.adjoint_inner_left P, hSelf]
  exact ext_inner_right ℂ (fun x => DFunLike.congr_fun hMat x)

end QG.Scalar.Dynamics.Radiation
