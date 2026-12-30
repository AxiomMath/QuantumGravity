import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeLapseClock

/-! Lapse and clock readings of an unrestricted Lie displacement. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame Harmonics ModeIndex readScalar)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private seedPolarLie_quotientLinear from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimRaw

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

open private seedPolarLie_weightedRead from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimLapseClock

theorem flight_frame_ward_clock
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} {ξ : Four → Four}
    (ha : a ∈ (P.realize hχ hz).patch)
    (hξ : ∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap (P.realize hχ hz).q a n.val))
    (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    let X := P.polarLieCoordinate ξ
    let α := seedPolarLieAlpha H j X
    let β := seedPolarLieBeta H j X
    let k := P.fields.k
    let d (q : QuotientPoint) := P.fields.V q/q.2
    let L := seedMasterReadLapse D H j (ScalarModel.Null.lie D.g ξ) a
    let w := seedMasterReadClock D H j (ScalarModel.Null.lie D.g ξ) a
    L = fderiv ℝ α a (1,0) + fderiv ℝ β a (0,1) +
      (fderiv ℝ k a (1,0)*α a + fderiv ℝ k a (0,1)*β a) / k a +
      d a * fderiv ℝ α a (0,1) ∧
    w = a.2*(fderiv ℝ d a (1,0)*α a + fderiv ℝ d a (0,1)*β a +
      d a*fderiv ℝ α a (1,0) + 2*fderiv ℝ β a (1,0) - d a*fderiv ℝ β a (0,1)
      - (d a)^2 * fderiv ℝ α a (0,1)) := by
  intro D X α β k d L w
  let r := a.2
  have hU : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  have hr : 0 < r := ha.2.2
  have hk₀ : k a ≠ 0 := (P.fields.k_pos a hU).ne'
  have hξ₁ (n : Angle) := (hξ n).of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 1 hξ₁ n
  let α₀ (n : Space3) := (X (a,n)).1.1
  let β₀ (n : Space3) := (X (a,n)).1.2
  let αu (n : Space3) := (fderiv ℝ X (a,n) ((1,0),0)).1.1
  let αr (n : Space3) := (fderiv ℝ X (a,n) ((0,1),0)).1.1
  let βr (n : Space3) := (fderiv ℝ X (a,n) ((0,1),0)).1.2
  let βu (n : Space3) := (fderiv ℝ X (a,n) ((1,0),0)).1.2
  have hA (n : Angle) : ContinuousAt α₀ n.val := (hX n).fst.fst.continuousAt.comp
    (f := fun y : Space3 => (a,y)) (continuous_const.prodMk continuous_id).continuousAt
  have hB (n : Angle) : ContinuousAt β₀ n.val := (hX n).fst.snd.continuousAt.comp
    (f := fun y : Space3 => (a,y)) (continuous_const.prodMk continuous_id).continuousAt
  have hJet (n : Angle) (v : QuotientPoint) :
      ContinuousAt (fun y : Space3 => fderiv ℝ X (a,y) (v,0)) n.val :=
    (((hX n).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt.comp
      (f := fun y : Space3 => (a,y)) (continuous_const.prodMk continuous_id).continuousAt
  have hAu (n : Angle) : ContinuousAt αu n.val := (hJet n (1,0)).fst.fst
  have hAr (n : Angle) : ContinuousAt αr n.val := (hJet n (0,1)).fst.fst
  have hBr (n : Angle) : ContinuousAt βr n.val := (hJet n (0,1)).fst.snd
  have hBu (n : Angle) : ContinuousAt βu n.val := (hJet n (1,0)).fst.snd
  let ku := fderiv ℝ k a (1,0)
  let kr := fderiv ℝ k a (0,1)
  let K := fun a => k a*d a
  let Ku := fderiv ℝ K a (1,0)
  let Kr := fderiv ℝ K a (0,1)
  let T (n : Space3) := polarFrame D.q a n (1,0) 0
  let R (n : Space3) := polarFrame D.q a n (0,1) 0
  let V := ScalarModel.Null.lie D.g ξ
  let C (n : Space3) := metricPair (V (radialMap D.q a n)) (T n) (T n)
  have hPoint (n : Angle) : seedRicciLapse D V (a,n.val) =
      (ku/k a)*α₀ n.val + (kr/k a)*β₀ n.val + αu n.val + βr n.val + d a * αr n.val ∧
      C n.val = -Ku*α₀ n.val - Kr*β₀ n.val - 2*k a*(d a*αu n.val+βu n.val) := by
    have h := P.polarLieMetric_clock hχ hz (p := (a,n.val)) ha
      (mem_sphere_zero_iff_norm.mp n.property) (hξ₁ n)
    constructor
    · change -metricPair (V (radialMap D.q a n.val)) (T n.val) (R n.val) / k a = _
      have hl : metricPair (ScalarModel.Null.lie D.g ξ (radialMap D.q a n.val)) (T n.val) (R n.val) =
          -fderiv ℝ k a (X (a,n.val)).1 - k a*(αu n.val +
            d a*αr n.val + βr n.val) := h.1
      rw [hl,seedPolarLie_quotientLinear]
      change _ = (ku/k a)*α₀ n.val + (kr/k a)*β₀ n.val + αu n.val + βr n.val + d a * αr n.val
      dsimp only [ku,kr,α₀,β₀]
      field_simp [hk₀]
      ring
    · change metricPair (V (radialMap D.q a n.val)) (T n.val) (T n.val) = _
      have hw : metricPair (ScalarModel.Null.lie D.g ξ (radialMap D.q a n.val)) (T n.val) (T n.val) =
          -fderiv ℝ K a (X (a,n.val)).1 - 2*k a*(d a*αu n.val + βu n.val) := h.2
      rw [hw,seedPolarLie_quotientLinear]
      dsimp only [Ku,Kr,α₀,β₀]
      ring
  let fL : Fin 5 → Space3 → ℝ := ![α₀,β₀,αu,βr,αr]
  let sL : Fin 5 → ℝ := ![ku/k a,kr/k a,1,1,d a]
  let fC : Fin 4 → Space3 → ℝ := ![α₀,β₀,αu,βu]
  let sC : Fin 4 → ℝ := ![-Ku,-Kr,-2*k a*d a,-2*k a]
  have hL : L = (ku/k a)*α a + (kr/k a)*β a +
      readScalar H j αu + readScalar H j βr + d a * readScalar H j αr := by
    have h := seedPolarLie_weightedRead H j sL fL (fun i n => by
      fin_cases i <;> first | exact hA n | exact hB n | exact hAu n | exact hBr n | exact hAr n)
    have hEq : L = readScalar H j (fun n => ∑ i, sL i*fL i n) := by
      unfold L seedMasterReadLapse readScalar
      apply integral_congr_ae
      exact .of_forall fun n => congrArg (· * H.atMode j n.val) (show
        seedRicciLapse D V (a,n.val) = ∑ i, sL i*fL i n.val by
          rw [(hPoint n).1]
          simp [sL,fL,Fin.sum_univ_five])
    rw [hEq,h]
    simp [sL,fL,Fin.sum_univ_five,α,β,seedPolarLieAlpha,seedPolarLieBeta,α₀,β₀]
  have hC : readScalar H j C = -Ku*α a - Kr*β a -
      2*k a*(d a*readScalar H j αu + readScalar H j βu) := by
    have h := seedPolarLie_weightedRead H j sC fC (fun i n => by
      fin_cases i <;> first | exact hA n | exact hB n | exact hAu n | exact hBu n)
    have hEq : readScalar H j C = readScalar H j (fun n => ∑ i, sC i*fC i n) := by
      unfold readScalar
      apply integral_congr_ae
      exact .of_forall fun n => congrArg (· * H.atMode j n.val) (show
        C n.val = ∑ i, sC i*fC i n.val by
          rw [(hPoint n).2]
          simp [sC,fC,Fin.sum_univ_four]
          ring)
    rw [hEq,h]
    simp [sC,fC,Fin.sum_univ_four,α,β,seedPolarLieAlpha,seedPolarLieBeta,α₀,β₀]
    ring
  have hAu' : readScalar H j αu = fderiv ℝ α a (1,0) := (seedPolarLie_scalarJets H j hX (1,0)).1.symm
  have hAr' : readScalar H j αr = fderiv ℝ α a (0,1) := (seedPolarLie_scalarJets H j hX (0,1)).1.symm
  have hBr' : readScalar H j βr = fderiv ℝ β a (0,1) := (seedPolarLie_scalarJets H j hX (0,1)).2.symm
  have hBu' : readScalar H j βu = fderiv ℝ β a (1,0) := (seedPolarLie_scalarJets H j hX (1,0)).2.symm
  rw [hAu',hBr',hAr'] at hL
  rw [hAu',hBu'] at hC
  refine ⟨?_,?_⟩
  · rw [hL]
    dsimp only [ku,kr]
    field_simp [hk₀]
    ring
  · have hInt (G : Space3 → ℝ) (hG : ∀ n : Angle, ContinuousAt G n.val) :
        Integrable (fun n : Angle => G n.val * H.atMode j n.val) solid :=
      flatFace_integrableSphere_of_continuousAt (fun n =>
        (hG n).mul (H.smooth j.degree j.component 0).continuous.continuousAt)
    have hI₁ : Integrable (fun n : Angle => C n.val * H.atMode j n.val) solid := by
      refine (hInt (fun n => -Ku*α₀ n - Kr*β₀ n - 2*k a*(d a*αu n+βu n))
        (fun n => (((hA n).const_mul (-Ku)).sub ((hB n).const_mul Kr)).sub
          ((((hAu n).const_mul (d a)).add (hBu n)).const_mul (2*k a)))).congr ?_
      exact .of_forall fun n => congrArg (· * H.atMode j n.val) (hPoint n).2.symm
    have hI₂ : Integrable (fun n : Angle => seedRicciLapse D V (a,n.val) * H.atMode j n.val) solid := by
      refine (hInt (fun n => ku/k a*α₀ n + kr/k a*β₀ n + αu n + βr n + d a*αr n)
        (fun n => (((((hA n).const_mul (ku/k a)).add ((hB n).const_mul (kr/k a))).add
          (hAu n)).add (hBr n)).add ((hAr n).const_mul (d a)))).congr ?_
      exact .of_forall fun n => congrArg (· * H.atMode j n.val) (hPoint n).1.symm
    have hRead : w = -r * readScalar H j C / D.k a - D.V a*L := by
      unfold w seedMasterReadClock readScalar
      have hIntegrand (n : Angle) : seedRicciClock D V (a,n.val) * H.atMode j n.val =
          (-r/D.k a) * (C n.val * H.atMode j n.val) -
          D.V a * (seedRicciLapse D V (a,n.val) * H.atMode j n.val) := by
        change (-r*C n.val/D.k a - D.V a*seedRicciLapse D V (a,n.val)) * H.atMode j n.val = _
        ring
      change (∫ n : Angle, seedRicciClock D V (a,n.val) * H.atMode j n.val ∂solid) = _
      simp only [hIntegrand]
      rw [integral_sub (hI₁.const_mul _) (hI₂.const_mul _),integral_const_mul,integral_const_mul]
      change _ = -r * (∫ n : Angle, C n.val * H.atMode j n.val ∂solid) / D.k a -
        D.V a * (∫ n : Angle, seedRicciLapse D V (a,n.val) * H.atMode j n.val ∂solid)
      ring
    rw [hRead]
    have hKa : D.k a = k a := rfl
    have hDa : D.V a = r*d a := by
      change P.fields.V a = r*(P.fields.V a/r)
      field_simp [hr.ne']
    have hN := (P.open_u.prod P.open_s).mem_nhds hU
    have hkd := ((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hN).differentiableAt_one
    have hVd := ((contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt hN).differentiableAt_one
    have hdd : DifferentiableAt ℝ d a := by
      have hRad : DifferentiableAt ℝ (fun q : QuotientPoint => q.2) a := differentiableAt_snd
      change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.V q/q.2) a
      simp_rw [div_eq_mul_inv]
      exact hVd.fun_mul (hRad.inv (show (fun q : QuotientPoint => q.2) a ≠ 0 from hr.ne'))
    have hK (p : QuotientPoint) : fderiv ℝ K a p = k a*fderiv ℝ d a p + d a*fderiv ℝ k a p := by
      rw [show fderiv ℝ K a = _ from fderiv_fun_mul hkd hdd]
      rfl
    rw [hKa,hDa,hC,hL]
    dsimp only [Ku,Kr,ku,kr]
    rw [hK,hK]
    field_simp [hk₀]
    ring

end QG.Scalar.Fields
