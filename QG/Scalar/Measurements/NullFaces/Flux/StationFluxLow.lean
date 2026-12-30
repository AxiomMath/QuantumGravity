import QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowWronskian
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowRead

/-! The low scalar action pairing on the original signed Green moves. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Harmonics ModeIndex movePoints Dlow)
open QG.Canonical.Null (Bondi Strict completeIn polarGauge rawEven φu φr c₁ lowW)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private stationFluxLow_skew_integrable stationFluxLow_regular_rep stationFluxLow_single_integral
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowWronskian
open private stationFluxLow_raw_rep stationFluxLow_rim_zero
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowRead

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- The low radial skew flux for the two original signed Green solutions.
The positive dipole leaves precisely the endpoint from its first pivot. -/
theorem SeedDiamondRawInputs.signedGreen_stationFluxLow_integral
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) :
    let D := P.realize hχ hz
    Strict D B positive →
    ∀ {Ju Ru Au Jv Rv Av : Source},
      completeIn D Ju → Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      completeIn D Jv → Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
        let y (r : ℝ) := rawEven D H u j r 1
        let z (r : ℝ) := rawEven D H v j r 1
        let Y := stationFluxLowRead D positive H u j
        let Z := stationFluxLowRead D positive H v j
        IntegrableOn (stationFluxLowSkew y z) (Ioc 0 D.rim) ∧
          IntegrableOn (stationFluxLowSkew Y Z) (Ioc 0 D.rim) ∧
          (∫ r in Ioc 0 D.rim, stationFluxLowSkew y z r) -
            (∫ r in Ioc 0 D.rim, stationFluxLowSkew Y Z r) =
            if ¬positive then 0 else if j.degree = 0 then 0 else
              Dlow (c₁ D) y D.rim * z D.rim - y D.rim * Dlow (c₁ D) z D.rim := by
  intro D hStrict Ju Ru Au Jv Rv Av hJu hRu hAu hJv hRv hAv ξ η u v hGaugeU hGaugeV hBondiU hBondiV H j hj y z Y Z
  obtain ⟨U,_,hUs,hUg⟩ := stationFluxLow_raw_rep P hχ hz hRu hAu hGaugeU H j hj
  obtain ⟨V,_,hVs,hVg⟩ := stationFluxLow_raw_rep P hχ hz hRv hAv hGaugeV H j hj
  let a (r : ℝ) := U r 1
  let b (r : ℝ) := V r 1
  have ha (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m a r :=
    (contDiffAt_pi.mp (hUs r hr m)) 1
  have hb (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m b r :=
    (contDiffAt_pi.mp (hVs r hr m)) 1
  have hya : EqOn y a (Ioc 0 D.rim) := fun r hr => congrFun (hUg r hr).eq_of_nhds.symm 1
  have hzb : EqOn z b (Ioc 0 D.rim) := fun r hr => congrFun (hVg r hr).eq_of_nhds.symm 1
  have hRaw := stationFluxLow_skew_integrable hya hzb (fun r hr => ha r hr 2) (fun r hr => hb r hr 2)
  refine ⟨hRaw,?_⟩
  by_cases hvac : ¬(positive : Prop)
  · have hFalse : positive = false := by cases positive <;> simp_all
    have hY : Y = y := by simp [Y,stationFluxLowRead,hFalse,y]
    have hZ : Z = z := by simp [Z,stationFluxLowRead,hFalse,z]
    rw [hY,hZ]
    exact ⟨hRaw, by simp [hFalse]⟩
  have hPos : positive = true := by cases positive <;> simp_all
  have hStrict' : Strict D B true := hPos ▸ hStrict
  have hRimU := stationFluxLow_rim_zero P hχ hz hStrict' hJu hRu hAu hGaugeU hBondiU H j hj hUs hUg
  have hRimV := stationFluxLow_rim_zero P hχ hz hStrict' hJv hRv hAv hGaugeV hBondiV H j hj hVs hVg
  obtain ⟨L,hLs,hLn,hL⟩ := P.lowEnergy_pivots hχ hz hStrict'
  have hStep (p : ℕ) {f W y z a b : ℝ → ℝ}
      (hWs : ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m W r)
      (hWn : ∀ r ∈ Icc 0 D.rim, W r ≠ 0)
      (hf : EqOn f (fun r => r^p * W r) (Ioc 0 D.rim))
      (hya : EqOn y a (Ioc 0 D.rim)) (hzb : EqOn z b (Ioc 0 D.rim))
      (ha : ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m a r)
      (hb : ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m b r) :
      ∃ A B : ℝ → ℝ, EqOn (Dlow f y) A (Ioc 0 D.rim) ∧ EqOn (Dlow f z) B (Ioc 0 D.rim) ∧
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m A r) ∧
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m B r) ∧
        IntegrableOn (stationFluxLowSkew (Dlow f y) (Dlow f z)) (Ioc 0 D.rim) ∧
        (∫ r in Ioc 0 D.rim, stationFluxLowSkew y z r) -
          (∫ r in Ioc 0 D.rim, stationFluxLowSkew (Dlow f y) (Dlow f z) r) =
            Dlow f y D.rim * z D.rim - y D.rim * Dlow f z D.rim := by
    obtain ⟨A,hA0,hAeq,hA⟩ := stationFluxLow_regular_rep P.rim_pos p hWs hWn hf hya ha
    obtain ⟨B,hB0,hBeq,hB⟩ := stationFluxLow_regular_rep P.rim_pos p hWs hWn hf hzb hb
    exact ⟨A,B,hAeq,hBeq,hA,hB,
      stationFluxLow_skew_integrable hAeq hBeq (fun r hr => hA r hr 2) (fun r hr => hB r hr 2),
      stationFluxLow_single_integral P.rim_pos hf
        (fun r hr => (contDiffAt_id.pow p).mul (hWs r hr 1))
        (fun r hr => mul_ne_zero (pow_ne_zero _ hr.1.ne') (hWn r (Ioc_subset_Icc_self hr)))
        hya hzb (fun r hr => ha r hr 2) (fun r hr => hb r hr 2)
        hAeq hBeq (fun r hr => hA r hr 2) (fun r hr => hB r hr 2) hA0 hB0⟩
  by_cases hMono : j.degree = 0
  · let f (r : ℝ) := r * φu D r
    have hf : EqOn f (fun r => r^1 * φu D r) (Ioc 0 D.rim) := fun r _ => by simp [f]
    obtain ⟨_,_,_,_,_,_,hInt,hChange⟩ :=
      hStep 1 (fun r hr m => (hLs r hr m).1) (fun r hr => (hLn r hr).1) hf hya hzb ha hb
    have hY : Y = Dlow f y := by simp [Y,stationFluxLowRead,hvac,hMono,f,y]
    have hZ : Z = Dlow f z := by simp [Z,stationFluxLowRead,hvac,hMono,f,z]
    have hU0 : Dlow f y D.rim = 0 := by simpa [stationFluxLowRead,hMono,f,y] using hRimU
    have hV0 : Dlow f z D.rim = 0 := by simpa [stationFluxLowRead,hMono,f,z] using hRimV
    rw [hY,hZ,ite_eq_right hvac,ite_eq_left hMono]
    exact ⟨hInt, by simpa only [hU0,hV0,zero_mul,mul_zero,sub_zero] using hChange⟩
  · obtain ⟨a₁,b₁,he₁,he₂,h₁,h₂,_,hChange₁⟩ :=
      hStep 2 (fun r hr m => (hLs r hr m).2.1) (fun r hr => (hLn r hr).2.1)
        (show EqOn (c₁ D) (fun r => r^2 * φr D r) (Ioc 0 D.rim) from fun _ _ => rfl)
        hya hzb ha hb
    let f (r : ℝ) := -lowW D r / c₁ D r
    obtain ⟨_,_,_,_,_,_,hInt,hChange₂⟩ :=
      hStep 3 (fun r hr m => (hLs r hr m).2.2) (fun r hr => (hLn r hr).2.2) hL he₁ he₂ h₁ h₂
    have hY : Y = Dlow f (Dlow (c₁ D) y) := by simp [Y,stationFluxLowRead,hvac,hMono,f,y]
    have hZ : Z = Dlow f (Dlow (c₁ D) z) := by simp [Z,stationFluxLowRead,hvac,hMono,f,z]
    have hU0 : Dlow f (Dlow (c₁ D) y) D.rim = 0 := by simpa [stationFluxLowRead,hMono,f,y] using hRimU
    have hV0 : Dlow f (Dlow (c₁ D) z) D.rim = 0 := by simpa [stationFluxLowRead,hMono,f,z] using hRimV
    rw [hY,hZ,ite_eq_right hvac,ite_eq_right hMono]
    refine ⟨hInt,?_⟩
    rw [show (∫ r in Ioc 0 D.rim, stationFluxLowSkew y z r) -
        (∫ r in Ioc 0 D.rim, stationFluxLowSkew (Dlow f (Dlow (c₁ D) y)) (Dlow f (Dlow (c₁ D) z)) r) =
      ((∫ r in Ioc 0 D.rim, stationFluxLowSkew y z r) -
        (∫ r in Ioc 0 D.rim, stationFluxLowSkew (Dlow (c₁ D) y) (Dlow (c₁ D) z) r)) +
      ((∫ r in Ioc 0 D.rim, stationFluxLowSkew (Dlow (c₁ D) y) (Dlow (c₁ D) z) r) -
        (∫ r in Ioc 0 D.rim, stationFluxLowSkew (Dlow f (Dlow (c₁ D) y)) (Dlow f (Dlow (c₁ D) z)) r)) by ring,
      hChange₁,hChange₂,hU0,hV0,zero_mul,mul_zero,sub_zero,add_zero]

end QG.Scalar.Laboratory
