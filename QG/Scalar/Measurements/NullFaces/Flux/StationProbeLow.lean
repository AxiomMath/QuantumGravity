import QG.Scalar.Measurements.NullFaces.Flux.StationProbeEven
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimLow

/-! The low scalar rim pairing against an unrestricted second signed Green field. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex angular dot2 polarA Dlow movePoints)
open QG.Canonical.Null
open QG.Scalar.Barriers (modes)
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private stationFluxRimLow_integral_congr stationFluxRimLow_positive_read
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimLow
open private stationFluxLow_raw_rep stationFluxLow_rim_zero stationFluxLowRead_div
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowRead
open private stationFluxLow_regular_rep stationFluxLow_single_integral
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowWronskian
open private lowRim_read_eq lowRim_dipole_matrix lowRim_dipole_isUnit
  SeedDiamondRawInputs.lowRim_scalarCoefficients from QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimRead
open private SeedDiamondRawInputs.lowFace_coefficients from QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

private theorem stationProbeLow_step {R : ℝ} (hR : 0 < R) (p : ℕ)
    {f W y z a b : ℝ → ℝ}
    (hWs : ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m W r)
    (hWn : ∀ r ∈ Icc 0 R, W r ≠ 0)
    (hf : EqOn f (fun r => r^p * W r) (Ioc 0 R))
    (hya : EqOn y a (Ioc 0 R)) (hzb : EqOn z b (Ioc 0 R))
    (ha : ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m a r)
    (hb : ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m b r) :
    ∃ A B : ℝ → ℝ, EqOn (Dlow f y) A (Ioc 0 R) ∧ EqOn (Dlow f z) B (Ioc 0 R) ∧
      (∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m A r) ∧
      (∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m B r) ∧
      (∫ r in Ioc 0 R, stationFluxLowSkew y z r) -
        (∫ r in Ioc 0 R, stationFluxLowSkew (Dlow f y) (Dlow f z) r) =
          Dlow f y R * z R - y R * Dlow f z R := by
  obtain ⟨A,hA₀,hAe,hA⟩ := stationFluxLow_regular_rep hR p hWs hWn hf hya ha
  obtain ⟨B,hB₀,hBe,hB⟩ := stationFluxLow_regular_rep hR p hWs hWn hf hzb hb
  refine ⟨A,B,hAe,hBe,hA,hB,stationFluxLow_single_integral hR hf ?_ ?_ hya hzb
    (fun r hr => ha r hr 2) (fun r hr => hb r hr 2) hAe hBe
    (fun r hr => hA r hr 2) (fun r hr => hB r hr 2) hA₀ hB₀⟩
  · exact fun r hr => (contDiffAt_id.pow p).mul (hWs r hr 1)
  · exact fun r hr => mul_ne_zero (pow_ne_zero p hr.1.ne') (hWn r (Ioc_subset_Icc_self hr))

private theorem stationProbeLow_first
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ (v : Source) (j : ModeIndex), j.degree = 1 → ∀ {Y : ℝ → Duo},
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
      (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D modes v j) →
      ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
      Dlow (c₁ D) (fun s => rawEven D modes v j s 1) r =
        rawEven D modes v j r 1 - seedPolarMomentum D (angular j) Y r 0 / c₁ D r := by
  intro D v j hj Y hY hAgree r hr
  let Z (s : ℝ) := Y s 1
  let N (s : ℝ) := seedPolarMomentum D (angular j) Y s 0
  have ha : angular j = 2 := by norm_num [angular,hj]
  obtain ⟨_,hNs,hN₀,_,hNd⟩ := P.physicalPolarMomentum hχ hz (angular j) Y hY
  have hZ (s : ℝ) (hs : s ∈ Icc 0 D.rim) : ContDiffAt ℝ 2 Z s :=
    (contDiffAt_pi.mp (hY s hs 2)) 1
  have he : EqOn (fun s => rawEven D modes v j s 1) Z (Ioc 0 D.rim) :=
    fun s hs => congrFun (hAgree s hs).eq_of_nhds.symm 1
  have hNC : ContinuousOn N (Icc 0 D.rim) :=
    fun s hs => ((contDiffAt_pi.mp (hNs s hs 0)) 0).continuousAt.continuousWithinAt
  have hN (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : HasDerivAt N (2 * (c₁ D s * deriv Z s)) s := by
    have h := hasDerivAt_pi.mp (hNd s hs) (0 : Fin 2)
    have hZs : deriv Y s 1 = deriv Z s :=
      ((hasDerivAt_pi.mp (hY s (Ioc_subset_Icc_self hs) 1).differentiableAt_one.hasDerivAt) 1).deriv.symm
    apply h.congr_deriv
    change (2 : ℝ) * ((polarB D (angular j) s).transpose.mulVec (deriv Y s)) 0 -
      ((polarJ D s).transpose.mulVec (seedPolarMomentum D (angular j) Y s)) 0 = _
    norm_num [ha,polarB,polarG,polarC,polarJ,polarA,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,hZs,c₁]
    exact Or.inl (by ring)
  have hC : ContinuousOn (c₁ D) (Icc 0 D.rim) := fun s hs =>
    ((contDiffAt_id.pow 2).mul (SeedDiamondRawInputs.lowRim_scalarCoefficients P hχ hz s hs).1).continuousAt.continuousWithinAt
  rw [lowRim_read_eq hr hC hZ he (congrFun hN₀ 0) hNC hN, ← he hr]

private theorem stationProbeLow_read
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    ∀ (v : Source) (j : ModeIndex), j.degree < 2 → ∀ {Y : ℝ → Duo},
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
      (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D modes v j) →
      ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
      let N := seedPolarMomentum D (angular j) Y r
      stationFluxLowRead D true modes v j r =
        if j.degree = 0 then rawEven D modes v j r 1 - N 1 / (r * φu D r)
        else (rawEven D modes v j r - polarB D (angular j) r *ᵥ ((polarM D (angular j) r)⁻¹ *ᵥ N)) 1 := by
  intro D hStrict v j hj Y hY hAgree r hr N
  have hRead := P.lowFace_read_eq_primitive hχ hz hStrict modes v j hj hY hAgree hr
  have hNorm := stationFluxLowRead_div D (H := modes) (v := v) true j r
  apply (div_left_inj' (Real.sqrt_pos.mpr c.quantum).ne').mp
  by_cases hm : j.degree = 0
  all_goals
    simp [hm] at hNorm hRead ⊢
    exact hNorm.symm.trans hRead

private theorem stationProbeLow_mono_algebra (D : Diamond e b z) (r : ℝ)
    (hg : r * φu D r ≠ 0) (t Z N : Duo) (hN : N 0 = 0) :
    -((polarB D 0 r *ᵥ t) 1 * (Z 1 - N 1 / (r * φu D r))) =
      dot2 t (N - (polarB D 0 r).transpose.mulVec Z) := by
  have hB : polarB D 0 r = !![0,0; 0,r*φu D r] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [polarB,polarC,polarG,polarA]
  rw [hB]
  simp [dot2,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hN]
  have hr : r ≠ 0 := fun h => hg (by simp [h])
  have hφ : φu D r ≠ 0 := fun h => hg (by simp [h])
  field_simp [hr,hφ]
  ring

private theorem stationProbeLow_dipole_algebra (D : Diamond e b z) (r : ℝ)
    (hc : c₁ D r ≠ 0) (hw : lowW D r ≠ 0) (t Z N : Duo) :
    let B := polarB D 2 r
    let M := polarM D 2 r
    let y := (B *ᵥ t) 1
    let p := y - (M *ᵥ t) 0 / c₁ D r
    let q := M⁻¹ *ᵥ N
    p * Z 1 - y * (Z 1 - N 0 / c₁ D r) - p * (Z - B *ᵥ q) 1 =
      dot2 t (N - B.transpose.mulVec Z) := by
  intro B M y p q
  have hN : M *ᵥ q = N := by
    change M *ᵥ (M⁻¹ *ᵥ N) = N
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (lowRim_dipole_isUnit D r hw),
      Matrix.one_mulVec]
  obtain ⟨hM,hB⟩ := lowRim_dipole_matrix D r
  change M = _ at hM
  change B = _ at hB
  have hN₀ := (congrFun hN (0 : Fin 2)).symm
  have hN₁ := (congrFun hN (1 : Fin 2)).symm
  simp only [hM,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.of_apply] at hN₀ hN₁
  dsimp only [p,y]
  simp [hN₀,hN₁,hM,hB,dot2,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  field_simp [hc]
  ring

/-- The low scalar raw skew leaves the original mixed endpoint against the probe. -/
theorem SeedDiamondRawInputs.stationProbeLow
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        ∀ j : ModeIndex, j.type = .scalar → j.degree < 2 →
          (∫ r in Ioc 0 D.rim, stationFluxLowSkew (stationFluxMode D u j) (stationFluxMode D v j) r) -
            stationProbeSkew D (U.read modes) (V.read modes) j =
            stationProbeEven D v (P.polarLieCoordinate U.ξ) j := by
  intro D hStrict Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v j hs hj
  let R := D.rim
  let y (r : ℝ) := rawEven D modes u j r 1
  let w (r : ℝ) := rawEven D modes v j r 1
  let X := P.polarLieCoordinate U.ξ
  let t : Duo := ![seedPolarLieY modes j X (0,R),seedPolarLieAlpha modes j X (0,R)]
  let Z := rawEven D modes v j R
  let N := seedProjectedMomentum D modes j v R
  have hr : R ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have hRad (a : Source) : stationFluxMode D a j = fun r => rawEven D modes a j r 1 :=
    funext (stationFluxMode_eq_rawEven_scalar D a hs)
  have hReduced := stationFluxRimLow_integral_congr
    (stationFluxRimLow_positive_read D (Au-Ru) u (seedTraceRawEven P U.K U.E modes) hs hj)
    (stationFluxRimLow_positive_read D (Av-Rv) v (seedTraceRawEven P V.K V.E modes) hs hj)
  change stationProbeSkew D (U.read modes) (V.read modes) j = _ at hReduced
  rw [hRad u,hRad v,hReduced]
  change (∫ r in Ioc 0 R, stationFluxLowSkew y w r) -
    (∫ r in Ioc 0 R, stationFluxLowSkew (stationFluxLowRead D true modes u j)
      (stationFluxLowRead D true modes v j) r) =
      dot2 t (N - (polarB D (angular j) R).transpose.mulVec Z)
  obtain ⟨Yu,_,hYu,hU⟩ := stationFluxLow_raw_rep P hχ hz hRu hAu U.gauge modes j hj
  obtain ⟨Yv,_,hYv,hV⟩ := stationFluxLow_raw_rep P hχ hz hRv hAv V.gauge modes j hj
  have hy : EqOn y (fun r => Yu r 1) (Ioc 0 R) := fun r hr => congrFun (hU r hr).eq_of_nhds.symm 1
  have hw : EqOn w (fun r => Yv r 1) (Ioc 0 R) := fun r hr => congrFun (hV r hr).eq_of_nhds.symm 1
  have hyC (r : ℝ) (hr : r ∈ Icc 0 R) (m : ℕ) : ContDiffAt ℝ m (fun s => Yu s 1) r :=
    (contDiffAt_pi.mp (hYu r hr m)) 1
  have hwC (r : ℝ) (hr : r ∈ Icc 0 R) (m : ℕ) : ContDiffAt ℝ m (fun s => Yv s 1) r :=
    (contDiffAt_pi.mp (hYv r hr m)) 1
  have hZero := stationFluxLow_rim_zero P hχ hz hStrict hJu hRu hAu U.gauge U.bondi modes j hj hYu hU
  have hNu := P.signedGreen_lowMomentum_eq_primitive hχ hz hRu hAu U.gauge U.bondi modes j hj hYu hU hr
  have hNv := P.signedGreen_lowMomentum_eq_primitive hχ hz hRv hAv V.gauge V.bondi modes j hj hYv hV hr
  obtain ⟨hOrb,hMom⟩ := P.signedGreen_lowRimOrbit_explicit hχ hz hJu hRu hAu U.gauge U.bondi modes j hj
  have hRaw : y R = (polarB D (angular j) R *ᵥ t) 1 := congrFun hOrb 1
  have hMom' : seedPolarMomentum D (angular j) Yu R = polarM D (angular j) R *ᵥ t := hNu.symm.trans hMom
  have hRead := stationProbeLow_read P hχ hz hStrict v j hj hYv hV hr
  dsimp only at hRead
  rw [← hNv] at hRead
  obtain ⟨L,hLs,hLn,hL⟩ := P.lowEnergy_pivots hχ hz hStrict
  have hCoeffs := SeedDiamondRawInputs.lowFace_coefficients P hχ hz hStrict R hr
  by_cases hm : j.degree = 0
  · let f (r : ℝ) := r * φu D r
    have hf : EqOn f (fun r => r^1 * φu D r) (Ioc 0 R) := fun r _ => by simp [f]
    obtain ⟨_,_,_,_,_,_,hChange⟩ :=
      stationProbeLow_step (show 0 < R from P.rim_pos) 1 (fun r hr m => (hLs r hr m).1) (fun r hr => (hLn r hr).1)
        hf hy hw hyC hwC
    have hU' : stationFluxLowRead D true modes u j = Dlow f y := by simp [stationFluxLowRead,hm,f,y]
    have hV' : stationFluxLowRead D true modes v j = Dlow f w := by simp [stationFluxLowRead,hm,f,w]
    have hZ₀ : Dlow f y R = 0 := by rw [← hU']; exact hZero
    have hZ₁ : Dlow f w R = Z 1 - N 1 / (R * φu D R) := by
      rw [← hV']
      simpa only [hm,ite_true] using hRead
    have ha : angular j = 0 := by simp [angular,hm]
    have hN₀ : N 0 = 0 := by simp [N,seedProjectedMomentum,ha,polarA]
    rw [hU',hV',hChange,hZ₀,hZ₁,zero_mul,zero_sub,hRaw,ha]
    exact stationProbeLow_mono_algebra D R hCoeffs.1.2 t Z N hN₀
  · have hd : j.degree = 1 := by omega
    have ha : angular j = 2 := by norm_num [angular,hd]
    let C := c₁ D
    let f (r : ℝ) := -lowW D r / C r
    let a := Dlow C y
    let b := Dlow C w
    obtain ⟨A,B,hAe,hBe,hA,hB,hChange₁⟩ :=
      stationProbeLow_step (show 0 < R from P.rim_pos) 2 (fun r hr m => (hLs r hr m).2.1) (fun r hr => (hLn r hr).2.1)
        (show EqOn C (fun r => r^2 * φr D r) (Ioc 0 R) from fun _ _ => rfl) hy hw hyC hwC
    obtain ⟨_,_,_,_,_,_,hChange₂⟩ :=
      stationProbeLow_step (show 0 < R from P.rim_pos) 3 (fun r hr m => (hLs r hr m).2.2) (fun r hr => (hLn r hr).2.2)
        hL hAe hBe hA hB
    have hU' : stationFluxLowRead D true modes u j = Dlow f a := by simp [stationFluxLowRead,hm,f,a,C,y]
    have hV' : stationFluxLowRead D true modes v j = Dlow f b := by simp [stationFluxLowRead,hm,f,b,C,w]
    have hZ₀ : Dlow f a R = 0 := by rw [← hU']; exact hZero
    have hZ₁ : Dlow f b R = (Z - polarB D (angular j) R *ᵥ ((polarM D (angular j) R)⁻¹ *ᵥ N)) 1 := by
      rw [← hV']
      simpa only [hm,ite_false] using hRead
    have hFirstU : a R = y R - (polarM D (angular j) R *ᵥ t) 0 / C R := by
      rw [← hMom']
      exact stationProbeLow_first P hχ hz u j hd hYu hU hr
    have hFirstV : b R = Z 1 - N 0 / C R := by
      rw [show N = seedPolarMomentum D (angular j) Yv R from hNv]
      exact stationProbeLow_first P hχ hz v j hd hYv hV hr
    rw [hU',hV']
    have hChange :
        (∫ r in Ioc 0 R, stationFluxLowSkew y w r) -
          (∫ r in Ioc 0 R, stationFluxLowSkew (Dlow f a) (Dlow f b) r) =
          (a R * w R - y R * b R) + (Dlow f a R * b R - a R * Dlow f b R) := by
      have h₁ : (∫ r in Ioc 0 R, stationFluxLowSkew y w r) -
          (∫ r in Ioc 0 R, stationFluxLowSkew a b r) = a R * w R - y R * b R := hChange₁
      have h₂ : (∫ r in Ioc 0 R, stationFluxLowSkew a b r) -
          (∫ r in Ioc 0 R, stationFluxLowSkew (Dlow f a) (Dlow f b) r) =
            Dlow f a R * b R - a R * Dlow f b R := hChange₂
      linarith only [h₁,h₂]
    rw [hChange,hZ₀,zero_mul,zero_sub,← sub_eq_add_neg,hZ₁,hFirstU,hFirstV,hRaw,ha]
    exact stationProbeLow_dipole_algebra D R hCoeffs.2.1.2 hCoeffs.2.2.2 t Z N

end QG.Scalar.Laboratory
