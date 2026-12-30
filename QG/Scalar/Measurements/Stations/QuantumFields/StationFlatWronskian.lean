import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskianRadial
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskianBounds
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxOdd
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxShear
import QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergyRim

/-! The marked vacuum skew against a signed probe, mode by mode. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (ModeIndex Completion Seed Profile movePoints tensorT transformShape energyDomain)
open QG.Canonical.Null (Diamond completeIn NullData rawEven)
open QG.Scalar.Barriers (modes)
open QG.Scalar.Measurements.Stations (vacuumRead)
open scoped Interval Topology

namespace QG.Scalar.Laboratory

open private stationFlatWronskian_integrable_deriv stationFlatWronskian_tensor_data
  stationFlatWronskian_tensor_eq from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskianRadial
open private stationFlatWronskian_mode_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskianBounds
open private stationFluxOdd_data from QG.Scalar.Measurements.NullFaces.Flux.StationFluxOdd

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {χ : Test} {shape : ℝ}

private theorem stationFlatWronskian_odd_eq {s u v : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Icc 0 R)) (hv : ContinuousOn v (Icc 0 R))
    (h₁ : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ u r ∧
      r * deriv u r + u r = r * deriv s r - s r)
    (h₂ : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ v r ∧
      r * deriv v r + v r = r * deriv s r - s r) : EqOn u v (Ioc 0 R) := by
  let G (r : ℝ) := r*(u r-v r)
  have hG : ContinuousOn G (Icc 0 R) := continuousOn_id.mul (hu.sub hv)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt G 0 r := by
    obtain ⟨hu',hU⟩ := h₁ r hr
    obtain ⟨hv',hV⟩ := h₂ r hr
    apply ((hasDerivAt_id' r).mul (hu'.hasDerivAt.sub hv'.hasDerivAt)).congr_deriv
    change 1 * (u r-v r) + r * (deriv u r-deriv v r) = 0
    linear_combination hU - hV
  have hConst (r : ℝ) (hr : r ∈ Ioo 0 R) : G r = 0 := by
    have h : G =ᶠ[𝓝[>] (0 : ℝ)] fun _ => G r := by
      filter_upwards [Ioo_mem_nhdsGT hR] with s hs
      exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 R).isPreconnected
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd t ht).deriv) hs hr
    have hTip := (hG 0 ⟨le_rfl,hR.le⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Icc_self)))
    have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr' h.symm) hTip
    simpa [G] using h0
  have hEnd : G R = 0 := by
    have hRlim := (hG R ⟨hR.le,le_rfl⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hR) Ioo_subset_Icc_self)))
    have hZero : G =ᶠ[𝓝[<] R] fun _ => (0 : ℝ) := Filter.mem_of_superset (Ioo_mem_nhdsLT hR) hConst
    exact tendsto_nhds_unique hRlim (tendsto_const_nhds.congr' hZero.symm)
  intro r hr
  have h0 : G r = 0 := by
    rcases hr.2.lt_or_eq with h | h
    · exact hConst r ⟨hr.1,h⟩
    · subst r
      exact hEnd
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hr.1.ne')

private theorem stationFlatWronskian_scalar_eq {s t : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hs : ContinuousOn s (Icc 0 R)) (ht : ContinuousOn t (Icc 0 R))
    (hsd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ s r)
    (htd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ t r)
    (hs₀ : s 0 = 0) (hsR : s R = 0)
    (hi : IntegrableOn (deriv t) (Ioc 0 R))
    (hw : IntegrableOn (fun r => s r * deriv t r - deriv s r * t r) (Ioc 0 R)) :
    (∫ r in Ioc 0 R, s r * deriv t r - deriv s r * t r) =
      2 * (∫ r in Ioc 0 R, deriv t r * s r) := by
  let B (r : ℝ) := -(s r*t r)
  have hB : ContinuousOn B (Icc 0 R) := (hs.mul ht).neg
  have hB₀ : B 0 = 0 := by simp [B,hs₀]
  have hBR : B R = 0 := by simp [B,hsR]
  have hD (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt B ((s r * deriv t r - deriv s r * t r) - 2*(deriv t r*s r)) r := by
    apply ((hsd r hr).hasDerivAt.fun_mul (htd r hr).hasDerivAt).neg.congr_deriv
    ring
  have hi' := hi.mul_continuousOn_of_subset hs measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 hi'
  have hW := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 hw
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hD
    (hW.sub (hI.const_mul 2))
    ((hB 0 ⟨le_rfl,hR.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Icc_self))))
    ((hB R ⟨hR.le,le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hR) Ioo_subset_Icc_self))))
  rw [intervalIntegral.integral_sub hW (hI.const_mul 2),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_of_le hR.le,hB₀,hBR,sub_zero] at hFTC
  exact sub_eq_zero.mp hFTC

private theorem stationFlatWronskian_pull_read {f g : ℝ → ℝ} {R C : ℝ}
    (h : EqOn f (fun r => C*g r) (Ioc 0 R)) (δ : ℝ → ℝ) :
    (∫ r in Ioc 0 R, δ r*f r) = C * (∫ r in Ioc 0 R, δ r*g r) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change δ r * f r = C * (δ r * g r)
  rw [h hr]
  ring

/-- On the marked vacuum cone, the raw modal skew consists of the rim
tensor product and the pairing with the derivative of the transformed
probe. The compact field supplies the vanishing transformed rim value. -/
theorem SeedDiamondRawInputs.signedGreen_flatWronskian
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {Ju Ru Au Jv Rv Av : Source},
      completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let F := U.read modes
        NullData D modes false (Au-Ru) F → energyDomain false D.B F →
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let S := stationFluxMode D u
        let T := stationFluxMode D v
        ∀ j : ModeIndex,
          let W (r : ℝ) := S j r * deriv (T j) r - deriv (S j) r * T j r
          IntegrableOn (deriv (transformShape T j)) (Ioc 0 D.rim) ∧
            (∫ r in Ioc 0 D.rim, W r) =
              (if j.type = .scalar then 0 else S j D.rim * tensorT (T j) D.rim) +
              2 * Real.sqrt c.hbar * (∫ r in Ioc 0 D.rim, deriv (transformShape T j) r * F j r) := by
  intro D hCert Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V F hF hE u v S T j W
  have hR : 0 < D.rim := P.rim_pos
  have hVac := P.vacuum_face hχ hz
  have hAff (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : D.affine r = r :=
    (hVac.incoming r (hVac.rim ▸ Ioc_subset_Icc_self hr)).2.2.2.2
  have hB : D.B = D.rim := hVac.affineLength.trans hVac.rim.symm
  obtain ⟨_,_,hRead,_⟩ := P.signedGreen_vacuum_physicalAffineRead_zero_off_open_of_move
    hχ hz hCert hJu hRu hAu U modes
  have hU (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : F j r = vacuumRead D modes (Au-Ru) u j r := by
    have he : F j (D.affine r) = vacuumRead D modes (Au-Ru) u j (D.affine r) := hRead j r hr
    rwa [hAff r hr] at he
  have hFR : F j D.rim = 0 := by
    rw [← hB]
    exact (hE.1.1 j).2 _ (fun h => (lt_irrefl D.B) h.2)
  have hκ := (Real.sqrt_pos.2 c.quantum).ne'
  obtain ⟨hS,hS₀,hSd,CS,_,hSb,hSdb⟩ := stationFlatWronskian_mode_data P hχ hz hRu hAu U.gauge U.bondi j
  obtain ⟨hT,hT₀,hTd,CT,_,hTb,hTdb⟩ := stationFlatWronskian_mode_data P hχ hz hRv hAv V.gauge V.bondi j
  have hSI : IntegrableOn (deriv (S j)) (Ioc 0 D.rim) := stationFlatWronskian_integrable_deriv hSdb
  have hTI : IntegrableOn (deriv (T j)) (Ioc 0 D.rim) := stationFlatWronskian_integrable_deriv hTdb
  have hW : IntegrableOn W (Ioc 0 D.rim) := by
    exact (hTI.continuousOn_mul_of_subset hS isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).sub
      (hSI.mul_continuousOn_of_subset hT measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self)
  by_cases hj : j.type = .scalar
  · have hEq : EqOn (S j) (fun r => Real.sqrt c.hbar * F j r) (Ioc 0 D.rim) := by
      intro r hr
      change stationFluxMode D u j r = Real.sqrt c.hbar * F j r
      rw [hU r hr,stationFluxMode_eq_rawEven_scalar D u hj r]
      have ho : j.type ≠ .odd := by rw [hj]; decide
      have hp : j.type ≠ .polar := by rw [hj]; decide
      simp only [vacuumRead,ite_eq_right ho,ite_eq_right hp]
      field_simp
    have hSR : S j D.rim = 0 := by
      calc
        S j D.rim = Real.sqrt c.hbar * F j D.rim := hEq ⟨hR,le_rfl⟩
        _ = 0 := by rw [hFR,mul_zero]
    simp only [transformShape,hj,ite_true,zero_add]
    refine ⟨hTI,?_⟩
    rw [stationFlatWronskian_scalar_eq hR hS hT hSd hTd hS₀ hSR hTI hW,
      stationFlatWronskian_pull_read hEq (deriv (T j))]
    ring
  have hUd := stationFlatWronskian_tensor_data hR hS hSd hS₀ hSb hSdb
  have hVd := stationFlatWronskian_tensor_data hR hT hTd hT₀ hTb hTdb
  obtain ⟨hUC,hU₀,hU',_⟩ := hUd
  obtain ⟨hVC,hV₀,hV',hI⟩ := hVd
  have hEq : EqOn (tensorT (S j)) (fun r => Real.sqrt c.hbar * F j r) (Ioc 0 D.rim) := by
    by_cases ho : j.type = .odd
    · obtain ⟨hO,_,hOC,_,_⟩ := stationFluxOdd_data P hχ hz hRu hAu U.gauge U.bondi hF hE j ho
      have he := stationFlatWronskian_odd_eq hR hUC hOC hU'
        (fun r hr => ⟨(hO r hr).2.1,(hO r hr).2.2⟩)
      exact he.trans fun r hr => congrArg (Real.sqrt c.hbar * ·) (congrArg (F j) (hAff r hr))
    · have hp : j.type = .polar := by
        cases ht : j.type
        · exact (hj ht).elim
        · exact (ho ht).elim
        · rfl
      intro r hr
      have he (s : ℝ) (hs : s ∈ Ioc 0 D.rim) :
          S j s = rawEven D modes u j s 0 := stationFluxMode_eq_rawEven_polar D u hp hs.1.ne'
      have hInt : (∫ s in (0 : ℝ)..r, S j s) = ∫ s in (0 : ℝ)..r, rawEven D modes u j s 0 := by
        rw [intervalIntegral.integral_of_le hr.1.le,intervalIntegral.integral_of_le hr.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs => he s ⟨hs.1,hs.2.trans hr.2⟩
      change tensorT (S j) r = Real.sqrt c.hbar * F j r
      rw [hU r hr,vacuumRead,ite_eq_right ho,ite_eq_left hp]
      simp only [tensorT,he r hr,hInt]
      field_simp
  have hUR : tensorT (S j) D.rim = 0 := by
    calc
      tensorT (S j) D.rim = Real.sqrt c.hbar * F j D.rim := hEq ⟨hR,le_rfl⟩
      _ = 0 := by rw [hFR,mul_zero]
  simp only [transformShape,hj,ite_false]
  refine ⟨hI,?_⟩
  rw [stationFlatWronskian_tensor_eq hR hS hT hSd hTd hUC hVC hU₀ hV₀ hUR hU' hV' hI hW,
    stationFlatWronskian_pull_read hEq (deriv (tensorT (T j)))]
  ring

end QG.Scalar.Laboratory
