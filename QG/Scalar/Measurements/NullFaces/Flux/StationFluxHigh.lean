import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxEvenIntegral
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxShear
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowWronskian

/-! The high scalar and polar modes are the two components of the same
radial flux, before and after the original affine read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex Harmonics angular readScalar dot2)
open QG.Canonical.Null (Diamond rawEven)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
open private seedFluxEven_read_representative from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxEvenIntegral
open private stationFluxLow_eqOn_skew from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowWronskian

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationFluxHigh_harmonic_eq (H : Harmonics) {j k : ModeIndex}
    (hd : j.degree = k.degree) (hc : j.component.val = k.component.val) :
    H.atMode j = H.atMode k := by
  rcases j with ⟨tj,dj,ij,hj⟩
  rcases k with ⟨tk,dk,ik,hk⟩
  dsimp only at hd hc
  subst dk
  have hi : ij = ik := Fin.ext hc
  simp [Harmonics.atMode,hi]

private theorem stationFluxHigh_raw_eq (D : Diamond e b z) (u : Source) {j k : ModeIndex}
    (hd : j.degree = k.degree) (hc : j.component.val = k.component.val) :
    rawEven D modes u k = rawEven D modes u j := by
  funext r
  have ha : angular k = angular j := by simp only [angular,hd]
  have hH : modes.atMode k = modes.atMode j := (stationFluxHigh_harmonic_eq modes hd hc).symm
  simp only [rawEven,readScalar,ha,hH]

private theorem stationFluxHigh_reduced_eq (D : Diamond e b z) (h u : Source)
    (Y : ModeIndex → ℝ → Duo) (j : ModeIndex) (hj : j.type ≠ .odd) (hd : 2 ≤ j.degree) :
    EqOn (fun r => Real.sqrt c.hbar * seedPhysicalAffineRead D modes h u Y j (D.affine r))
      (fun r => seedFluxEvenRead D (angular j) (Y j) r (if j.type = .polar then 0 else 1))
      (Ioc 0 D.rim) := by
  intro r hr
  change Real.sqrt c.hbar * seedPhysicalAffineRead D modes h u Y j (D.affine r) = _
  rw [seedPhysicalAffineRead_eval D modes h u Y j hr, ite_eq_right hj, ite_eq_left hd]
  change Real.sqrt c.hbar *
    (seedFluxEvenRead D (angular j) (Y j) r (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar) = _
  field_simp [(Real.sqrt_pos.2 c.quantum).ne']

private theorem stationFluxHigh_pair_integral {R : ℝ} {U V A B : ℝ → Duo}
    (hA : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 1 A r)
    (hB : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 1 B r)
    (hAU : EqOn A U (Ioc 0 R)) (hBV : EqOn B V (Ioc 0 R))
    {f g : Fin 2 → ℝ → ℝ}
    (hf : ∀ i, EqOn (f i) (fun r => U r i) (Ioc 0 R))
    (hg : ∀ i, EqOn (g i) (fun r => V r i) (Ioc 0 R)) :
    (∫ r in Ioc 0 R, stationFluxLowSkew (f 1) (g 1) r) +
      (∫ r in Ioc 0 R, stationFluxLowSkew (f 0) (g 0) r) =
      ∫ r in Ioc 0 R, seedFluxEvenSkew U V r := by
  have hInt (i : Fin 2) : IntegrableOn (stationFluxLowSkew (f i) (g i)) (Ioc 0 R) := by
    have hAi (r : ℝ) (hr : r ∈ Icc 0 R) := (contDiffAt_pi.mp (hA r hr)) i
    have hBi (r : ℝ) (hr : r ∈ Icc 0 R) := (contDiffAt_pi.mp (hB r hr)) i
    have hCon : ContinuousOn (stationFluxLowSkew (fun r => A r i) (fun r => B r i)) (Icc 0 R) := by
      intro r hr
      have hA' := ((hAi r hr).derivWithin (m := 0) (by simp)).continuousAt
      have hB' := ((hBi r hr).derivWithin (m := 0) (by simp)).continuousAt
      exact (((hAi r hr).continuousAt.mul hB').sub
        (hA'.mul (hBi r hr).continuousAt)).continuousWithinAt
    have hEqF : EqOn (f i) (fun r => A r i) (Ioc 0 R) :=
      (hf i).trans fun r hr => congrFun (hAU hr).symm i
    have hEqG : EqOn (g i) (fun r => B r i) (Ioc 0 R) :=
      (hg i).trans fun r hr => congrFun (hBV hr).symm i
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hCon.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (stationFluxLow_eqOn_skew hEqF hEqG).symm measurableSet_Ioo
  rw [← integral_add (hInt 1) (hInt 0), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hNear : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 R := Ioo_mem_nhds hr.1 hr.2
  have hU := ((hA r (Ioo_subset_Icc_self hr)).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
    (show U =ᶠ[𝓝 r] A from hNear.mono fun _ hs => (hAU (Ioo_subset_Ioc_self hs)).symm)
  have hV := ((hB r (Ioo_subset_Icc_self hr)).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
    (show V =ᶠ[𝓝 r] B from hNear.mono fun _ hs => (hBV (Ioo_subset_Ioc_self hs)).symm)
  have hDU (i : Fin 2) : deriv (fun s => U s i) r = deriv U r i := by
    rw [hU.deriv]
    exact (hasDerivAt_pi.mp hU i).deriv
  have hDV (i : Fin 2) : deriv (fun s => V s i) r = deriv V r i := by
    rw [hV.deriv]
    exact (hasDerivAt_pi.mp hV i).deriv
  change stationFluxLowSkew (f 1) (g 1) r + stationFluxLowSkew (f 0) (g 0) r = _
  rw [stationFluxLow_eqOn_skew (hf 1) (hg 1) hr, stationFluxLow_eqOn_skew (hf 0) (hg 0) hr]
  simp only [stationFluxLowSkew, seedFluxEvenSkew, hDU, hDV, dot2, Fin.sum_univ_two]
  ring

/-- For the scalar and polar copies of one high harmonic, the difference
between the raw and the affine action flux is the radial boundary term. -/
theorem SeedDiamondRawInputs.stationFluxHigh_integral
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∀ (h u g v : Source) (Y Z : ModeIndex → ℝ → Duo),
      (∀ j, Y j 0 = 0 ∧
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y j) r) ∧
        ∀ r ∈ Ioc 0 D.rim, Y j =ᶠ[𝓝 r] rawEven D modes u j) →
      (∀ j, Z j 0 = 0 ∧
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Z j) r) ∧
        ∀ r ∈ Ioc 0 D.rim, Z j =ᶠ[𝓝 r] rawEven D modes v j) →
      ∀ (j k : ModeIndex), j.type = .scalar → k.type = .polar → 2 ≤ j.degree →
      j.degree = k.degree → j.component.val = k.component.val →
      let F (i : ModeIndex) (r : ℝ) := Real.sqrt c.hbar * seedPhysicalAffineRead D modes h u Y i (D.affine r)
      let G (i : ModeIndex) (r : ℝ) := Real.sqrt c.hbar * seedPhysicalAffineRead D modes g v Z i (D.affine r)
      ((∫ r in Ioc 0 D.rim, stationFluxLowSkew (stationFluxMode D u j) (stationFluxMode D v j) r) +
       (∫ r in Ioc 0 D.rim, stationFluxLowSkew (stationFluxMode D u k) (stationFluxMode D v k) r)) -
      ((∫ r in Ioc 0 D.rim, stationFluxLowSkew (F j) (G j) r) +
       (∫ r in Ioc 0 D.rim, stationFluxLowSkew (F k) (G k) r)) =
        seedFluxEvenBoundary D (angular j) (Y j) (Z j) D.rim := by
  intro D hD h u g v Y Z hY hZ j k hj hk hHigh hd hc F G
  let a := angular j
  have ha : angular k = a := by simp only [a,angular,hd]
  have hFit (u : Source) (W : ModeIndex → ℝ → Duo)
      (hW : ∀ i r, r ∈ Ioc 0 D.rim → W i =ᶠ[𝓝 r] rawEven D modes u i) :
      ∀ i, EqOn (![stationFluxMode D u k,stationFluxMode D u j] i)
        (fun r => W j r i) (Ioc 0 D.rim) := by
    intro i r hr
    fin_cases i
    · change stationFluxMode D u k r = W j r 0
      rw [stationFluxMode_eq_rawEven_polar D u hk hr.1.ne',
        stationFluxHigh_raw_eq D u hd hc, ← (hW j r hr).eq_of_nhds]
    · change stationFluxMode D u j r = W j r 1
      rw [stationFluxMode_eq_rawEven_scalar D u hj r, ← (hW j r hr).eq_of_nhds]
  have hReduced (h u : Source) (W : ModeIndex → ℝ → Duo)
      (hW : ∀ i r, r ∈ Ioc 0 D.rim → W i =ᶠ[𝓝 r] rawEven D modes u i) :
      let Q (i : ModeIndex) (r : ℝ) :=
        Real.sqrt c.hbar * seedPhysicalAffineRead D modes h u W i (D.affine r)
      ∀ i, EqOn (![Q k,Q j] i) (fun r => seedFluxEvenRead D a (W j) r i) (Ioc 0 D.rim) := by
    intro Q i r hr
    have hSame (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : W k =ᶠ[𝓝 s] W j := by
      have hWk := hW k s hs
      rw [stationFluxHigh_raw_eq D u hd hc] at hWk
      exact hWk.trans (hW j s hs).symm
    fin_cases i
    · change Q k r = seedFluxEvenRead D a (W j) r 0
      have hEq := stationFluxHigh_reduced_eq D h u W k (by simp [hk]) (hd ▸ hHigh) hr
      have hN := seedPolarMomentum_eqOn D a
        (fun s hs => (hSame s hs).deriv_eq) (Ioc_subset_Icc_self hr)
      change Q k r = _ at hEq
      rw [hEq, ite_eq_left hk, ha]
      change seedFluxEvenRead D a (W k) r 0 = seedFluxEvenRead D a (W j) r 0
      unfold seedFluxEvenRead seedFluxEvenShift
      rw [(hSame r hr).eq_of_nhds,hN]
    · change Q j r = seedFluxEvenRead D a (W j) r 1
      simpa [Q,a,hj] using stationFluxHigh_reduced_eq D h u W j (by simp [hj]) hHigh hr
  obtain ⟨A,hA,hAU⟩ := seedFluxEven_read_representative P hχ hz hD j hHigh (Y j) (hY j).2.1
  obtain ⟨B,hB,hBV⟩ := seedFluxEven_read_representative P hχ hz hD j hHigh (Z j) (hZ j).2.1
  have hRaw := stationFluxHigh_pair_integral (fun r hr => (hY j).2.1 r hr 1)
    (fun r hr => (hZ j).2.1 r hr 1) (fun _ _ => rfl) (fun _ _ => rfl)
    (hFit u Y (fun i r hr => (hY i).2.2 r hr)) (hFit v Z (fun i r hr => (hZ i).2.2 r hr))
  have hAction := stationFluxHigh_pair_integral hA hB hAU hBV
    (hReduced h u Y (fun i r hr => (hY i).2.2 r hr)) (hReduced g v Z (fun i r hr => (hZ i).2.2 r hr))
  exact (congrArg₂ (· - ·) hRaw hAction).trans
    (P.seedFluxEven_integral hχ hz hD j hHigh (Y j) (Z j) (hY j).2.1 (hZ j).2.1 (hY j).1 (hZ j).1).2.2

end QG.Scalar.Laboratory
