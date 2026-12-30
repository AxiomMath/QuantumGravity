import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningFamily
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Canonical.FactorBounds

/-! Transfer the first spectral moment from the pre-placement vacuum column
to the actual Newton opening. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Fields
open QG.Scalar.Integration (ordinaryDisplacement_powerPolynomial)
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private response_vacuum_shifted_graph from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

private theorem true_operator_graph_of_free {c : Constants} {x : Realized c}
    {v y : x.H.E} (hy : Graph (x.F.energy.power 1) (x.energyMap v) y) :
    ∃ g, Graph x.D.energy.operator v g ∧ ‖g‖ ≤ 2 * ‖y‖ := by
  let a := x.energyMap.symm y
  have ha : Graph (x.D.energy.power 1) v a := by
    apply (transportPower (sharpReturn_energy_transport x) 1 _ _).mpr
    simpa only [a, LinearIsometryEquiv.apply_symm_apply] using hy
  refine ⟨a - v, (powerOne x.D.energy v _).mp (by rwa [sub_add_cancel]), ?_⟩
  have hv := powerExpansive (sharpReturn_trueEnergy_nonnegative x) zero_le_one ha
  exact (norm_sub_le _ _).trans (by simpa only [a, LinearIsometryEquiv.norm_map] using
    (show ‖a‖ + ‖v‖ ≤ 2 * ‖a‖ by linarith))

private theorem mean_difference_of_graphs {H : Hilbert} {E : Spectrum H}
    {u v a b : H.E} (hu : Graph E.operator u a) (hv : Graph E.operator v b) :
    |rawMean E u - rawMean E v| ≤ ‖u - v‖ * (‖a‖ + ‖b‖) := by
  have hSym : E.operator.IsFormalAdjoint E.operator := realSymmetric E (f := id) measurable_id
  have hSplit : ⟪u, a⟫_ℂ - ⟪v, b⟫_ℂ =
      ⟪u - v, a⟫_ℂ + ⟪b, u - v⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, symmetricPair hSym hv hu, symmetricPair hSym hv hv]
    abel
  change |(∫ e, e ∂E.law u) - (∫ e, e ∂E.law v)| ≤ _
  rw [← operatorPair hu, ← operatorPair hv, ← Complex.sub_re, hSplit]
  calc
    _ ≤ ‖⟪u - v, a⟫_ℂ + ⟪b, u - v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪u - v, a⟫_ℂ‖ + ‖⟪b, u - v⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖a‖ + ‖b‖ * ‖u - v‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = _ := by ring

private theorem scaled_vacuum_displacement_power {c : Constants} {H : Hilbert}
    (S : Sectors H) (z : Label) (m : ℕ) :
    ∃ P > (0 : ℝ), ∀ (L : ℝ), 1 ≤ L →
      (S.fock c.hbar).energy.graphBound m
        (S.scaling L (S.displacement (L • amplitude c.hbar z) S.vac)) (P * L^(2*m)) := by
  let f := amplitude c.hbar z
  let N := normAmp (weightAmp (labelWeight (m+2)) f)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hf := amplitude_valid c.quantum z
  have hw := weighted_amplitude_valid (m+2) c.quantum z
  obtain ⟨D, hD, hDisplacement⟩ := ordinaryDisplacement_powerPolynomial c.quantum S m
  let Q := 1 + D*N + c.hbar*N^2
  have hQ : 0 < Q := by dsimp only [Q]; positivity [c.quantum]
  refine ⟨Q^m, by positivity, fun L hL => ?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hWeighted : Amplitude (weightAmp (labelWeight (m+2)) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hw L
  have hWeightedNorm : normAmp (weightAmp (labelWeight (m+2)) (L • f)) = L*N := by
    rw [weightAmp_real_smul, normAmp_real_smul _ hw, abs_of_nonneg hL₀.le]
  obtain ⟨y, hy, hyn⟩ := hDisplacement (line_valid hf L) hWeighted
    (response_vacuum_shifted_graph S m)
  obtain ⟨a, ha, han⟩ := sharpReturn_scaling_power c S hL₀ (Nat.cast_nonneg m) hy
  rw [max_eq_left ((inv_le_one₀ hL₀).mpr hL), Real.one_rpow, one_mul] at han
  rw [hWeightedNorm, S.vac_norm, mul_one] at hyn
  have hL₂ : L ≤ L^2 := le_self_pow₀ hL (by decide)
  have hBase : 1 + D*(L*N) + c.hbar*(L*N)^2 ≤ Q*L^2 := calc
    _ = 1 + (D*N)*L + (c.hbar*N^2)*L^2 := by ring
    _ ≤ L^2 + (D*N)*L^2 + (c.hbar*N^2)*L^2 :=
      add_le_add (add_le_add (hL.trans hL₂)
        (mul_le_mul_of_nonneg_left hL₂ (mul_nonneg hD.le hN))) le_rfl
    _ = _ := by dsimp only [Q]; ring
  refine ⟨a, ha, (han.trans hyn).trans ?_⟩
  rw [pow_mul L 2 m, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity [c.quantum]) hBase m

/-- At a fixed small commuting label, the divided spectral means of the actual launch
and of the unplaced vacuum column differ by a quantity tending to zero. -/
theorem newton_unplaced_mean_difference {c : Constants} {x : Realized c} {F : Factors x}
    (hf : Assigned x F) (factors : Canonical.FactorBounds F)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : Fields.NewtonLowSquare F S J)
    (z : Label) (hsize : xNorm 6 (energyData c z) < e.small) (hc : commutingShift z = 0) :
    Tendsto (fun L : ℝ => rawMean x.D.energy (launch w z L) / L -
      rawMean x.D.energy (Fields.newtonUnplaced F A S B L z S.vac) / L) atTop (𝓝 0) := by
  let D : Set Label := {z}
  have hD : IsCompact D := isCompact_singleton
  have hzD : z ∈ D := mem_singleton _
  have hGood : Canonical.GoodFamily e ((fun v : Label => [(v, (0 : ℝ))]) '' D) := by
    simpa only [D, image_singleton, zero_smul, add_zero] using
      (newton_opening_strict_family e z 0 ({0} : Set ℝ) isCompact_singleton (by
        intro u hu
        have hu₀ : u = 0 := mem_singleton_iff.mp hu
        subst u
        simpa only [zero_smul, add_zero] using hsize))
  let U := F.regular.trans F.particle
  let V := F.regular.trans F.radial
  have hUV (v : x.H.E) : x.energyMap (U v) = V v := by
    rw [hf.1]
    simp only [U, V, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hRegular := (factors F.regular (by simp)).1
  have hRadial := (factors F.radial (by simp)).1
  obtain ⟨p, C, hp₀, hC, hPlaced⟩ := hf.2.2.2.1 1 zero_le_one
  obtain ⟨q, M, hq, hM, hUnplaced⟩ := Canonical.graphControl_trans hRegular hRadial 1 zero_le_one
  obtain ⟨m, hm⟩ := exists_nat_ge (max p q)
  have hmp : p ≤ m := (le_max_left _ _).trans hm
  have hmq : q ≤ m := (le_max_right _ _).trans hm
  obtain ⟨P, hP, hPower⟩ := scaled_vacuum_displacement_power (c := c) S z m
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hf
  let K := 2 * (C * P) + 2 * (M * P)
  have hLim : Tendsto (fun L : ℝ => K / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ hLim
  filter_upwards [newton_unplaced_launch hf w e A S B hx hp hl D hD hGood (2*m),
    eventually_ge_atTop (1 : ℝ)] with L hError hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let u := launch w z L
  let v := Fields.newtonUnplaced F A S B L z S.vac
  let ψ := S.scaling L (S.displacement (L • amplitude c.hbar z) S.vac)
  have hError' : ‖u - v‖ ≤ (L^(2*m))⁻¹ := hError z hzD
  have hu : u = x.J ψ := by
    have hKick := sharpReturn_firstKick_eq_ordinary A S B hx w z hc hL₀ 1 S.vac
    rw [mul_one] at hKick
    dsimp only [u, launch, ψ]
    rw [← hVac, hKick, S.scaling_displacement hL₀ (line_valid (amplitude_valid c.quantum z) L),
      S.scaling_vac hL₀]
    rw [show dilate L (L • amplitude c.hbar z) = L • dilate L (amplitude c.hbar z)
      from dilate_smul_amp L L _]
  have hAmp := line_valid (dilate_valid hL₀ (amplitude_valid c.quantum z)) L
  have hCut : x.J.symm u = A.W S B (L • dilate L (amplitude c.hbar z)) S.vac := by
    dsimp only [u, launch]
    rw [← hVac, field_action x A S B hx w hAmp, x.J.symm_apply_apply]
  have hv : v = U ψ := by
    rw [hu, LinearIsometryEquiv.symm_apply_apply] at hCut
    simp only [v, Fields.newtonUnplaced, LinearIsometryEquiv.trans_apply,
      S.scaling_vac hL₀, ← hCut, U]
  obtain ⟨y, hy, hyn⟩ := hPower L hL
  have hFree := (S.energyScale c.quantum).nonnegative
  obtain ⟨yp, hyp, hypn⟩ := powerMono hFree hmp hy
  obtain ⟨yq, hyq, hyqn⟩ := powerMono hFree hmq hy
  have hyp' : Graph (x.F.energy.power p) ψ yp := by rwa [hF]
  have hyq' : Graph (x.F.energy.power q) ψ yq := by rwa [hF]
  obtain ⟨t, ht, htn⟩ := hPlaced ⟨ψ, hyp'.choose⟩
  obtain ⟨s, hs, hsn⟩ := hUnplaced ⟨ψ, hyq'.choose⟩
  rw [graphValue hyp' _] at htn
  rw [graphValue hyq' _] at hsn
  have ht' : Graph (x.F.energy.power 1) (x.energyMap u) t := by
    rw [hu]
    exact ht
  have hs' : Graph (x.F.energy.power 1) (x.energyMap v) s := by
    rw [hv, hUV]
    exact hs
  obtain ⟨a, ha, han⟩ := true_operator_graph_of_free ht'
  obtain ⟨b, hb, hbn⟩ := true_operator_graph_of_free hs'
  have hSum : ‖a‖ + ‖b‖ ≤ K * L^(2*m) := calc
    _ ≤ 2 * ‖t‖ + 2 * ‖s‖ := add_le_add han hbn
    _ ≤ 2 * (C * (P * L^(2*m))) + 2 * (M * (P * L^(2*m))) := by
      gcongr
      · exact htn.trans (mul_le_mul_of_nonneg_left (hypn.trans hyn) hC.le)
      · exact hsn.trans (mul_le_mul_of_nonneg_left (hyqn.trans hyn) hM.le)
    _ = _ := by dsimp only [K]; ring
  have hMean : |rawMean x.D.energy u - rawMean x.D.energy v| ≤ K := calc
    _ ≤ ‖u - v‖ * (‖a‖ + ‖b‖) := mean_difference_of_graphs ha hb
    _ ≤ (L^(2*m))⁻¹ * (K * L^(2*m)) :=
      mul_le_mul hError' hSum (by positivity) (by positivity)
    _ = K := by field_simp
  change ‖rawMean x.D.energy u / L - rawMean x.D.energy v / L‖ ≤ K / L
  rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hL₀]
  exact div_le_div_of_nonneg_right hMean hL₀.le

end QG.Scalar.Laboratory
