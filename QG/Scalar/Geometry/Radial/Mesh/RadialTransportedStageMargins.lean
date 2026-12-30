import QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStage
import QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor

/-! Uniform physical ADM and outer-sphere margins on the transported chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol Dirichlet
open QG.ScalarModel.BH (Schedule units)
open private partialD_dilation integrate_dilated dilatedEnergy_inv
  from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private conformal_momentum_limit_of_derivative_end
  from QG.Scalar.Geometry.Radial.Evolution.RadialContinuation
open private regularSolve_of_scalar_fields from QG.Scalar.Geometry.Radial.Evolution.RadialSolve

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private theorem scalarSliceEnergy_dilated {L : ℝ} (hL : 0 < L) (y : Amp) :
    scalarSliceEnergy (dilatedEnergy L y) = L * scalarSliceEnergy y := by
  let f (x : Space3) := (∑ i, partialD (position y sc) i x ^ 2) + velocity y sc x ^ 2
  have hPos : position (dilatedEnergy L y) sc =
      (fun x => position y sc (L⁻¹ • x)) := funext (dilatedEnergy_position hL y sc)
  unfold scalarSliceEnergy
  simp_rw [hPos, partialD_dilation, dilatedEnergy_velocity hL, mul_pow,
    ← Finset.mul_sum, ← mul_add]
  exact integrate_dilated hL f

private theorem onBranch_stationary_aux_value_upper (B : ℕ → ℝ) :
    ∃ M ≥ (1 : ℝ), ∀ {y u : Amp} {a : Aux} {d : ℝ} {solve : Amp → Aux},
      QG.Canonical.BH.onBranch y a 6 d B solve → SmoothEnergy u →
      xNorm 6 (u-y) < d → ∀ x : Space3, 1 + (solve u).1.1 x ≤ M := by
  obtain ⟨R, hR, hrep⟩ := exists_auxiliary_of_stationary
  let L := (Fintype.card SmallBranch.AuxCoordinate : ℝ) * max (B 0) 0
  let U := scalarDerivativeBCF [] (by simp)
  let N := ‖U‖ * (R * L)
  have hN : 0 ≤ N := by dsimp only [N, L]; positivity
  refine ⟨1 + N, by linarith, fun {y u a d solve} hbranch hu hnear x => ?_⟩
  let b := solve u
  have hnorm : SmallBranch.auxNorm b ≤ L :=
    (onBranch_auxNorm_le_zeroth_bound hbranch hu hnear).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  obtain ⟨p, hEq, _, hp⟩ := hrep (hbranch.2 _ hu hnear).1 (R := L + 1)
    ⟨onBranch_memLp_derivative hbranch hu hnear, by linarith⟩
  change realizeAux p = b at hEq
  have hχ : ‖b.1.1 x‖ ≤ N := by
    rw [← hEq]
    change ‖U p.1.1 x‖ ≤ N
    refine ((U p.1.1).norm_coe_le_norm x).trans ((U.le_opNorm p.1.1).trans ?_)
    exact mul_le_mul_of_nonneg_left (((norm_fst_le p.1).trans (norm_fst_le p)).trans
      (hp.trans (mul_le_mul_of_nonneg_left hnorm hR.le))) (norm_nonneg U)
  exact add_le_add le_rfl ((le_abs_self (b.1.1 x)).trans hχ)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On the actual stage datum, one compact-date overlap width suffices for
stationarity. Rotation uniqueness then gives the regular unit-end solve,
one positive ADM margin, and a transverse greatest six-mass sphere. -/
theorem continuation_transported_stage_margins_of_overlap
    (A : QG.Canonical.BH.Continuation g J) {I : Set ℝ} (hI : IsCompact I) :
    ∃ d > (0 : ℝ), ∃ lower > (0 : ℝ), ∀ t ∈ I, ∀ {s : Schedule} {j : ℕ}
      (S : Stage s j) (z : Amp), Amplitude z → ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      let q := S.radialData z
      let u := toEnergy units q
      let b := dilatedSolve L (A.solve t) u
      let ψ := radialFourthRoot b
      xNorm 6 (u - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) < d →
      Energy.Stationary units u 0 b ∧
        ((∀ U : Space3 ≃ₗᵢ[ℝ] Space3, Energy.Stationary units u 0 (rotatedAux U b) →
          (rotatedAux U b).1.1 = b.1.1) →
          regularSolve q b ψ ∧ lower ≤ mass ψ ∧
          IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
          1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ))) := by
  obtain ⟨d₁, hd₁, m, hm, hFloor⟩ := continuation_scalarSliceEnergy_floor A hI
  obtain ⟨W, _, _, hIW, _, _, _, d₂, hd₂, _, _, _, ⟨B, hBranch⟩, _⟩ := A.moves I hI
  obtain ⟨M, hM, hUpper⟩ := onBranch_stationary_aux_value_upper B
  let d := min d₁ d₂
  let lower := (m / 4) / (2 * M ^ 7)
  have hd : 0 < d := lt_min hd₁ hd₂
  have hM₀ := zero_lt_one.trans_le hM
  have hlower : 0 < lower := by dsimp [lower]; positivity
  refine ⟨d / (2 * 4 ^ (6 : ℕ)), by positivity, lower, hlower,
    fun t ht s j S z hz L hL hoverlap => ?_⟩
  let q := S.radialData z
  let u := toEnergy units q
  let v := dilatedEnergy L⁻¹ u
  let solve := dilatedSolve L (A.solve t)
  let b := solve u
  let ψ := radialFourthRoot b
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hs : SmoothEnergy u := stage_radialData_smoothEnergy S hz
  obtain ⟨hpre, hnear'⟩ := continuation_inverse_dilated_overlap A t hL hs hoverlap
  have chart := hBranch t (hIW ht)
  have hnear₂ := hnear'.trans_le (min_le_right d₁ d₂)
  have hstat := dilatedSolve_stationary hLpos chart hpre hnear₂
  refine ⟨hstat, fun huniq => ?_⟩
  have hr := stage_conformal_radial_of_stationary_unique S hz solve hstat huniq
  have hy : ScalarOnly u := scalarOnly_spherical_energy _
  have hc := stationary_radialFourthRoot hstat hy hr
  have hn (x : Space3) : 0 ≤ radialFourthRoot b ‖x‖ := radialFourthRoot_nonneg b _
  have hend (i k : Axis) : Tendsto (partialD (b.1.2 i) k) (Bornology.cobounded Space3) (𝓝 0) := by
    let c := A.solve t v
    have hd := onBranch_partialD_tendsto_cobounded chart hpre hnear₂ (false, some i) k
    have he : Tendsto (fun x : Space3 => L⁻¹ • x) (Bornology.cobounded Space3)
        (Bornology.cobounded Space3) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.smulOfNeZero (α := Space3) L⁻¹ (inv_ne_zero hLpos.ne')).isClosedEmbedding.tendsto_cocompact
    change Tendsto (partialD (fun x => c.1.2 i (L⁻¹ • x)) k) _ _
    rw [partialD_dilation]
    simpa only [mul_zero, Function.comp_apply, auxiliarySlot, c, v, u, q] using (hd.comp he).const_mul L⁻¹
  have hSolve : regularSolve q b ψ := regularSolve_of_scalar_fields hs hstat hy hc hn
    (fun U x => (radial_scalar_fields (spherical_is_radial _) U x).1)
    (fun U x => (radial_scalar_fields (spherical_is_radial _) U x).2)
    (conformal_momentum_limit_of_derivative_end hstat hy hc hn hend)
  have hCap (x : Space3) : ψ ‖x‖ ≤ M := by
    have hb' := hUpper chart hpre hnear₂ (L⁻¹ • x)
    change 1 + b.1.1 x ≤ M at hb'
    have hψ := (hSolve.2.2.1 x).2.1
    change b.1.1 x = ψ ‖x‖ ^ 4 - 1 at hψ
    rw [hψ] at hb'
    exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hM₀.le
      ((by linarith : ψ ‖x‖ ^ 4 ≤ M).trans (le_self_pow₀ hM (by decide : 4 ≠ 0)))
  have hEnergy : m / 4 ≤ scalarSliceEnergy u := by
    have hf := hFloor t ht v hpre (hnear'.trans_le (min_le_left d₁ d₂))
    have hEq := scalarSliceEnergy_dilated hLpos v
    rw [show dilatedEnergy L v = u from dilatedEnergy_inv hLpos u] at hEq
    rw [hEq]
    calc
      m / 4 ≤ L * m := by nlinarith only [mul_le_mul_of_nonneg_right hL.1 hm.le]
      _ ≤ L * scalarSliceEnergy v := mul_le_mul_of_nonneg_left hf hLpos.le
  have hMass : lower ≤ mass ψ :=
    (div_le_div_of_nonneg_right hEnergy (by positivity)).trans
      (regularSolve_adm_lower_of_scalarSliceEnergy hSolve hM hCap)
  obtain ⟨hRoot, hDeriv⟩ := regularSolve_outerSixSphere hSolve (hlower.trans_le hMass)
  exact ⟨hSolve, hMass, hRoot, hDeriv⟩

end QG.Scalar.Geometry
