import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorGradientSplit
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull

/-! Fixed-order projected estimates for the selected stationary shift strain. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields QG.Boson.TensorTests
open SelectedScalarDirection (screenedStrainSpectrum)
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem tangent_screened_strain_spectrum_price (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ B ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C,
      ∃ (d : Space3 → ℂ) (Y : Space3 → Axis → ℂ),
        Measurable d ∧ Integrable d ∧ Integrable (fun k => ‖k‖ * ‖d k‖) ∧
        (A.a r.t).1.1 = inverseReal d ∧
        (∀ j, Measurable (fun k => Y k j)) ∧
        (∀ j l, ∃ H : SpatialLpJets 2 6 (r.tangentShiftStrain j l),
          (fun k => radialNativeShiftStrain Y k (tt j l)) =ᵐ[volume]
            slotFourier (r.tangentShiftStrain j l) H.value ∧
          r.tangentShiftStrain j l = inverseReal (fun k => radialNativeShiftStrain Y k (tt j l))) ∧
        ∀ b i, let F := fun k => (radialScreenWeight m k : ℂ) * screenedStrainSpectrum d Y b i k
          MemLp F 2 volume ∧ lpNorm F 2 volume ≤ B * weight m r := by
  obtain ⟨D, hD, hCoef⟩ := radial_conformal_spectrum_on_compact A hK m
  obtain ⟨_, _, hStrain⟩ :=
    SelectedScalarDirection.tangent_shift_spectrum_priced (A := A) (K := K) hK hC
  obtain ⟨E, hE, hJets⟩ := tangent_shift_strain_jets (A := A) (K := K) hK hC hm
  let G : ℝ := 2^m * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^m)) * E
  obtain ⟨S, hS, hScreen⟩ := radial_screen_native_shift_output_weighted_L2
  let B : ℝ := ‖(radialAngularFactor : ℂ)‖ * (S.toReal * D * ((Fintype.card Component : ℝ) * G))
  refine ⟨B, by dsimp only [B]; positivity, fun r => ?_⟩
  obtain ⟨d, hd, hd₁, hMoment, hEq, hPrice, hPriceBound⟩ := hCoef r.t r.ht
  obtain ⟨Y, hY, hStrainEq, _⟩ := hStrain r
  have hInput (b : Component) :
      let U := fun k => (radialScreenWeight m k : ℂ) * radialNativeShiftStrain Y k b
      MemLp U 2 volume ∧ lpNorm U 2 volume ≤ G * weight m r := by
    rcases b with ⟨i,j⟩ | b
    · obtain ⟨H₆, hSpec, _⟩ := hStrainEq i j
      have hJ := hJets r i j
      let H : SpatialLpJets 2 m (r.tangentShiftStrain i j) :=
        ⟨hJ.smooth, fun a ha => (hJ.bound a ha).1⟩
      let U (k : Space3) := (radialScreenWeight m k : ℂ) * radialNativeShiftStrain Y k (tt i j)
      let p (k : Space3) := (1 + ‖k‖)^m *
        ‖slotFourier (r.tangentShiftStrain i j) H.value k‖
      have hMeas : AEStronglyMeasurable U volume := by
        have hY (k : Axis) : Measurable (fun x => Y x k) := (hY k).1
        simp only [U, radialScreenWeight, radialNativeShiftStrain, tt, Sum.elim_inl]
        fun_prop
      have he : (fun k => ‖U k‖) =ᵐ[volume] p := by
        filter_upwards [hSpec] with k hk
        dsimp only [U, p, radialScreenWeight]
        rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hP := radial_ordinary_spectrum_price H (fun a ha => (hJ.bound a ha).2)
      refine ⟨(memLp_norm_iff hMeas).mp (hP.1.ae_eq he.symm), ?_⟩
      change lpNorm U 2 volume ≤ G * weight m r
      rw [← lpNorm_norm hMeas, ← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
      exact hP.2.trans_eq (by dsimp only [G]; ring)
    · simp only [radialNativeShiftStrain, Sum.elim_inr, mul_zero]
      change MemLp (0 : Space3 → ℂ) 2 volume ∧ lpNorm (0 : Space3 → ℂ) 2 volume ≤ _
      rw [lpNorm_zero]
      exact ⟨MemLp.zero, mul_nonneg (by dsimp only [G]; positivity) (weight_nonneg m r)⟩
  refine ⟨d, Y, hd, hd₁, hMoment, hEq, fun j => (hY j).1, hStrainEq, fun b i => ?_⟩
  have hMeas (a : Component) : Measurable (fun k => radialNativeShiftStrain Y k a) := by
    rcases a with ⟨j,l⟩ | a
    · have hY' (j : Axis) : Measurable (fun k => Y k j) := (hY j).1
      simp only [radialNativeShiftStrain, Sum.elim_inl]
      fun_prop
    · simp [radialNativeShiftStrain]
  let p := fun q => (1 + ‖q‖ ^ 2) * (radialScreenWeight m q * (‖q‖ * ‖d q‖))
  let U := fun a k => (radialScreenWeight m k : ℂ) * radialNativeShiftStrain Y k a
  let H := fun k => (radialScreenWeight m k : ℂ) * ((Complex.I * (k i : ℂ)) *
    ∑ a, screenCoordinate a k b * ∫ q, d q * radialNativeShiftStrain Y (k - q) a)
  obtain ⟨hH, hBound⟩ := hScreen m d Y b i hd hMeas hPrice (fun a => (hInput a).1)
  have hPoint (k : Space3) : (radialScreenWeight m k : ℂ) *
      screenedStrainSpectrum d Y b i k = ((radialAngularFactor : ℂ) • H) k := by
    change (radialScreenWeight m k : ℂ) * ((k i : ℂ) * Complex.I *
      ∑ a, ((radialAngularFactor : ℂ) *
        (∫ q, d q * radialNativeShiftStrain Y (k - q) a)) * screenCoordinate a k b) =
      (radialAngularFactor : ℂ) * H k
    have hSumAt : (∑ a, ((radialAngularFactor : ℂ) *
        (∫ q, d q * radialNativeShiftStrain Y (k - q) a)) * screenCoordinate a k b) =
        (radialAngularFactor : ℂ) *
          ∑ a, screenCoordinate a k b * ∫ q, d q * radialNativeShiftStrain Y (k - q) a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hSumAt]
    dsimp only [H]
    ring
  change MemLp (fun k => (radialScreenWeight m k : ℂ) * screenedStrainSpectrum d Y b i k) 2 volume ∧
    lpNorm (fun k => (radialScreenWeight m k : ℂ) * screenedStrainSpectrum d Y b i k) 2 volume ≤ _
  rw [funext hPoint]
  refine ⟨hH.const_smul _, ?_⟩
  have hFin : S * eLpNorm p 2 volume * (∑ a, eLpNorm (U a) 2 volume) ≠ ∞ := by
    apply (ENNReal.mul_lt_top (ENNReal.mul_lt_top hS hPrice.eLpNorm_lt_top) _).ne
    exact ENNReal.sum_lt_top.mpr fun a _ => (hInput a).1.eLpNorm_lt_top
  have hReal : lpNorm H 2 volume ≤ S.toReal * lpNorm p 2 volume * (∑ a, lpNorm (U a) 2 volume) := by
    change eLpNorm H 2 volume ≤
      S * eLpNorm p 2 volume * (∑ a, eLpNorm (U a) 2 volume) at hBound
    have h := ENNReal.toReal_mono hFin hBound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun a _ => (hInput a).1.eLpNorm_ne_top)] at h
    simpa only [toReal_eLpNorm] using h
  have hSum : (∑ a, lpNorm (U a) 2 volume) ≤ (Fintype.card Component : ℝ) * (G * weight m r) := by
    calc
      _ ≤ ∑ _ : Component, G * weight m r := Finset.sum_le_sum fun a _ => (hInput a).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [lpNorm_const_smul, coe_nnnorm]
  calc
    _ ≤ ‖(radialAngularFactor : ℂ)‖ * (S.toReal * D *
        ((Fintype.card Component : ℝ) * (G * weight m r))) := by
      apply mul_le_mul_of_nonneg_left (hReal.trans ?_) (norm_nonneg _)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hPriceBound ENNReal.toReal_nonneg)
        hSum (Finset.sum_nonneg fun a _ => lpNorm_nonneg)
          (mul_nonneg ENNReal.toReal_nonneg hD)
    _ = B * weight m r := by dsimp only [B]; ring


/-- The full frozen-conformal strain has physical weak TT words through
any fixed order m ≥ 6. Their spatial Lebesgue L² norms are uniform on the
compact date set and cost only the selected input xNorm m. -/
theorem tangent_screened_strain_physical_order (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ B ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (a : Axis),
      let F : Metric3 := fun x => Matrix.of fun i j =>
        partialD (r.frozenConformal * r.tangentShiftStrain i j) a x
      ∃ hF : ∀ i j, MemLp (fun x => F x i j) 2 volume,
        ∃ U : Axis → Axis → (l : List Axis) → l.length ≤ m → PhysicalL2,
          (∀ i j, U i j [] (Nat.zero_le m) = spatialTT.starProjection (spatialTensorL2 F hF) (i,j)) ∧
          (∀ i j l hl, ‖U i j l hl‖ ≤ B * weight m r) ∧
          ∀ i j k l (hl : (k :: l).length ≤ m) (g : Test),
            ⟪scalarL2 g, U i j (k :: l) hl⟫_ℝ =
              -⟪scalarL2 (testD k g), U i j l (Nat.le_of_succ_le hl)⟫_ℝ := by
  obtain ⟨B, hB, hSpectrum⟩ := tangent_screened_strain_spectrum_price (A := A) (K := K) hK hC hm
  refine ⟨B, hB, fun r a => ?_⟩
  obtain ⟨d, Y, hd, hd₁, hD, hCon, hY, hStrain, hPrice⟩ := hSpectrum r
  choose H hS using hStrain
  obtain ⟨hF, _, hProj⟩ :=
    r.nonconstant_tangent_strain_physical_projection hd hd₁ hD hCon hY a H (fun i j => (hS i j).1)
  obtain ⟨hG, hFull⟩ := radial_projected_frozen_shift_strain hK hC r a hF
  have hEach (i j : Axis) := radial_screen_physical_weakWords (hPrice (tt i j) a).1
  choose hWord hEach using hEach
  let U (i j : Axis) (l : List Axis) (hl : l.length ≤ m) :=
    realInverseAngular ((hWord i j l hl).toLp _)
  refine ⟨hG, U, fun i j => ?_, fun i j l hl => ?_, fun i j k l hl g => ?_⟩
  · rw [hFull, hProj i j]
    rfl
  · exact ((hEach i j).1 l hl).trans (hPrice (tt i j) a).2
  · exact (hEach i j).2 k l hl g

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
