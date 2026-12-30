import QG.Scalar.Measurements.Area.Exterior.Operators

/-! Exterior configuration approximation of a difference with matching moments. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Evaporation.TerminalPhysicalReflection
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

set_option maxHeartbeats 1000000

open private mode_norm_sq from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum
open private screen_realSection_of_axis from QG.Scalar.Measurements.Area.Exterior.Commutant
open private correctedPacket_zero from QG.Scalar.Measurements.Area.Exterior.Screen
open private rowDifference_norm_sq from QG.Scalar.Measurements.Area.Exterior.ProjectionWeyl

/-- For a finite bank of degree at most `M`, the difference with fitted
low moments has an exterior real configuration with the summed row error. -/
theorem exists_exterior_fittedDifference (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (c : Constants) (I : Band) (K T : ℝ) (m M : ℕ)
      (s : Finset ModeIndex) (y z : realFrameSpace),
      2*I.B+|2*I.center| ≤ R →
      1 ≤ T → R*T^3+R*T ≤ (m : ℝ)*Real.log T →
      8*((m : ℝ)+2) ≤ Real.sqrt K → 2*(m : ℝ)*Real.log T ≤ K →
      let β := Real.exp (-K+2*Real.sqrt K)
      whiteInfraredCut T y = y → whiteInfraredCut β z = z →
      (∀ j ∉ s, whiteRadialEquiv y j = 0 ∧ whiteRadialEquiv z j = 0) →
      (∀ j ∈ s, j.degree ≤ M ∧ ‖whiteRadialEquiv y j‖ ≤ 1 ∧
        ‖whiteRadialEquiv z j‖ ≤ Real.exp (((m : ℝ)+5/4)*K) ∧
        ∀ k ≤ m, ⟪radialMoment T k, whiteRadialEquiv y j⟫_ℝ =
          ⟪radialMoment β k, whiteRadialEquiv z j⟫_ℝ) →
      ∃ v ∈ whiteExteriorSpace c I true,
        ‖v-(y-z)‖ ≤ C * Real.sqrt (s.card : ℝ) * Real.exp (-(m : ℝ)*Real.log T) := by
  obtain ⟨C, hC, hBound⟩ := radialCut_difference_correction_bound R hR
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro c I K T m M s y z hRI hT hHigh hLow hK β hy hz hOutside hOn
  have hβ : β ≤ T := by
    have hLog : 0 ≤ Real.log T := Real.log_nonneg hT
    have hK₀ : 0 ≤ K := (by positivity : 0 ≤ 2*(m : ℝ)*Real.log T).trans hK
    have h₂ : 2 * Real.sqrt K ≤ K := by
      have h₁ : 2 ≤ Real.sqrt K := by
        have hm : (0 : ℝ) ≤ m := by positivity
        linarith only [hLow, hm]
      have h := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg K)
      nlinarith only [h, Real.sq_sqrt hK₀]
    exact (Real.exp_le_one_iff.mpr (by linarith only [h₂])).trans hT
  have hY (j : ModeIndex) : radialCut T (whiteRadialEquiv y j) = whiteRadialEquiv y j := by
    rw [← whiteInfraredCut_coordinate, hy]
  have hZ (j : ModeIndex) : radialCut β (whiteRadialEquiv z j) = whiteRadialEquiv z j := by
    rw [← whiteInfraredCut_coordinate, hz]
  let f (j : ModeIndex) : ℝ → ℝ := if j ∈ s then
    fun p => radialCutRep T (whiteRadialEquiv y j) p-radialCutRep β (whiteRadialEquiv z j) p else 0
  have hMeas (j : ModeIndex) : Measurable (f j) := by
    by_cases hj : j ∈ s
    · simp only [f, ite_eq_left hj]
      exact (radialCutRep_measurable _ _).sub (radialCutRep_measurable _ _)
    · simp only [f, ite_eq_right hj]
      exact measurable_const
  have hLp (j : ModeIndex) : MemLp (f j) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    by_cases hj : j ∈ s
    · simp only [f, ite_eq_left hj]
      exact (radialCutRep_memLp _ _).sub (radialCutRep_memLp _ _)
    · simp only [f, ite_eq_right hj]
      exact MemLp.zero
  have hS (j : ModeIndex) (p : ℝ) (_ : p ∈ Ioi (0 : ℝ)) (hp : T < p) : f j p = 0 := by
    by_cases hj : j ∈ s
    · simp only [f, ite_eq_left hj, radialCutRep_outside _ hp, radialCutRep_outside _ (hβ.trans_lt hp), sub_self]
    · simp [f, hj]
  have hFin : (Function.support f).Finite := s.finite_toSet.subset (fun j hj => by
    by_contra hj'
    exact hj (ite_eq_right hj'))
  obtain ⟨u, hu, hOrth⟩ := exists_correctedScreen c I true M hR hRI f hMeas hLp hS hFin
  let D (j : ModeIndex) := correctedPacket R (whiteSlotOdd true j) (exteriorCorrectionOrder M j) (f j)
  have huR := screen_realSection_of_axis u (fun j p => D j p.val) hu
  let v := realFrameOfAmp (frameRep (u : RealFrameAmbient)) huR
  have hU : whiteScreenInclusion v = u := by
    apply Subtype.ext
    exact frameRep_ext (realFrameOfAmp_rep (frameRep (u : RealFrameAmbient)) huR)
  have hV (j : ModeIndex) : (whiteRadialEquiv v j : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => D j p.val := by
    have h := whiteRadial_apply_ae v j
    rw [← whiteRadialEquiv_apply, hU] at h
    filter_upwards [h, hu j] with p hp hRow
    have hA : conj (whiteSlotAxis j) * whiteSlotAxis j = 1 := by
      by_cases hj : angularParity j = 1 <;> simp [whiteSlotAxis, hj, ← pow_two, Complex.I_sq]
    rw [hp, hRow, ← mul_assoc, hA, one_mul, Complex.ofReal_re]
  refine ⟨v, (mem_whiteExteriorSpace_screen_iff c I true v).2 (by simpa only [hU] using hOrth), ?_⟩
  let a := y-z
  have hF (j : ModeIndex) : (whiteRadialEquiv a j : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => f j p.val := by
    change ((whiteRadialEquiv (y-z) j : WhiteRadialLp) : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure] _
    rw [map_sub]
    change ((whiteRadialEquiv y j-whiteRadialEquiv z j : WhiteRadialLp) : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure] _
    by_cases hj : j ∈ s
    · have h₁ := (radialCutRep_ae T (whiteRadialEquiv y j)).symm
      have h₂ := (radialCutRep_ae β (whiteRadialEquiv z j)).symm
      rw [hY j] at h₁
      rw [hZ j] at h₂
      filter_upwards [Lp.coeFn_sub (whiteRadialEquiv y j) (whiteRadialEquiv z j), h₁, h₂] with p hp h₁ h₂
      simp only [hp, Pi.sub_apply, h₁, h₂, f, ite_eq_left hj]
    · rw [(hOutside j hj).1, (hOutside j hj).2, sub_self]
      rw [show f j = 0 from ite_eq_right hj]
      exact Lp.coeFn_zero ℝ 2 areaRadialMeasure
  let gain := Real.exp (-(m : ℝ)*Real.log T)
  have hRow (j : ModeIndex) (hj : j ∈ s) :
      ‖whiteRadialEquiv v j-whiteRadialEquiv a j‖^2 ≤ C*gain^2 := by
    obtain ⟨hDegree, hy₁, hz₁, hMom⟩ := hOn j hj
    have h := hBound K T (whiteSlotOdd true j) m (whiteRadialEquiv y j) (whiteRadialEquiv z j)
      hT hHigh hLow hK (by rwa [hY j]) (by rwa [hZ j]) hMom
    have hOrder : exteriorCorrectionOrder M j = 0 :=
      ite_eq_right (fun h => (not_lt_of_ge hDegree) h.2)
    have h₁ : IntegrableOn (fun p => (1+p)*(D j p-f j p)^2) (Ioi 0) := by
      simpa only [D, hOrder, f, ite_eq_left hj] using h.1
    refine (rowDifference_norm_sq _ _ _ _ (hV j) (hF j) h₁).trans ?_
    simpa only [D, hOrder, f, ite_eq_left hj] using h.2
  have hZero (j : ModeIndex) (hj : j ∉ s) : whiteRadialEquiv v j-whiteRadialEquiv a j = 0 := by
    have hf₀ : f j = 0 := ite_eq_right hj
    have hD₀ : D j = 0 := by simp only [D, hf₀, correctedPacket_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (whiteRadialEquiv v j) (whiteRadialEquiv a j),
      hV j, hF j, Lp.coeFn_zero ℝ 2 areaRadialMeasure] with p hp hv hf hz
    simp only [hp, Pi.sub_apply, hv, hf, hD₀, hf₀, Pi.zero_apply, sub_self, hz]
  change ‖v-a‖ ≤ Real.sqrt C * Real.sqrt (s.card : ℝ) * gain
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖v-a‖^2 = ‖whiteRadialEquiv (v-a)‖^2 :=
      (congrArg (fun x : ℝ => x^2) (whiteRadialEquiv.norm_map (v-a))).symm
    _ = ∑' j, ‖whiteRadialEquiv v j-whiteRadialEquiv a j‖^2 := by
      rw [map_sub]
      exact mode_norm_sq (whiteRadialEquiv v-whiteRadialEquiv a)
    _ = ∑ j ∈ s, ‖whiteRadialEquiv v j-whiteRadialEquiv a j‖^2 := by
      exact tsum_eq_sum (fun j hj => by rw [hZero j hj, norm_zero, zero_pow (by decide)])
    _ ≤ ∑ _ ∈ s, C*gain^2 := Finset.sum_le_sum hRow
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt hC.le,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

end QG.Scalar.Measurements.Area.Exterior
