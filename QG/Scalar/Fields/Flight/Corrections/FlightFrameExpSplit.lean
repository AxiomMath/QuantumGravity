import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpIntertwine

noncomputable section

namespace QG.Scalar.Fields

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem flight_frame_exp_split (Y : F →L[ℝ] F) (A : E →L[ℂ] E)
    (V : E →L[ℝ] F) (J : E →L[ℝ] E)
    (hJ : ∀ u, J (J u) = u) (hA : ∀ u, J (A u) = A (J u))
    (hY : ∀ u, Y (V u) = V (A (J u))) (u : E) :
    NormedSpace.exp (-Y) (V u) =
      V ((2:ℂ)⁻¹ • (NormedSpace.exp (-A) (u + J u) + NormedSpace.exp A (u - J u))) := by
  let plus : E →L[ℝ] F := V.comp (ContinuousLinearMap.id ℝ E + J)
  let minus : E →L[ℝ] F := V.comp (ContinuousLinearMap.id ℝ E - J)
  have hPlus (x : E) : (-Y) (plus x) = plus ((-A) x) := by
    change -(Y (V (x + J x))) = V (-A x + J (-A x))
    rw [hY, ← map_neg]
    simp only [map_add, hJ, map_neg, hA, neg_add_rev]
  have hMinus (x : E) : (-Y) (minus x) = minus (A x) := by
    change -(Y (V (x - J x))) = V (A x - J (A x))
    rw [hY, ← map_neg]
    simp only [map_sub, hJ, hA, neg_sub]
  have hComm : Commute J (A.restrictScalars ℝ) :=
    ContinuousLinearMap.ext hA
  have hCommNeg : Commute J ((-A).restrictScalars ℝ) := hComm.neg_right
  have hExp (B : E →L[ℂ] E) (hB : Commute J (B.restrictScalars ℝ)) (x : E) :
      J (NormedSpace.exp B x) = NormedSpace.exp B (J x) := by
    have h := congrArg (fun C : E →L[ℝ] E => C x) hB.exp_right.eq
    change J (NormedSpace.exp (B.restrictScalars ℝ) x) =
      NormedSpace.exp (B.restrictScalars ℝ) (J x) at h
    simpa only [flight_frame_exp_real] using h
  have hExpPlus : NormedSpace.exp (-Y) (V (u + J u)) = V (NormedSpace.exp (-A) (u + J u)) := by
    have h := flight_frame_exp_intertwine (-Y) (-A) plus hPlus u
    change NormedSpace.exp (-Y) (V (u + J u)) =
      V (NormedSpace.exp (-A) u + J (NormedSpace.exp (-A) u)) at h
    simpa only [hExp (-A) hCommNeg u, ← map_add] using h
  have hExpMinus : NormedSpace.exp (-Y) (V (u - J u)) = V (NormedSpace.exp A (u - J u)) := by
    have h := flight_frame_exp_intertwine (-Y) A minus hMinus u
    change NormedSpace.exp (-Y) (V (u - J u)) =
      V (NormedSpace.exp A u - J (NormedSpace.exp A u)) at h
    simpa only [hExp A hComm u, ← map_sub] using h
  have hInput : (2 : ℝ)⁻¹ • ((u + J u) + (u - J u)) = u := by
    rw [show (u + J u) + (u - J u) = u + u by abel, ← two_smul ℝ,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hHalf (x : E) : (2 : ℂ)⁻¹ • x = (2 : ℝ)⁻¹ • x := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat] using Complex.coe_smul ((2 : ℝ)⁻¹) x
  calc
    NormedSpace.exp (-Y) (V u) =
        NormedSpace.exp (-Y) (V ((2 : ℝ)⁻¹ • ((u + J u) + (u - J u)))) := by rw [hInput]
    _ = (2 : ℝ)⁻¹ • (NormedSpace.exp (-Y) (V (u + J u)) +
          NormedSpace.exp (-Y) (V (u - J u))) := by simp only [map_add, map_smul]
    _ = V ((2 : ℂ)⁻¹ • (NormedSpace.exp (-A) (u + J u) + NormedSpace.exp A (u - J u))) := by
      rw [hExpPlus, hExpMinus, ← map_add, ← map_smul, hHalf]

end QG.Scalar.Fields
