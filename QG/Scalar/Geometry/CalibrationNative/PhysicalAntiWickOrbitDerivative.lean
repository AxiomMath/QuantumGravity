import QG.Scalar.Geometry.CalibrationNative.PhysicalSharpFractionOrbit

/-! Supremum-norm differentiation of the exact angular anti-Wick middle. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.PhysicalAntiWickOrbitDerivative
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open PhysicalNumberOrbitGraph PhysicalFractionNumberPhase PhysicalSharpFractionOrbit
open private phase_symm from QG.Scalar.Geometry.CalibrationNative.PhysicalSharpFractionOrbit

variable {H : Hilbert}

private abbrev Mesh (P : DS.Modes) := EuclideanSpace ℂ (Fin P.d)

private def kernel (P : DS.Modes) (B : Amp → ℝ) (u v : Amp) (z : Mesh P) : ℂ :=
  (B (P.vector z) : ℂ) * Complex.exp (pairAmp u (P.vector z) + pairAmp (P.vector z) v -
    (‖z‖ ^ 2 : ℝ)) / (Real.pi : ℂ) ^ P.d

private theorem coherent_total (F : Fock H 1) :
    Total (fun f : {u : Amp // Amplitude u} => F.expVec f.1) := by
  apply (totalSpan _).mpr
  rw [show Set.range (fun f : {u : Amp // Amplitude u} => F.expVec f.1) =
      F.expVec '' {u | Amplitude u} by
    ext v
    exact ⟨fun ⟨u, hu⟩ => ⟨u.1, u.2, hu⟩, fun ⟨u, hu, hv⟩ => ⟨⟨u, hu⟩, hv⟩⟩]
  exact F.total

private theorem antiWick_unique {F : Fock H 1} {P : DS.Modes} {B : Amp → ℝ} {M N : Op H}
    (hM : DS.antiWick F P B M) (hN : DS.antiWick F P B N) : M = N := by
  apply onTotal (coherent_total F)
  intro v
  apply eqByTotal (coherent_total F)
  intro u
  exact (hM.2 _ _ u.2 v.2).2.trans (hN.2 _ _ u.2 v.2).2.symm

private theorem antiWick_sub {F : Fock H 1} {P : DS.Modes} {B D : Amp → ℝ} {M N : Op H}
    (hM : DS.antiWick F P B M) (hN : DS.antiWick F P D N) :
    DS.antiWick F P (fun w => B w - D w) (M - N) := by
  refine ⟨hM.1.sub hN.1, fun u v hu hv => ?_⟩
  obtain ⟨hI, hU⟩ := hM.2 u v hu hv
  obtain ⟨hJ, hV⟩ := hN.2 u v hu hv
  change Integrable (kernel P B u v) at hI
  change Integrable (kernel P D u v) at hJ
  change _ = _ * ∫ z, kernel P B u v z at hU
  change _ = _ * ∫ z, kernel P D u v z at hV
  change Integrable (kernel P (fun w => B w - D w) u v) ∧
    ⟪F.expVec u, (M - N) (F.expVec v)⟫_ℂ = _ * ∫ z, kernel P (fun w => B w - D w) u v z
  rw [show kernel P (fun w => B w - D w) u v = kernel P B u v - kernel P D u v by
    funext z; simp only [kernel, Complex.ofReal_sub, Pi.sub_apply]; ring]
  refine ⟨hI.sub hJ, ?_⟩
  change _ = _ * ∫ z, kernel P B u v z - kernel P D u v z
  rw [sub_apply, inner_sub_right, hU, hV, integral_sub hI hJ, mul_sub]

private theorem antiWick_smul {F : Fock H 1} {P : DS.Modes} {B : Amp → ℝ} {M : Op H}
    (hM : DS.antiWick F P B M) (a : ℝ) : DS.antiWick F P (fun w => a * B w) (a • M) := by
  refine ⟨(IsSelfAdjoint.all a).smul hM.1, fun u v hu hv => ?_⟩
  obtain ⟨hI, hU⟩ := hM.2 u v hu hv
  change Integrable (kernel P B u v) at hI
  change _ = _ * ∫ z, kernel P B u v z at hU
  change Integrable (kernel P (fun w => a * B w) u v) ∧
    ⟪F.expVec u, (a • M) (F.expVec v)⟫_ℂ = _ * ∫ z, kernel P (fun w => a * B w) u v z
  rw [show kernel P (fun w => a * B w) u v = fun z => (a : ℂ) * kernel P B u v z by
    funext z; simp only [kernel, Complex.ofReal_mul]; ring]
  refine ⟨hI.const_mul _, ?_⟩
  change ⟪F.expVec u, (a : ℂ) • M (F.expVec v)⟫_ℂ = _
  rw [inner_smul_right, hU, integral_const_mul]
  ring

/-- Supremum control for any witness of the exact compact-symbol operator. -/
theorem antiWick_norm {F : Fock H 1} {P : DS.Modes} {B : Amp → ℝ} {M : Op H}
    (hM : DS.antiWick F P B M) (hB : Continuous (fun z => B (P.vector z)))
    (hK : HasCompactSupport (fun z => B (P.vector z))) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z, |B (P.vector z)| ≤ C) : ‖M‖ ≤ C := by
  obtain ⟨N, hN, hNorm⟩ := NativeAntiWickOperator.exists_with_norm F P _ hB hK B (fun _ => rfl) hC hBound
  rwa [antiWick_unique hN hM] at hNorm

private theorem vector_smul (P : DS.Modes) (a : ℂ) (z : Mesh P) :
    P.vector (a • z) = a • P.vector z := by
  simp only [DS.Modes.vector, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a • z i) • P.b i = a • (z i • P.b i)
  exact smul_assoc a (z i) (P.b i)

/-- The operator-norm derivative is the quantization of the uniform angular
symbol derivative, with a constant one on the remainder and no mesh factor. -/
theorem antiWick_orbit_hasDerivAt {hbar : ℝ} (F : Fock H hbar) (P : DS.Modes)
    {B D : Amp → ℝ} {M C : Op H}
    (hM : DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P B M)
    (hC : DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P D C)
    (hB : Continuous (fun z => B (P.vector z))) (hBK : HasCompactSupport (fun z => B (P.vector z)))
    (hD : Continuous (fun z => D (P.vector z))) (hDK : HasCompactSupport (fun z => D (P.vector z)))
    (hSlope : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z,
      |t⁻¹ * (B (wave (-t) 1 • P.vector z) - B (P.vector z)) - D (P.vector z)| ≤ ε) :
    HasDerivAt (fun t => conjugate (numberPhase F t) M) C 0 := by
  have h0 : conjugate (numberPhase F 0) M = M := by
    ext v : 1
    have hPhase : ∀ v : H.E, numberPhase F 0 v = v := by
      intro z
      change F.number.bounded (wave 0) z = z
      rw [waveZero, boundedOne]
    change numberPhase F 0 (M ((numberPhase F 0).symm v)) = _
    rw [phase_symm, neg_zero, hPhase, hPhase]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, h0]
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hSlope (ε / 2) (half_pos hε)] with t ht
  rw [dist_eq_norm]
  let a := wave (-t) 1
  let B' (w : Amp) := t⁻¹ * (B (a • w) - B w) - D w
  have hRot : DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P
      (fun w => B (a • w)) (conjugate (numberPhase F t) M) := by
    have h := antiWick_number_phase F P hM (-t)
    dsimp only at h
    rw [phase_symm, neg_neg, ← phase_symm F t] at h
    exact h
  let R : Mesh P ≃ₜ Mesh P := Homeomorph.smulOfNeZero a (Complex.exp_ne_zero _)
  have hCom : (fun z => B (a • P.vector z)) = (fun z => B (P.vector z)) ∘ R := by
    funext z
    change B (a • P.vector z) = B (P.vector (a • z))
    rw [vector_smul]
  have hCont : Continuous (fun z => B' (P.vector z)) := by
    unfold B'
    rw [show (fun z => t⁻¹ * (B (a • P.vector z) - B (P.vector z)) - D (P.vector z)) =
      (t⁻¹ • ((fun z => B (a • P.vector z)) - fun z => B (P.vector z))) - (fun z => D (P.vector z)) from rfl,
      hCom]
    exact ((hB.comp R.continuous).sub hB).const_smul _ |>.sub hD
  have hComp : HasCompactSupport (fun z => B' (P.vector z)) := by
    unfold B'
    rw [show (fun z => t⁻¹ * (B (a • P.vector z) - B (P.vector z)) - D (P.vector z)) =
      (t⁻¹ • ((fun z => B (a • P.vector z)) - fun z => B (P.vector z))) - (fun z => D (P.vector z)) from rfl,
      hCom]
    have hDiff := (hBK.comp_homeomorph R).sub hBK
    exact (HasCompactSupport.smul_left (f := fun _ : Mesh P => t⁻¹) hDiff).sub hDK
  have hR := antiWick_sub (antiWick_smul (antiWick_sub hRot hM) t⁻¹) hC
  exact (antiWick_norm hR hCont hComp (half_pos hε).le ht).trans_lt (half_lt_self hε)

end QG.Scalar.Geometry.PhysicalAntiWickOrbitDerivative
