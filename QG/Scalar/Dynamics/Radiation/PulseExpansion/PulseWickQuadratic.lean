import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickBall

/-! A bound linear in the number of active legs, obtained from the cubic
by polarization at two translations of size comparable to √D. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

variable {H : Hilbert} {c : Constants} {S : Sectors H}

private theorem pulse_odd_norm (F : ℝ → H.E) (q : H.E) {N D B : ℝ}
    (hN : 0 ≤ N) (hD : 0 < D) (hB : 0 ≤ B)
    (hOdd : ∀ s : ℝ, (12 * s : ℝ) • q =
      (8 : ℝ) • (F s - F (-s)) - (F (2*s) - F (-(2*s))))
    (hBound : ∀ t : ℝ, |t| * N ≤ 2*Real.sqrt D → ‖F t‖ ≤ B*D^(3/2:ℝ)) :
    ‖q‖ ≤ 2*B*D*N := by
  have hS := Real.sqrt_pos.mpr hD
  have hPow : D^(3/2:ℝ) = D * Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 2 [← Real.rpow_one D]
    rw [← Real.rpow_add hD]
    norm_num
  have hAux (a : ℝ) (ha : N < a) : ‖q‖ ≤ 2*B*D*a := by
    have ha₀ := hN.trans_lt ha
    let s := Real.sqrt D/a
    have hs : 0 < s := by unfold s; positivity
    have h₁ : s*N ≤ Real.sqrt D :=
      (mul_le_mul_of_nonneg_left ha.le hs.le).trans_eq (div_mul_cancel₀ _ ha₀.ne')
    have hPair (u : ℝ) (hu : |u| * N ≤ 2*Real.sqrt D) :
        ‖F u - F (-u)‖ ≤ 2*(B*D^(3/2:ℝ)) := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hBound u hu)
        (hBound _ (by rwa [abs_neg])))
    have h := norm_sub_le ((8:ℝ) • (F s - F (-s))) (F (2*s)-F (-(2*s)))
    rw [← hOdd, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 12*s),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)] at h
    have h₂ := hPair s (by rw [abs_of_pos hs]; linarith)
    have h₃ := hPair (2*s) (by rw [abs_of_pos (by positivity),mul_assoc]; linarith)
    apply (mul_le_mul_iff_right₀ (show 0 < 12*s by positivity)).mp
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h₃).trans ?_)
    rw [hPow]
    dsimp only [s]
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hB hD.le) hS.le]
  exact ge_of_tendsto (show Tendsto (fun a => 2*B*D*a) (𝓝[>] N) (𝓝 (2*B*D*N)) from
      (tendsto_const_nhds.mul nhdsWithin_le_nhds)) (eventually_mem_nhdsWithin.mono hAux)

/-- On each uncompressed shell, the 3/2 power of the active energy is
reduced to one by the exact odd difference. No domain loss depends on
the shell, its thresholds, or the displaced label. -/
theorem pulse_quadratic_window (S : Sectors H) (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E}
      {R : Op H} {r A : ℝ}, 0 < r → 0 ≤ A → PulseContactCap S c T r A →
      IdealColourGraphBound S c T → IdealColourCoherentSymbol S T R →
      ∀ {X : Amp} (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
      (∀ k, X k ≠ 0 → ‖k‖ ≤ 6/r) →
      ∀ {D : ℝ}, 1 ≤ D → ∀ v : (idealColourEnergyPower S c).domain,
        (S.fock c.hbar).energy.P (Iic (D/r)) v = (v : H.E) →
        ‖idealColourQuadratic S c T hX hW v‖ ≤ K*A*D*normAmp X*‖(v : H.E)‖ := by
  obtain ⟨K,hK,hMove⟩ := contact_displaced_ball S c
  refine ⟨34*K,by positivity,?_⟩
  intro T R r A hr hA hCap hT hSymbol X hX hW hSupp D hD v hv
  let F t := idealColourConjugated S c T hX hW t v
  have hD₀ := zero_lt_one.trans_le hD
  have hOdd (s : ℝ) := idealColourQuadratic_odd_difference S c T hX hW hT hSymbol s v
  refine (pulse_odd_norm F _ (by exact Real.sqrt_nonneg _ : 0 ≤ normAmp X) hD₀
    (show 0 ≤ 17*A*(K*‖(v:H.E)‖) by positivity) hOdd ?_).trans_eq (by ring)
  intro t ht
  have hd := ((idealColourDisplacement_graph S c hX hW t).choose_spec.2 v).choose
  unfold F
  rw [idealColourConjugated_apply S c T hX hW t v hd,LinearIsometryEquiv.norm_map]
  have hWidth : r/D ≤ r := div_le_self hr.le hD
  have h := hCap.ball hT (div_pos hr hD₀) hWidth hA ⟨_,hd⟩ (hMove hr hD hX hSupp ht hv)
  rw [show r / (r/D) = D by field_simp] at h
  exact h.trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
