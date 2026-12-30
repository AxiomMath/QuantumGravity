import QG.Scalar.Laboratory.Dials.LabCircleResidual
import QG.Scalar.Laboratory.Controls.LabDatedDuhamel

/-! Dated comparison for the original finite dial and translated pulse. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency ω)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem labContinuousOn_integral {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ → x.H.E} (hF : Continuous F.uncurry) {l u : ℝ} (hlu : l ≤ u) :
    ContinuousOn (fun a => ∫ θ in l..u, F a θ) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨b, hb⟩ := (hK.prod (isCompact_Icc (a := l) (b := u))).exists_bound_of_continuousOn
    hF.continuousOn
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => b)
  · intro a
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro a
    exact Eventually.of_forall fun θ hθ =>
      hb (a, θ) ⟨a.property, Ioc_subset_Icc_self (uIoc_of_le hlu ▸ hθ)⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ =>
      hF.comp (continuous_subtype_val.prodMk continuous_const)

private theorem labCircle_comparison_continuity {C : Circle D S ε y g t} (P : Trajectory C)
    {r : ℕ} (B : DialBank x r) (s : Preset) {v : ℝ → x.H.E} (hv : Continuous v)
    {K : Set ℝ} (hK : IsCompact K) :
    ContinuousOn (fun a => liftPacket B C s a (fun θ => P.U θ a (v θ))) K ∧
    ContinuousOn (fun a => ∑ k, B.V s k (labCircleColumnError P B.Q a v k)) K := by
  let F (k : Frequency r) (a : ℝ) := labCircleLiftColumn C k a (fun θ => P.U θ a (v θ))
  let G (k : Frequency r) (a : ℝ) :=
    labCircleLiftColumn C k a (fun θ => C.B (a/S+θ) (P.U θ a (v θ)))
  let M (k : Frequency r) (a : ℝ) := labCirclePotentialColumn C k (fun l => B.Q (F l a))
  have hU := labCircle_fibreColumn_continuous P hv
  have harg : Continuous (fun z : ℝ × ℝ => z.1/S+z.2) := by fun_prop
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hphase (k : Frequency r) : Continuous (labCirclePhase C (ω k)).uncurry :=
    (hcis.comp (continuous_const.mul harg)).mul
      ((C.pulse.1 0).continuous.comp (continuous_const.add continuous_snd))
  have hCB : Continuous C.B := (C.regular.1 0).continuous
  have hlen : -C.Δ ≤ C.Δ := by linarith [C.narrow.1]
  have hF (k : Frequency r) : ContinuousOn (F k) K :=
    continuousOn_const.smul (labContinuousOn_integral hK
      (F := fun a θ => labCirclePhase C (ω k) a θ • P.U θ a (v θ))
      ((hphase k).smul hU) hlen)
  have hG (k : Frequency r) : ContinuousOn (G k) K :=
    continuousOn_const.smul (labContinuousOn_integral hK
      (F := fun a θ => labCirclePhase C (ω k) a θ • C.B (a/S+θ) (P.U θ a (v θ)))
      ((hphase k).smul ((hCB.comp harg).clm_apply hU)) hlen)
  have hM (k : Frequency r) : ContinuousOn (M k) K := by
    have he (a : ℝ) : M k a =
        (∑ l, C.entry k l (B.Q (F l a))) - ω k • B.Q (F k a) := by
      rw [labCircle_entry_apply_sum]
      change M k a = ω k • B.Q (F k a) + M k a - ω k • B.Q (F k a)
      abel
    change ContinuousOn (fun a => M k a) K
    simp_rw [he]
    have hp (l : Frequency r) := B.Q.continuous.comp_continuousOn (hF l)
    exact (continuousOn_finsetSum _ (fun l _ =>
      (C.entry k l).continuous.comp_continuousOn (hp l))).sub (continuousOn_const.smul (hp k))
  constructor
  · change ContinuousOn (fun a => ∑ k, B.V s k (F k a)) K
    exact continuousOn_finsetSum _ fun k _ => (B.V s k).continuous.comp_continuousOn (hF k)
  · change ContinuousOn (fun a => ∑ k, B.V s k (G k a - M k a)) K
    exact continuousOn_finsetSum _ fun k _ =>
      (B.V s k).continuous.comp_continuousOn ((hG k).sub (hM k))

private theorem labCircle_rescale_selfAdjoint {d : Op x.H} (hD : IsSelfAdjoint d) (m : ℝ) :
    IsSelfAdjoint (m • d) := by
  change star (m • d) = m • d
  rw [star_smul, hD.star_eq, star_trivial]

/-- At any two dates in the active closed interval, the actual finite dial
follows the lifted branch up to the integrated potential compression error. -/
theorem labCircle_liftPacket_compare {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {r : ℕ} (B : DialBank x r) (s : Preset) {d : Op x.H}
    (hd : blockClock B C d s) (hD : IsSelfAdjoint d) {v : ℝ → x.H.E} (hv : Continuous v)
    {a b : ℝ} (ha : -S ≤ a) (hb : b ≤ 4*S) (hab : a ≤ b) :
    let u (z : ℝ) := liftPacket B C s z (fun θ => P.U θ z (v θ))
    ‖u b - faceClippedUnitary ((-S⁻¹ : ℝ) • d) (labCircle_rescale_selfAdjoint hD _) (b-a) (u a)‖ ≤
      S⁻¹ * ∫ z in a..b, ‖∑ k, B.V s k (labCircleColumnError P B.Q z v k)‖ := by
  let u (z : ℝ) := liftPacket B C s z (fun θ => P.U θ z (v θ))
  let e (z : ℝ) := ∑ k, B.V s k (labCircleColumnError P B.Q z v k)
  let ρ (z : ℝ) := (-Complex.I / (S : ℂ)) • e z
  have hcont : ContinuousOn u (Icc a b) ∧ ContinuousOn e (Icc a b) :=
    labCircle_comparison_continuity P B s hv isCompact_Icc
  obtain ⟨hu, he⟩ := hcont
  have hDeriv (z : ℝ) (hz : z ∈ Ioo a b) :
      HasDerivAt u (Complex.I • ((-S⁻¹ : ℝ) • d) (u z) + ρ z) z := by
    have h := labCircle_liftPacket_residual P ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩ B s hd hv
    change HasDerivAt u ((-Complex.I / (S : ℂ)) • (d (u z) + e z)) z at h
    have e₁ : Complex.I • ((-S⁻¹ : ℝ) • d) (u z) =
        (-Complex.I / (S : ℂ)) • d (u z) := by
      simp only [smul_apply, ← Complex.coe_smul, smul_smul,
        Complex.ofReal_neg, Complex.ofReal_inv, div_eq_mul_inv, mul_neg, neg_mul]
    rw [e₁, show ρ z = (-Complex.I / (S : ℂ)) • e z by rfl, ← smul_add]
    exact h
  have h := labDatedDuhamel ((-S⁻¹ : ℝ) • d) (labCircle_rescale_selfAdjoint hD _) hab (u := u) (ρ := ρ) hu
    (continuousOn_const.smul he) hDeriv
  have hρ (z : ℝ) : ‖ρ z‖ = S⁻¹ * ‖e z‖ := by
    simp [ρ, norm_smul, Complex.norm_real, abs_of_pos hS, one_div]
  calc
    _ ≤ ∫ z in a..b, ‖ρ z‖ := h
    _ = _ := by
      simp_rw [hρ]
      exact intervalIntegral.integral_const_mul _ _

end QG.Scalar.Laboratory
