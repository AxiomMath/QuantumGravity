import QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial
import QG.Scalar.Fields.Transfers.MovingEnergyDilation

/-! Centered powers of the physical free energy after an ordinary displacement. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_free_step from QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

variable {H : Hilbert}

/-- Center the exact displaced Hamiltonian at the energy of its label.
The first centered power spends one comoving graph order, and iterating
does not put the displacement mean into the norm coefficient. -/
theorem rareReturn_closing_displaced_centered_power {h : ℝ} (S : Sectors H)
    (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) g)) →
      ∀ B ≥ (0 : ℝ),
        (∀ j < m, Amplitude (weightAmp (labelWeight (j + 1))
          (Complex.I • weightAmp (fun k => h * ‖k‖) g)) ∧
          normAmp (weightAmp (labelWeight (j + 1))
            (Complex.I • weightAmp (fun k => h * ‖k‖) g)) ≤ B) →
        ∀ {v z : H.E}, Graph ((S.fock h).energy.power m) v z →
          let a := (pairAmp g (weightAmp (fun k => h * ‖k‖) g)).re
          ∃ y, Graph ((S.fock h).energy.mult (fun e : ℝ => ((e-a : ℝ) : ℂ)^m))
            (S.displacement g v) y ∧ ‖y‖ ≤ (2+C*B)^m * ‖z‖ := by
  let E := (S.fock h).energy
  have hE := (S.energyScale hh).nonnegative
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun {g} _ _ _ _ B _ _ {v z} hz => ?_⟩
    have he : v = z := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hz)
    refine ⟨S.displacement g v, ?_, by simp [he]⟩
    simpa only [pow_zero, one_smul] using graphConst E (S.displacement g v) 1
  | succ m ih =>
    obtain ⟨C₀,hC₀,hInd⟩ := ih
    obtain ⟨C₁,hC₁,hLinear⟩ := ordinary_linear_energy_graph S hh m
    refine ⟨C₀+C₁, by positivity, fun {g} hg hg₁ hω hω₁ B hB hw {v z} hz => ?_⟩
    let a := (pairAmp g (weightAmp (fun k => h * ‖k‖) g)).re
    let f := Complex.I • weightAmp (fun k => h * ‖k‖) g
    have hf : Amplitude f := amplitude_smul Complex.I hω
    obtain ⟨X,hX⟩ := ordinaryStone_exists S hf
    obtain ⟨T,U,_,_,hU,_,hT,hTU,_⟩ :=
      hLinear hf (hw m (Nat.lt_succ_self m)).1 hX
    have hz' : Graph (E.power ((m : ℝ) + 1)) v z := by
      simpa only [Nat.cast_succ] using hz
    obtain ⟨e,we,he,hwe,heN⟩ := weighted_free_step S hh m hz'
    obtain ⟨u,hu,_⟩ := powerMono hE
      (by linarith only [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 1) hz'
    have hv : v = graphInverse E 1 (graphInverse E m z) := by
      rw [← graphInverse_add hE]
      apply (graphInverse_iff hE (1 + m) _ _).mp
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using hz'
    let l := T (graphInverse E m z)
    have hl : Graph X.operator v l := by rw [hv]; exact hT _
    have hwl : Graph (E.power m) l (U z) :=
      (graphInverse_iff hE m _ _).mpr (hTU z)
    have hlN : ‖U z‖ ≤ C₁ * B * ‖z‖ := by
      apply (U.le_opNorm z).trans
      exact mul_le_mul_of_nonneg_right
        (hU.trans (mul_le_mul_of_nonneg_left (hw m (Nat.lt_succ_self m)).2 hC₁.le))
        (norm_nonneg _)
    have hy : Graph (E.power m) (e+l) (we+U z) :=
      graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hwe) (graphMem.mp hwl))
    have hyN : ‖we+U z‖ ≤ (2+C₁*B)*‖z‖ :=
      (norm_add_le _ _).trans ((add_le_add heN hlN).trans_eq (by ring))
    have hEx := moving_free_graph_displacement hh S hg hg₁ hω hω₁ hX hu he hl
    have hFirst : Graph (E.mult (fun x : ℝ => ((x-a : ℝ) : ℂ)))
        (S.displacement g v) (S.displacement g (e+l)) := by
      change Graph (E.mult freq) (S.displacement g v) (S.displacement g (e+l+a • v)) at hEx
      rw [show a • v = (a : ℂ) • v from rfl, map_add, map_smul] at hEx
      have hConst := graphConst E (S.displacement g v) (-(a : ℂ))
      have hEq : (fun x : ℝ => ((x-a : ℝ) : ℂ)) = freq + fun _ => -(a : ℂ) := by
        ext x
        simp [freq, sub_eq_add_neg]
      rw [hEq]
      simpa only [map_smul, ← Complex.coe_smul, Complex.ofReal_neg, neg_smul, add_neg_cancel_right]
        using graphAdd freqMeas measurable_const hEx hConst
    obtain ⟨q,hq,hqN⟩ := hInd hg hg₁ hω hω₁ B hB
      (fun j hj => hw j (hj.trans (Nat.lt_succ_self m))) hy
    have hMeas : Measurable (fun x : ℝ => ((x-a : ℝ) : ℂ)) := by fun_prop
    refine ⟨q, ?_, ?_⟩
    · have hp := (graphProduct hMeas (hMeas.pow_const m) hFirst).mp hq
      have heq : (fun x : ℝ => ((x-a : ℝ) : ℂ)^m) * (fun x : ℝ => ((x-a : ℝ) : ℂ)) =
          fun x : ℝ => ((x-a : ℝ) : ℂ)^(m+1) := by
        ext x
        simp only [Pi.mul_apply, pow_succ, mul_comm]
      rwa [heq] at hp
    · let K := 2+(C₀+C₁)*B
      have hK₀ : 2+C₀*B ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₁.le hB]
      have hK₁ : 2+C₁*B ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₀.le hB]
      calc
        ‖q‖ ≤ (2+C₀*B)^m * ‖we+U z‖ := hqN
        _ ≤ K^m * (K*‖z‖) := by
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hK₀ m)
            (hyN.trans (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _)))
            (norm_nonneg _) (by dsimp [K]; positivity)
        _ = K^(m+1)*‖z‖ := by rw [pow_succ, mul_assoc]

private theorem closing_scaled_multiplier (c : Constants) (S : Sectors H)
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : Measurable f) {v w : H.E}
    (hw : Graph ((S.fock c.hbar).energy.mult f) v w) :
    Graph ((S.fock c.hbar).energy.mult fun e => f (L*e))
      (S.scaling L v) (S.scaling L w) := by
  let E := (S.fock c.hbar).energy
  let B := (marginal E (measurable_const.mul measurable_id : Measurable fun e : ℝ => L*e)).spectral
  have hLaw (u : H.E) : E.law ((S.scaling L).symm u) = B.law u :=
    moving_free_energy_dilation_law c S hL u
  have hg := (transferGraph hLaw hf (S.scaling L v) (S.scaling L w)).mpr (by simpa using hw)
  exact (marginalGraph E _ hf _ _).mp hg

set_option maxHeartbeats 1000000 in
private theorem closing_centered_tail_symbol {L d a e : ℝ}
    (hL : 0 < L) (hd : 0 < d) (ha : a ≤ L*d/2) {k m : ℕ}
    (hkm : k ≤ m) (he : d < e) :
    ‖powerSymbol k e‖ ≤ (((2*(1+d⁻¹))^k * (2/d)^(m-k))/L^m) *
      ‖((L*e-a : ℝ) : ℂ)^m‖ := by
  let C := ((2*(1+d⁻¹))^k * (2/d)^(m-k))/L^m
  have he₀ := hd.trans he
  have hHalf : L*(e/2) ≤ L*e-a := by nlinarith [mul_le_mul_of_nonneg_left he.le hL.le]
  have hX : 0 < L*e-a := (by positivity : 0 < L*(e/2)).trans_le hHalf
  have h₁ : 1+e ≤ (2*(1+d⁻¹))*((L*e-a)/L) := by
    have h₀ : 1 ≤ d⁻¹*e := by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hd).mpr (by simpa using he.le)
    have h₂ : e/2 ≤ (L*e-a)/L := (le_div_iff₀ hL).mpr (by rwa [mul_comm])
    calc
      1+e ≤ (2*(1+d⁻¹))*(e/2) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h₂ : 1 ≤ (2/d)*((L*e-a)/L) := by
    have hd' : d/2 ≤ (L*e-a)/L := (le_div_iff₀ hL).mpr (by nlinarith)
    calc
      1 = (2/d)*(d/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)
  simp only [powerSymbol, Real.rpow_natCast, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1+e), abs_of_pos hX]
  calc
    (1+e)^k ≤ ((2*(1+d⁻¹))*((L*e-a)/L))^k *
        ((2/d)*((L*e-a)/L))^(m-k) := by
      have hg := pow_le_pow_left₀ (by positivity) h₁ k
      have hh := one_le_pow₀ (n := m-k) h₂
      simpa only [mul_one] using (mul_le_mul hg hh zero_le_one (by positivity))
    _ = C * (L*e-a)^m := by
      rw [mul_pow (2*(1+d⁻¹)) _ k, mul_pow (2/d) _ (m-k), mul_mul_mul_comm,
      ← pow_add, Nat.add_sub_of_le hkm, div_pow (L*e-a) L m]
      unfold C
      ring

set_option maxHeartbeats 600000 in
/-- A centered energy moment in comoving coordinates gives an inverse
power on the fixed laboratory upper interval, once its exact center
lies below half the floor. -/
theorem rareReturn_closing_tail_of_centered_power (c : Constants) (S : Sectors H)
    {L d a : ℝ} (hL : 0 < L) (hd : 0 < d) (ha : a ≤ L*d/2)
    {k m : ℕ} (hkm : k ≤ m) {v w : H.E}
    (hw : Graph ((S.fock c.hbar).energy.mult fun e : ℝ => ((e-a : ℝ) : ℂ)^m) v w) :
    let E := (S.fock c.hbar).energy
    E.graphBound k (E.P (Ioi d) (S.scaling L v))
      (((2*(1+d⁻¹))^k * (2/d)^(m-k))/L^m * ‖w‖) := by
  let E := (S.fock c.hbar).energy
  let P := E.P (Ioi d)
  let F (e : ℝ) : ℂ := ((L*e-a : ℝ) : ℂ)^m
  let C := ((2*(1+d⁻¹))^k * (2/d)^(m-k))/L^m
  have hC : 0 ≤ C := by unfold C; positivity
  have hF : Measurable F := by unfold F; fun_prop
  have hGraph : Graph (E.mult F) (S.scaling L v) (S.scaling L w) :=
    closing_scaled_multiplier c S hL (f := fun e : ℝ => ((e-a : ℝ) : ℂ)^m) (by fun_prop) hw
  have hProj : Graph (E.mult F) (P (S.scaling L v)) (P (S.scaling L w)) :=
    projectionGraph measurableSet_Ioi hF hGraph
  have hSupport : ∀ᵐ e ∂E.law (P (S.scaling L v)), e ∈ Ioi d := by
    rw [show P = E.P (Ioi d) from rfl, projLaw E measurableSet_Ioi]
    exact ae_restrict_mem measurableSet_Ioi
  have hDom : ∀ᵐ e ∂E.law (P (S.scaling L v)),
      ‖powerSymbol k e‖ ≤ C * ‖F e‖ :=
    hSupport.mono (fun e he => closing_centered_tail_symbol hL hd ha hkm he)
  obtain ⟨y,hy,hyN⟩ := graphOfDomination (S := E) (powerMeas k) hF hProj hC hDom
  have hContraction := boundedNorm E (indBB (measurableSet_Ioi (a := d))) zero_le_one
    (fun e => by by_cases he : e ∈ Ioi d <;> simp [ind, he])
  rw [boundedInd E measurableSet_Ioi] at hContraction
  have hNorm : ‖P (S.scaling L w)‖ ≤ ‖w‖ := by
    simpa only [P, one_mul, LinearIsometryEquiv.norm_map] using
      (E.P (Ioi d)).le_of_opNorm_le hContraction (S.scaling L w)
  exact ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_left hNorm hC)⟩

end QG.Scalar.Fields
