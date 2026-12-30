import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCarry
import QG.Scalar.Fields.Probes.Moments.ResponseClockScale

/-! Read homogeneous laboratory prices before the exact inverse carry. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private response_clock_graph_sum from QG.Scalar.Fields.Probes.Moments.ResponseClockScale
open private reached_scaled_lab_graph from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

variable {c : Constants} {x : Realized c}

/-- A laboratory price with one scale factor for each homogeneous
energy power reads into a single shifted graph in comoving units. -/
theorem rareReturn_closing_scaled_graph_of_homogeneous (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : ℕ) {L H₀ : ℝ} (hL : 0 < L) {u : x.H.E}
    (hMom : ∀ i ≤ j, ∃ y, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) u y ∧
      ‖y‖ ≤ H₀/L^i) :
    (S.fock (L*c.hbar)).energy.graphBound j u (2^j*H₀) := by
  let E := (S.fock c.hbar).energy
  let s := Finset.range (j+1)
  let g (i : ℕ) (e : ℝ) : ℂ := (((j.choose i : ℝ)*L^i : ℝ) : ℂ) • ((e^i : ℝ) : ℂ)
  have h (i : ℕ) (hi : i ∈ s) :
      Measurable (g i) ∧ ∃ y, Graph (E.mult (g i)) u y ∧ ‖y‖ ≤ (j.choose i : ℝ)*H₀ := by
    obtain ⟨y, hy, hyN⟩ := hMom i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hy' : Graph (E.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) u y := by
      rw [hF] at hy
      exact hy
    let b : ℝ := (j.choose i : ℝ)*L^i
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hm : Measurable (fun e : ℝ => ((e^i : ℝ) : ℂ)) := by fun_prop
    refine ⟨hm.const_smul (b : ℂ), (b : ℂ) • y, graphSmul hm hy' (b : ℂ), ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left hyN hb).trans_eq (by
      dsimp only [b]
      field_simp)
  obtain ⟨z, hz, hzN⟩ := response_clock_graph_sum E u s g (fun i => (j.choose i : ℝ)*H₀) h
  have hSymbol : (∑ i ∈ s, g i) = fun e : ℝ => powerSymbol (j : ℝ) (L*e) := by
    funext e
    simp only [Finset.sum_apply, g, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      powerSymbol, Real.rpow_natCast, add_comm (1 : ℝ)]
    congr 1
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow, mul_one, mul_pow]
    ring
  rw [hSymbol] at hz
  have hSum : (∑ i ∈ s, (j.choose i : ℝ)) = (2 : ℝ)^j := by
    simpa only [s, one_pow, one_mul, one_add_one_eq_two] using (add_pow (1 : ℝ) 1 j).symm
  rw [← Finset.sum_mul, hSum] at hzN
  exact ⟨z, (reached_scaled_lab_graph S L j u z).mpr hz, hzN⟩

/-- A conditional applied radial budget. The remaining estimates are
laboratory homogeneous norms of the exact lower commutator column.
The inverse carry uses the same displacement as the closing consumer. -/
theorem rareReturn_closing_radial_lower_after_carry {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) (hB : 0 < c.mass * R.M.B) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {m j : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hInv : ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      let U := x.J.trans x.energyMap
      Graph ((S.fock (L*c.hbar)).energy.power j) v z →
        (S.fock (L*c.hbar)).energy.graphBound m (U.symm v) (K*‖z‖))
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {α : Amp}, Amplitude α →
      (∀ᵐ a ∂volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → α a = 0) →
      ∀ (a : ℝ) {budget : ℝ}, 0 ≤ budget → ∀ {v : x.H.E},
        let E := x.F.energy
        let B := c.mass * R.M.B
        let Y := R.low.apply
        let T := coarseFreeEnergy x (B/32)
        let y := T v
        let k := Y.symm (T (Y v)) - y
        let Hₚ : Spectrum x.H := (Witness.carriedPVM f.radial.symm E).spectral
        let D := (x.F.scaling L).symm
        let U := x.J.trans x.energyMap
        let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (dilate L α))).trans D)
        E.P (Iio B) v = v →
        (∀ i ≤ j, ∃ z, Graph (E.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (f.radial k) z ∧
          ‖z‖ ≤ (budget / (1+(normAmp α)^2)^m)/L^i) →
        Graph E.operator v y ∧ Graph Hₚ.operator v (y+k) ∧
          E.graphBound m (Q (D (x.F.free a (f.radial k)))) (C*budget) := by
  obtain ⟨D₀, hD₀, hCarry⟩ := rareReturn_closing_clock_inverse_carry_scaled S hF hInv hδ hM
  let W := (1+M)^m * (1+δ^(-3/4 : ℝ))
  let C₀ := 3 + D₀*(c.hbar*M*W) + c.hbar*M
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity [c.quantum.le]
  refine ⟨C₀^m*K*2^j, by positivity, ?_⟩
  intro L hL α hα hBand a budget hbudget v E B Y T y k Hₚ D U Q hv hMom
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨z, hz, hzN⟩ := rareReturn_closing_scaled_graph_of_homogeneous S hF j hL₀ hMom
  obtain ⟨z', hz', hz'N⟩ := hCarry hL hα hBand a hz
  obtain ⟨hy, hk, _⟩ := rareReturn_closing_radial_lower_column R hB hv
  refine ⟨hy, hk, z', hz', ?_⟩
  let n := normAmp α
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hh : 0 ≤ c.hbar * M := mul_nonneg c.quantum.le hM
  have h₁ : n ≤ 1+n^2 := by nlinarith [sq_nonneg (n-1/2)]
  have hBound : 3 + D₀*(c.hbar*M*W*n) + c.hbar*M*n^2 ≤ C₀*(1+n^2) := by
    have h₀ : 1 ≤ 1+n^2 := le_add_of_nonneg_right (sq_nonneg _)
    have hs : n^2 ≤ 1+n^2 := by linarith
    have hb := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ D₀*(c.hbar*M*W))))
      (mul_le_mul_of_nonneg_left hs hh)
    calc
      _ = 3*1 + (D₀*(c.hbar*M*W))*n + (c.hbar*M)*n^2 := by ring
      _ ≤ _ := hb
      _ = _ := by dsimp only [C₀]; ring
  have hp := pow_le_pow_left₀
    (show 0 ≤ 3 + D₀*(c.hbar*M*W*n) + c.hbar*M*n^2 by positivity) hBound m
  rw [mul_pow] at hp
  have hWeight : 0 < (1+n^2)^m := by positivity
  change ‖z'‖ ≤ _ at hz'N
  change ‖z‖ ≤ 2^j*(budget/(1+n^2)^m) at hzN
  calc
    _ ≤ (3 + D₀*(c.hbar*M*W*n) + c.hbar*M*n^2)^m * K * ‖z‖ := hz'N
    _ ≤ (C₀^m*(1+n^2)^m)*K*(2^j*(budget/(1+n^2)^m)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hp hK) hzN (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

end QG.Scalar.Fields
