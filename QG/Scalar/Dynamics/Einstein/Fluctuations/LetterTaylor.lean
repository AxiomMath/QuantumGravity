import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTaylor

/-! Uniform Taylor bounds for each actual middle-band laboratory letter. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private midKickLabels mid_letter_cases mid_letter_price
  from QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

private theorem mid_letter_radius {m : ℕ} {v : x.H.E} {A C : ℝ}
    (hv : x.F.energy.graphBound m v A) (hAC : A ≤ C) :
    x.F.energy.graphBound m v C := by
  obtain ⟨z, hz, hzN⟩ := hv
  exact ⟨z, hz, hzN.trans hAC⟩

/-- One input order and one constant control all literal laboratory letters,
including both signs of every kick. -/
theorem mid_letter_taylor (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (s : TestsAtMarks) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      ∀ i ∈ s.flatMap (responseActualMarkLetters w L), ∀ {u y : x.H.E},
      Graph (x.F.energy.power k) (x.J.symm u) y →
      let T := fun b => responseLetterUnitary w b i u
      let G := fun v => x.F.energy.graphBound m (x.J.symm v)
      ∃ d : x.H.E, G (T 0) (C * ‖y‖) ∧ G d (C * L^(3/2 : ℝ) * ‖y‖) ∧
        ∀ b : ℝ, |b| * L ≤ 1 →
          G (T b) (C * L^ε * ‖y‖) ∧
          G (T b - T 0) (C * |b| * L^(3/2+ε) * ‖y‖) ∧
          G (T b - T 0 - b • d) (C * b^2 * L^(3+ε) * ‖y‖) := by
  obtain ⟨j, hj, A, hA, hZeroPrice⟩ := mid_letter_price w a S B hx hF h s m
  let k := max j (m+2)
  have hjk : j ≤ k := le_max_left _ _
  have hTaylorOrder : m+2 ≤ k := le_max_right _ _
  have hGeneratorOrder : m+1 ≤ k := (Nat.le_succ (m+1)).trans hTaylorOrder
  have hmk : m ≤ k := hj.trans hjk
  have hLower {p : ℕ} (hp : p ≤ k) {u y : x.H.E}
      (hy : Graph (x.F.energy.power k) (x.J.symm u) y) :
      x.F.energy.graphBound p (x.J.symm u) ‖y‖ :=
    powerMono (freeOrbit x.F c.quantum).positive (Nat.cast_le.mpr hp) hy
  let G := fun v : x.H.E => x.F.energy.graphBound m (x.J.symm v)
  let P (z : Label) (D : ℝ) : Prop :=
    ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power k) (x.J.symm u) y →
      let g := t • dilate L (amplitude c.hbar z)
      let T := fun b : ℝ => w.W (b • g) u
      ∃ d : x.H.E, G d (D * L^(3/2 : ℝ) * ‖y‖) ∧
        ∀ b : ℝ, |b| * L ≤ 1 →
          G (T b) (D * L^ε * ‖y‖) ∧
          G (T b - u) (D * |b| * L^(3/2+ε) * ‖y‖) ∧
          G (T b - u - b • d) (D * b^2 * L^(3+ε) * ‖y‖)
  have hMono (z : Label) : Monotone (P z) := by
    intro D E hDE hD L hL t ht u y hy g T
    obtain ⟨d, hd, hBound⟩ := hD hL t ht hy
    refine ⟨d, mid_letter_radius hd (by gcongr), fun b hb => ?_⟩
    obtain ⟨hProp, hInc, hRem⟩ := hBound b hb
    exact ⟨mid_letter_radius hProp (by gcongr), mid_letter_radius hInc (by gcongr),
      mid_letter_radius hRem (by gcongr)⟩
  have hLabel (z : Label) : ∃ D ≥ A, P z D := by
    obtain ⟨M, hM, hProp⟩ := mid_small_kick w a S B hx hF z m hε
    obtain ⟨N, hN, hGenerator⟩ := mid_kick_generator w a S B hx hF z m
    obtain ⟨Q, hQ, hTaylor⟩ := mid_kick_taylor w a S B hx hF z m hε
    let D := max A (max M (max N Q))
    have hMD : M ≤ D := (le_max_left M (max N Q)).trans (le_max_right _ _)
    have hND : N ≤ D := (le_max_left N Q).trans ((le_max_right M _).trans (le_max_right _ _))
    have hQD : Q ≤ D := (le_max_right N Q).trans ((le_max_right M _).trans (le_max_right _ _))
    refine ⟨D, le_max_left _ _, ?_⟩
    intro L hL t ht u y hy g T
    obtain ⟨y₀, hy₀, hy₀N⟩ := hLower hmk hy
    obtain ⟨y₁, hy₁, hy₁N⟩ := hLower hGeneratorOrder hy
    obtain ⟨y₂, hy₂, hy₂N⟩ := hLower hTaylorOrder hy
    obtain ⟨d, hd, hRest⟩ := hTaylor hL t ht hy₂
    obtain ⟨d', hd', v, hv, hvN⟩ := hGenerator hL t ht hy₁
    rw [graphUnique hd' hd] at hv
    refine ⟨Complex.I • d, ?_, fun b hb => ?_⟩
    · change x.F.energy.graphBound m (x.J.symm (Complex.I • d)) _
      rw [map_smul]
      refine ⟨Complex.I • v, graphMem.mpr ((x.F.energy.power m).graph.smul_mem _
        (graphMem.mp hv)), ?_⟩
      rw [norm_smul, Complex.norm_I, one_mul]
      exact hvN.trans (by gcongr)
    · have hSmall : |b*t| ≤ 1 := by rwa [abs_mul, ht]
      have hTb : G (T b) (M * L^ε * ‖y₀‖) := by
        simpa only [G, T, g, smul_smul] using hProp hL (b*t) hSmall hy₀
      obtain ⟨hInc, hRem⟩ := hRest b hb
      exact ⟨mid_letter_radius hTb (by gcongr), mid_letter_radius hInc (by gcongr),
        mid_letter_radius hRem (by gcongr)⟩
  obtain ⟨C, hC, hKicks⟩ := response_list_uniform (midKickLabels s) P A hMono
    (fun z _ => hLabel z)
  refine ⟨k, hmk, C, hA.trans hC, ?_⟩
  intro L hL i hi u y hy T _
  have hC₀ : 0 ≤ C := zero_le_one.trans (hA.trans hC)
  obtain ⟨y₀, hy₀, hy₀N⟩ := hLower hjk hy
  have hT₀ : G (T 0) (C * ‖y‖) :=
    mid_letter_radius (hZeroPrice hL i hi hy₀) (by gcongr)
  cases i with
  | inl U =>
    have hZero {D : ℝ} (hD : 0 ≤ D) : G 0 D := by
      change x.F.energy.graphBound m (x.J.symm 0) D
      simp only [map_zero]
      exact ⟨0, graphMem.mpr (x.F.energy.power m).graph.zero_mem,
        by simpa only [norm_zero] using hD⟩
    have hOne : 1 ≤ L^ε := Real.one_le_rpow hL hε.le
    refine ⟨0, hT₀, hZero (by positivity), fun b _ => ⟨?_, ?_, ?_⟩⟩
    · change G (T 0) _
      apply mid_letter_radius hT₀
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOne hC₀) (norm_nonneg y)
    · change G (U u - U u) _
      rw [sub_self]
      exact hZero (by positivity)
    · change G (U u - U u - b • (0 : x.H.E)) _
      rw [sub_self, smul_zero, sub_zero]
      exact hZero (by positivity)
  | inr g =>
    rcases mid_letter_cases w L s _ hi with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨z, hz, t, ht, he⟩
    · cases he
    · cases he
    have htL : |t| = L := ht.trans (abs_of_nonneg (zero_le_one.trans hL))
    cases he
    have hg : Amplitude (t • dilate L (amplitude c.hbar z)) :=
      line_valid (dilate_valid (zero_lt_one.trans_le hL) (amplitude_valid c.quantum z)) t
    have hTZero : T 0 = u := by
      change w.W ((0 : ℝ) • (t • dilate L (amplitude c.hbar z))) u = u
      rw [fieldLine_zero w hg]
    obtain ⟨d, hd, hBound⟩ := hKicks z hz hL t htL hy
    refine ⟨d, hT₀, hd, fun b hb => ?_⟩
    rw [hTZero]
    exact hBound b hb

end QG.Scalar.Fields
