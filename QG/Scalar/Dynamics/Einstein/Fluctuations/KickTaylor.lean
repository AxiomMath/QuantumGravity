import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDerivatives
import QG.Scalar.Dynamics.Einstein.Fluctuations.SmallPhysical

/-! Signed kick Taylor bounds on the original physical cut energy graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

private theorem mid_cut_segment_bound (m : ℕ) (b M : ℝ) (f v : ℝ → x.H.E)
    (hDer : ∀ s, HasDerivAt f (b • (Complex.I • v s)) s)
    (hGraph : ∀ s ∈ Set.Icc (0 : ℝ) 1, x.F.energy.graphBound m (x.J.symm (v s)) M) :
    x.F.energy.graphBound m (x.J.symm (f 1 - f 0)) (|b| * M) := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  apply graphBound_of_displacementPowerCuts E hE (Nat.cast_nonneg m)
  intro n _
  let D := displacementPowerCut E m n
  let T := D.comp (unitaryOp x.J.symm)
  let F (s : ℝ) := T (f s)
  let dF (s : ℝ) := T (b • (Complex.I • v s))
  have hF (s : ℝ) : HasDerivAt F (dF s) s := Cutoffs.fixedDerivative T (hDer s)
  have hNorm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖dF s‖ ≤ |b| * M := by
    obtain ⟨z, hz, hzN⟩ := hGraph s hs
    change ‖T (b • (Complex.I • v s))‖ ≤ _
    rw [map_real_smul T T.continuous, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((displacementPowerCut_norm_le E hE (Nat.cast_nonneg m) n hz).trans hzN) (abs_nonneg _)
  have hBound := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := dF)
    (fun s _ => (hF s).hasDerivWithinAt) (fun s hs => hNorm s ⟨hs.1, hs.2.le⟩)
  change ‖D (x.J.symm (f 1)) - D (x.J.symm (f 0))‖ ≤ _ at hBound
  simpa only [← map_sub] using hBound

private theorem mid_unit_interval_product {b L s : ℝ} (hL : 0 ≤ L)
    (hb : |b| * L ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |b*s| * L ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hs.2) hL).trans hb

private theorem mid_kick_increment_of_generator (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {u d y : x.H.E},
      let g := t • dilate L (amplitude c.hbar z)
      Graph (w.Φ g).operator u d → Graph (x.F.energy.power m) (x.J.symm d) y →
      ∀ b : ℝ, |b| * L ≤ 1 →
      x.F.energy.graphBound m (x.J.symm (w.W (b • g) u - u)) (C * |b| * L^ε * ‖y‖) := by
  obtain ⟨C, hC, hKick⟩ := mid_small_kick w a S B hx hF z m hε
  refine ⟨C, hC, ?_⟩
  intro L hL t ht u d y g hd hy b hb
  have hL₀ := zero_lt_one.trans_le hL
  have hg : Amplitude g := line_valid (dilate_valid hL₀ (amplitude_valid c.quantum z)) t
  let U (s : ℝ) := w.W ((b*s) • g)
  have hDer (s : ℝ) : HasDerivAt (fun r => U r u) (b • (Complex.I • U s d)) s :=
    (stoneAlong (w.physical g hg) hd (b*s)).2.scomp s
      (by simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul b)
  have hGraph (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      x.F.energy.graphBound m (x.J.symm (U s d)) (C * L^ε * ‖y‖) := by
    have hSmall := mid_unit_interval_product hL₀.le hb hs
    have hs' : |(b*s)*t| ≤ 1 := by rwa [abs_mul, ht]
    simpa only [U, g, smul_smul] using hKick hL ((b*s)*t) hs' hy
  have h := mid_cut_segment_bound m b (C * L^ε * ‖y‖) (fun s => U s u)
    (fun s => U s d) hDer hGraph
  have hZero : w.W ((0 : ℝ) • g) u = u := by rw [fieldLine_zero w hg]
  dsimp only [U] at h
  rw [mul_one, mul_zero, hZero, show |b| * (C*L^ε*‖y‖) = C * |b| * L^ε * ‖y‖ by ring] at h
  exact h

/-- A signed kick on the order `m+2` input graph has a linear increment
and a quadratic Taylor remainder on the original order `m` cut graph. -/
theorem mid_kick_taylor (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power ((m+2 : ℕ) : ℝ)) (x.J.symm u) y →
      let g := t • dilate L (amplitude c.hbar z)
      ∃ d, Graph (w.Φ g).operator u d ∧ ∀ b : ℝ, |b| * L ≤ 1 →
        x.F.energy.graphBound m (x.J.symm (w.W (b • g) u - u))
          (C * |b| * L^(3/2+ε) * ‖y‖) ∧
        x.F.energy.graphBound m (x.J.symm (w.W (b • g) u - u - b • (Complex.I • d)))
          (C * b^2 * L^(3+ε) * ‖y‖) := by
  obtain ⟨A, hA, hIncrement⟩ := mid_kick_increment_of_generator w a S B hx hF z m hε
  obtain ⟨D, hD, hGen⟩ := mid_kick_generator w a S B hx hF z (m+1)
  obtain ⟨P, hP, hSecond⟩ := mid_kick_generator w a S B hx hF z m
  let C := A*D + A*P*D
  have hAD : A*D ≤ C := le_add_of_nonneg_right (by positivity)
  have hAPD : A*P*D ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro L hL t ht u y hy g
  have hL₀ := zero_lt_one.trans_le hL
  have hg : Amplitude g := line_valid (dilate_valid hL₀ (amplitude_valid c.quantum z)) t
  obtain ⟨d, hd, v, hv, hvN⟩ := hGen hL t ht hy
  obtain ⟨d', hd', v', hv', hvN'⟩ := hSecond hL t ht hv
  have hOrder : (m : ℝ) ≤ ((m+1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ m)
  obtain ⟨v₀, hv₀, hv₀N⟩ := powerMono (freeOrbit x.F c.quantum).positive hOrder hv
  refine ⟨d, hd, fun b hb => ⟨?_, ?_⟩⟩
  · obtain ⟨p, hp, hpN⟩ := hIncrement hL t ht hd hv₀ b hb
    refine ⟨p, hp, hpN.trans ?_⟩
    have hPow : L^ε * L^(3/2 : ℝ) = L^(3/2+ε) := by rw [← Real.rpow_add hL₀, add_comm ε]
    calc
      _ ≤ A * |b| * L^ε * (D * L^(3/2 : ℝ) * ‖y‖) :=
        mul_le_mul_of_nonneg_left (hv₀N.trans hvN) (by positivity)
      _ = A*D * |b| * L^(3/2+ε) * ‖y‖ := by rw [← hPow]; ring
      _ ≤ _ := by gcongr
  · let U (s : ℝ) := w.W ((b*s) • g)
    let F (s : ℝ) := U s u - (b*s) • (Complex.I • d)
    let V (s : ℝ) := U s d - d
    have hDer (s : ℝ) : HasDerivAt F (b • (Complex.I • V s)) s := by
      have hTime : HasDerivAt (fun r : ℝ => b*r) b s :=
        by simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul b
      have hW : HasDerivAt (fun r => U r u) (b • (Complex.I • U s d)) s :=
        (stoneAlong (w.physical g hg) hd (b*s)).2.scomp s hTime
      change HasDerivAt F (b • (Complex.I • (U s d - d))) s
      rw [smul_sub, smul_sub]
      exact hW.sub (hTime.smul_const (Complex.I • d))
    have hGraph (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        x.F.energy.graphBound m (x.J.symm (V s)) (A * |b| * L^ε * ‖v'‖) := by
      obtain ⟨p, hp, hpN⟩ := hIncrement hL t ht hd' hv' (b*s)
        (mid_unit_interval_product hL₀.le hb hs)
      have hs' : |b*s| ≤ |b| := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hs.2
      exact ⟨p, hp, hpN.trans (by gcongr)⟩
    obtain ⟨p, hp, hpN⟩ := mid_cut_segment_bound m b (A * |b| * L^ε * ‖v'‖) F V hDer hGraph
    have hZero : w.W (0 : Amp) u = u := by
      have h : w.W ((0 : ℝ) • g) u = u := by rw [fieldLine_zero w hg]
      simpa only [zero_smul] using h
    have hFSub : F 1 - F 0 = w.W (b • g) u - u - b • (Complex.I • d) := by
      simp only [F, U, mul_zero, mul_one, hZero, zero_smul, sub_zero]
      abel
    rw [hFSub] at hp
    refine ⟨p, hp, hpN.trans ?_⟩
    have hNorm : ‖v'‖ ≤ P*L^(3/2 : ℝ) * (D*L^(3/2 : ℝ)*‖y‖) :=
      hvN'.trans (mul_le_mul_of_nonneg_left hvN (by positivity))
    have hPow : L^ε * L^(3/2 : ℝ) * L^(3/2 : ℝ) = L^(3+ε) := by
      rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀, show ε+3/2+3/2 = 3+ε by ring]
    calc
      _ ≤ |b| * (A * |b| * L^ε * (P*L^(3/2 : ℝ) * (D*L^(3/2 : ℝ)*‖y‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm (by positivity)) (abs_nonneg _)
      _ = A*P*D * b^2 * L^(3+ε) * ‖y‖ := by rw [← sq_abs b, ← hPow]; ring
      _ ≤ _ := by gcongr

end QG.Scalar.Fields
