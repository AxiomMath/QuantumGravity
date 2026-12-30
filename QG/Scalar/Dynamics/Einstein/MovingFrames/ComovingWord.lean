import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingLetter

/-! Propagation of comoving Taylor bounds through actual laboratory words. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

/-- A first-order expansion with a common budget on the normalized free-energy graphs. -/
def ComovingJet {c : Constants} (x : Realized c) (L R : ℝ) (m : ℕ) (M : ℝ)
    (v : ℝ → x.H.E) : Prop :=
  let N := L * Real.sqrt R
  ComovingGraph x L R m M (v 0) ∧ ∃ d, ComovingGraph x L R m (M*N) d ∧
    ∀ b : ℝ, |b| * L ≤ 1 → ComovingGraph x L R m (M*b^2*N^2) (v b - v 0 - b • d)

namespace ComovingJet

variable {L R M M' : ℝ} {m k : ℕ} {v : ℝ → x.H.E}

theorem lower (hv : ComovingJet x L R k M v) (h : m ≤ k) : ComovingJet x L R m M v := by
  obtain ⟨h₀, d, hd, hRem⟩ := hv
  exact ⟨h₀.lower h, d, hd.lower h, fun b hb => (hRem b hb).lower h⟩

theorem enlarge (hv : ComovingJet x L R m M v) (hR : 1 ≤ R) (hL : 0 ≤ L) (h : M ≤ M') :
    ComovingJet x L R m M' v := by
  obtain ⟨h₀, d, hd, hRem⟩ := hv
  exact ⟨h₀.enlarge hR h, d, hd.enlarge hR (by gcongr),
    fun b hb => (hRem b hb).enlarge hR (by gcongr)⟩

end ComovingJet

private theorem response_comoving_push_letter (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hw : ComovingWaits x) (s : TestsAtMarks) (m : ℕ) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ i ∈ s.flatMap (responseActualMarkLetters w L),
      ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → ∀ {v : ℝ → x.H.E}, ComovingJet x L R k M v →
        ComovingJet x L R m (C*M) (fun b => responseLetterUnitary w b i (v b)) := by
  obtain ⟨k, hk, C, hC, hLetter⟩ := response_comoving_letter w a S B hx hF hw s m
  refine ⟨k, hk, 3*C, by linarith, ?_⟩
  filter_upwards [hLetter] with L hAt
  intro i hi R M hR hRL v hv
  obtain ⟨hv₀, d, hd, hRem⟩ := hv
  have hM := hv₀.1
  have hC₀ := zero_le_one.trans hC
  let N := L * Real.sqrt R
  have hN : 0 ≤ N := mul_nonneg (zero_le_one.trans (hR.trans hRL)) (Real.sqrt_nonneg _)
  let U (b : ℝ) := responseLetterUnitary w b i
  obtain ⟨e, he₀, he₁, he⟩ := hAt i hi hR hRL hv₀
  obtain ⟨_, hd₀, _, hD⟩ := hAt i hi hR hRL hd
  refine ⟨he₀.enlarge hR (mul_le_mul_of_nonneg_right (by linarith) hM),
    e + U 0 d, (he₁.add hd₀).enlarge hR ?_, ?_⟩
  · calc
      C * N * M + C * (M * N) = (2*C) * M * N := by ring
      _ ≤ (3*C) * M * N := by gcongr; linarith only [hC₀]
  · intro b hb
    let r := v b - v 0 - b • d
    obtain ⟨_, _, _, hr⟩ := hAt i hi hR hRL (hRem b hb)
    have hAlg : U b (v b) - U 0 (v 0) - b • (e + U 0 d) =
        (U b (v 0) - U 0 (v 0) - b • e) + b • (U b d - U 0 d) + U b r := by
      dsimp only [r]
      rw [map_sub, map_sub, map_real_smul (U b) (U b).continuous, smul_add, smul_sub]
      abel
    change ComovingGraph x L R m ((3*C*M) * b^2 * N^2)
      (U b (v b) - U 0 (v 0) - b • (e + U 0 d))
    rw [hAlg]
    have hScaled := ((hD b hb).2.1).smul (b : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.coe_smul] at hScaled
    refine ((((he b hb).2.2).add hScaled).add (hr b hb).1).enlarge hR ?_
    exact le_of_eq (by rw [← sq_abs b]; ring)

/-- A common pair of graph order and budget works for every word up to the
specified length whose letters occur in the actual experiments. -/
theorem response_comoving_word (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hw : ComovingWaits x) (s : TestsAtMarks) (n m : ℕ) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ r : List (ResponseLetter x), r.length ≤ n →
      (∀ i ∈ r, i ∈ s.flatMap (responseActualMarkLetters w L)) →
      ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → ∀ {v : ℝ → x.H.E}, ComovingJet x L R k M v →
        ComovingJet x L R m (C*M) (fun b => responseWordUnitary w b r (v b)) := by
  induction n generalizing m with
  | zero =>
    refine ⟨m, le_rfl, 1, le_rfl, Eventually.of_forall fun L r hr _ R M _ _ v hv => ?_⟩
    have hnil : r = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    subst r
    simpa only [one_mul, responseWordUnitary, LinearIsometryEquiv.coe_refl, id_eq] using hv
  | succ n ih =>
    obtain ⟨j, hj, D, hD, hLetter⟩ := response_comoving_push_letter w a S B hx hF hw s m
    obtain ⟨k, hk, C, hC, hWord⟩ := ih j
    have hDC := one_le_mul_of_one_le_of_one_le hD hC
    refine ⟨k, hj.trans hk, D*C, hDC, ?_⟩
    filter_upwards [hLetter, hWord] with L hLetterL hWordL
    intro r hr hi R M hR hRL v hv
    cases r with
    | nil =>
      have hM := hv.1.1
      have hBound := (hv.lower (hj.trans hk)).enlarge hR (zero_le_one.trans (hR.trans hRL))
        (le_mul_of_one_le_left hM hDC)
      simpa only [responseWordUnitary, LinearIsometryEquiv.coe_refl, id_eq] using hBound
    | cons i r =>
      have hRest := hWordL r (Nat.le_of_succ_le_succ hr)
        (fun b hb => hi b (List.mem_cons_of_mem i hb)) hR hRL hv
      have hNext := hLetterL i (hi i List.mem_cons_self) hR hRL hRest
      simpa only [responseWordUnitary, LinearIsometryEquiv.trans_apply, mul_assoc] using hNext

/-- The fixed marked probe minus identity acts on all three coefficients
of a comoving expansion with the same factor `sqrt R / L`. -/
theorem response_comoving_probe_jet (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → ∀ {v : ℝ → x.H.E}, ComovingJet x L R (m+1) M v →
      let U := w.W (responseProbe L (amplitude c.hbar z))
      ComovingJet x L R m (C * (Real.sqrt R / L) * M) (fun b => U (v b) - v b) := by
  obtain ⟨C, hC, hIncrement⟩ := response_comoving_probe_difference w hx hF z m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hIncrement] with L hAt
  intro R M hR hRL v hv U
  obtain ⟨hv₀, d, hd, hRem⟩ := hv
  refine ⟨hAt hR hRL hv₀, U d - d, ?_, ?_⟩
  · simpa only [mul_assoc] using hAt hR hRL hd
  · intro b hb
    have hEq : U (v b) - v b - (U (v 0) - v 0) - b • (U d - d) =
        U (v b - v 0 - b • d) - (v b - v 0 - b • d) := by
      rw [map_sub, map_sub, map_real_smul U U.continuous, smul_sub]
      abel
    change ComovingGraph x L R m _
      (U (v b) - v b - (U (v 0) - v 0) - b • (U d - d))
    rw [hEq]
    simpa only [mul_assoc] using hAt hR hRL (hRem b hb)

end QG.Scalar.Fields
