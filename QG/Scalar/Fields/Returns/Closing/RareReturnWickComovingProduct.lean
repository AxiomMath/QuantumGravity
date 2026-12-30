import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving

/-! The signed free-wait quadratic product in the ordinary comoving graph. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private shift_support normAmp_flight normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option maxHeartbeats 1000000 in
/-- A common logarithmic graph budget gives the half-energy Taylor remainder
of the actual undilated pair of quadratic shear factors. The opposite kick
signs and the Stone time normalization are included in the fixed labels. -/
theorem rareReturn_comoving_quadratic_product_taylor {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ {L : ℝ}, 0 < L → ∀ (T τ : ℝ) (B : WhiteBasis),
        let hlog := rareReturn_annularLog δ L
        let r := δ / (2*hlog)
        let R := 2*(1+M)*hlog
        let D := ∑ m ∈ Finset.range 4, C m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
          Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / Real.sqrt (r^3) * (2 * |τ| * normAmp f)
        let g := (L * τ) • dilate L f
        let q := freeFlight (L*T) ((L * (-τ)) • dilate L f)
        let P := (A.form (shift g)).quadraticPart
        let Q := (A.form (shift q)).quadraticPart
        let F := S.fock c.hbar
        let w b := (S.scaling L).symm (Q.action S B b (F.free (L*T) (P.action S B b S.vac)))
        ∃ v, HasDerivAt w v 0 ∧ ∀ b, F.energy.graphBound (1/2) (w b - (w 0 + (b : ℂ) • v))
          (2 * D^2 * Real.exp (2 * D * |b|) * b^2) := by
  obtain ⟨δ, M, hδ, hδM, hfz⟩ := hf.2.2
  have hM : 0 ≤ M := (hδ.trans hδM).le
  obtain ⟨C, hC, hW⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  refine ⟨δ, M, hδ, hM, C, hC, ?_⟩
  intro L hL T τ B
  let hlog := rareReturn_annularLog δ L
  let r := δ / (2*hlog)
  let R := 2*(1+M)*hlog
  have hlogPos : 0 < hlog := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let cost (m : ℕ) := C m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / Real.sqrt (r^3)
  let D := ∑ m ∈ Finset.range 4, cost m * (2 * |τ| * normAmp f)
  let g := (L * τ) • dilate L f
  let q := freeFlight (L*T) ((L * (-τ)) • dilate L f)
  let F := S.fock c.hbar
  let P := (A.form (shift g)).quadraticPart
  let Q := (A.form (shift q)).quadraticPart
  let P' := P.pullback (dilationFrame hL)
  let Q' := Q.pullback (dilationFrame hL)
  have hs (σ t : ℝ) :
      ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) →
        frameRep (shift (freeFlight t ((L*σ) • dilate L f))) k = 0 := by
    have hf' : Amplitude (freeFlight t ((L*σ) • dilate L f)) :=
      freeFlight_valid t (line_valid (dilate_valid hL hf.1) _)
    apply shift_support hf'
    intro k hk
    have hz : f (L • k) = 0 := by
      apply hfz
      rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le]
      intro ha
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using ha.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using ha.2)⟩
    funext i
    simp [freeFlight, dilate, hz]
  have h0 : freeFlight 0 g = g := by
    funext k i
    simp [freeFlight]
  have hg := hs τ 0
  change (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift (freeFlight 0 g)) k = 0) at hg
  rw [h0] at hg
  have hq := hs (-τ) (L*T)
  have norm_shift (σ t : ℝ) : ‖shift (freeFlight t ((L*σ) • dilate L f))‖ ≤
      L * (2 * |σ| * normAmp f) := by
    have h := shift_bound (freeFlight_valid t (line_valid (dilate_valid hL hf.1) (L*σ)))
    rw [normAmp_flight, normAmp_strength hL hf.1, abs_mul, abs_of_pos hL] at h
    exact h.trans_eq (by ring)
  have ng := norm_shift τ 0
  change ‖shift (freeFlight 0 g)‖ ≤ L * (2 * |τ| * normAmp f) at ng
  rw [h0] at ng
  have nq : ‖shift q‖ ≤ L * (2 * |τ| * normAmp f) := by
    simpa only [q, abs_neg] using norm_shift (-τ) (L*T)
  let K₁ (m : ℕ) := cost m / L * ‖shift g‖
  let K₂ (m : ℕ) := cost m / L * ‖shift q‖
  have hP : P'.GraphControl S B F.energy K₁ := by
    convert hW hL (shift g) B hg using 2
    dsimp only [K₁, cost, hlog, r, R]
    ring
  have hQ : Q'.GraphControl S B F.energy K₂ := by
    convert hW hL (shift q) B hq using 2
    dsimp only [K₂, cost, hlog, r, R]
    ring
  have hc (m : ℕ) : 0 ≤ cost m := by dsimp only [cost]; positivity [hC m]
  have hLabelNorm : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hTerm (m : ℕ) : 0 ≤ cost m * (2 * |τ| * normAmp f) :=
    mul_nonneg (hc m) (mul_nonneg (by positivity) hLabelNorm)
  have hd : 0 ≤ D := Finset.sum_nonneg (fun m _ => hTerm m)
  have hBound (m : ℕ) (hm : m ≤ 3) {x : ℝ} (hx : x ≤ L * (2 * |τ| * normAmp f)) :
      cost m / L * x ≤ D := by
    calc
      _ ≤ cost m / L * (L * (2 * |τ| * normAmp f)) :=
        mul_le_mul_of_nonneg_left hx (div_nonneg (hc m) hL.le)
      _ = cost m * (2 * |τ| * normAmp f) := by field_simp
      _ ≤ D := Finset.single_le_sum (f := fun j => cost j * (2 * |τ| * normAmp f))
        (fun j _ => hTerm j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  obtain ⟨v, hv, htaylor⟩ := rareReturn_quadratic_product_taylor S B P' Q' K₁ K₂ c.quantum T
    hP hQ D hd (fun m hm => hBound m hm ng) (fun m hm => hBound m hm nq)
  have hCov (b : ℝ) : (S.scaling L).symm (Q.action S B b (F.free (L*T) (P.action S B b S.vac))) =
      Q'.action S B b (F.free T (P'.action S B b S.vac)) := by
    have hP' := WickForm.action_dilation S B hL P' P (fun _ _ => rfl) (fun _ => rfl) rfl b S.vac
    rw [S.scaling_vac hL] at hP'
    rw [← hP', S.free_scaling c.quantum hL, Q.action_pullback_dilation S B hL]
  let w (b : ℝ) := (S.scaling L).symm (Q.action S B b (F.free (L*T) (P.action S B b S.vac)))
  have hw : w = fun b => Q'.action S B b (F.free T (P'.action S B b S.vac)) := funext hCov
  change ∃ v, HasDerivAt w v 0 ∧ ∀ b, F.energy.graphBound (1/2) (w b - (w 0 + (b : ℂ) • v)) _
  rw [hw]
  refine ⟨v, hv, fun b => ?_⟩
  simpa only [S.vac_norm, mul_one] using htaylor b

end QG.Scalar.Fields
