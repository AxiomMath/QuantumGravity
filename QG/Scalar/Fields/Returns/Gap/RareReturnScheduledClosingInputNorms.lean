import QG.Scalar.Fields.Returns.Closing.RareReturnMatchedClosingInputs
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

/-! Scheduled norms of the original scalar and shear inputs. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private shift_support normAmp_flight normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private lp_norm_sq_integral from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private component_sqrt_le from QG.Boson.PlaneSquare

/-- The scalar Lebesgue coordinate of the unamplified laboratory input
costs at most the original incident amplitude norm. -/
theorem rareReturn_scheduledClosing_scalar_norm {f : Amp} (hf : Amplitude f)
    {L : ℝ} (hL : 0 < L) :
    ‖((dilate_valid hL hf).1 sc).toLp (dilate L f · sc)‖ ≤ normAmp f := by
  let g := dilate L f
  let F := ((dilate_valid hL hf).1 sc).toLp (g · sc)
  have he : F =ᵐ[volume] (g · sc) := MemLp.coeFn_toLp _
  have hSquare : ‖F‖^2 = ∫ k, ‖g k sc‖^2 :=
    (lp_norm_sq_integral F).trans (integral_congr_ae (he.mono fun _ h => congrArg (fun x : ℂ => ‖x‖^2) h))
  calc
    ‖F‖ = Real.sqrt (∫ k, ‖g k sc‖^2) := by rw [← hSquare, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ normAmp g := component_sqrt_le sc (dilate_valid hL hf)
    _ = normAmp f := by simp only [g, normAmp, dilate_pair hL]

/-- The return input preserves the original incident amplitude norm. -/
theorem rareReturn_scheduledClosing_signed_norm {f : Amp} (hf : Amplitude f) (T : ℝ) :
    normAmp (-freeFlight T f) = normAmp f := by
  rw [← ampLp_norm (amplitude_neg (freeFlight_valid T hf)), ampLp_neg (freeFlight_valid T hf),
    norm_neg, ampLp_norm (freeFlight_valid T hf), normAmp_flight]

/-- At the original amplified strength, the actual normalized quadratic
vacuum column is bounded by one subpower function, uniformly over a fixed
annulus and a bounded incident norm. -/
theorem rareReturn_scheduledClosing_shear_norm {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {r R N : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hN : 0 ≤ N) :
    ∃ P : ℝ → ℝ, subpower atTop id P 0 ∧
      ∀ {L : ℝ}, 0 < L → ∀ {f : Amp}, Amplitude f → normAmp f ≤ N →
      (∀ k, ‖k‖ ∉ Icc r R → f k = 0) →
      ∀ {q : H.E},
        Graph (((A.form (shift (L • dilate L f))).quadraticPart).stoneSpectrum S B).operator S.vac q →
        ‖((( -1/c.hbar : ℝ) : ℂ) * Complex.I) • q‖ ≤ P L := by
  obtain ⟨C,hC,hControl⟩ := rareReturn_annular_quadratic_graphControl A S hr hR
  let τ : ℝ := -1/c.hbar
  let Hlog L := rareReturn_annularLog r L
  let lo L := r/(2*Hlog L)
  let hi L := 2*(1+R)*Hlog L
  let cost m L := C m * ((1+hi L)^(m+1) * (1+(lo L)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (hi L+1)^3) * hi L / Real.sqrt ((lo L)^3)
  let P L := ∑ m ∈ Finset.range 4, cost m L * (|τ| * (2*N))
  have hP : subpower atTop id P 0 :=
    (rareReturn_gapNonlinear_free_coefficients C 0 τ (2*N) hr hR).1
  refine ⟨P,hP,?_⟩
  intro L hL f hf hfN hfSupp q hq
  let fL := L • dilate L f
  let d := shift fL
  let Q := (A.form d).quadraticPart
  let Q' := Q.pullback (dilationFrame hL)
  let U := (S.scaling L).symm
  let E := (S.fock c.hbar).energy
  have hfL : Amplitude fL := line_valid (dilate_valid hL hf) L
  have hSup (k : Space3) (hk : ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)) : fL k = 0 := by
    have h : ‖L • k‖ ∉ Icc r R := by
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      intro h
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using h.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using h.2)⟩
    funext i
    simp [fL, dilate, hfSupp _ h]
  have hSize : ‖d‖ ≤ L*(2*N) := by
    have h := shift_bound hfL
    have hn : normAmp fL = L*normAmp f := by
      simpa only [mul_one, abs_of_pos hL] using normAmp_strength hL hf 1
    rw [hn] at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hfN hL.le])
  obtain ⟨T,_,_,hTnorm,_,_,hTgraph,_,_⟩ := hControl hL d B (shift_support hfL hSup) 0
  have hVac : Graph (E.power 1) S.vac S.vac := by
    change Graph ((S.fock c.hbar).energy.power 1) (S.fock c.hbar).o (S.fock c.hbar).o
    rw [charge_power]
    refine (graphCongr _ ((powerMeas 1).comp measurable_fst) bbOne.1 ?_).mpr (graphOne _ _)
    filter_upwards [vacuum_charge_ae (S.fock c.hbar)] with k hk
    simp [hk, powerSymbol]
  have hInv := (Removal.graphInverse_iff (S.energyScale c.quantum).nonnegative 1 _ _).mp
    (by simpa only [Nat.cast_one] using hVac)
  have hG : Graph (Q'.stoneSpectrum S B).operator S.vac (U q) := by
    change Graph (Q.stoneSpectrum S B).operator S.vac q at hq
    have hDer := ((Q.stone_action S B).2 _ _).mpr hq
    have hMapped := Cutoffs.fixedDerivative (unitaryOp U) hDer
    change HasDerivAt (fun t => U (Q.action S B t S.vac)) (U (Complex.I • q)) 0 at hMapped
    rw [map_smul] at hMapped
    apply ((Q'.stone_action S B).2 _ _).mp
    have hAction (t : ℝ) : U (Q.action S B t S.vac) = Q'.action S B t S.vac := by
      rw [← WickForm.action_pullback_dilation S B hL Q t S.vac, S.scaling_vac hL]
    simpa only [hAction] using hMapped
  have hTv := hTgraph S.vac
  rw [← hInv] at hTv
  have hQT : U q = T S.vac := graphUnique hG hTv
  have hQn : ‖q‖ ≤ cost 0 L / L * ‖d‖ := by
    rw [← U.norm_map q, hQT]
    refine (T.le_opNorm S.vac).trans ?_
    rw [S.vac_norm, mul_one]
    convert hTnorm using 1
    dsimp only [cost, hi, lo, Hlog]
    ring
  have hPos (m : ℕ) : 0 ≤ cost m L := by
    dsimp only [cost, hi, lo, Hlog]
    have hlog : 0 ≤ rareReturn_annularLog r L := zero_le_one.trans (le_max_left _ _)
    positivity [hC m]
  rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  change |τ| * ‖q‖ ≤ P L
  calc
    _ ≤ |τ| * (cost 0 L / L * ‖d‖) := mul_le_mul_of_nonneg_left hQn (abs_nonneg _)
    _ ≤ |τ| * (cost 0 L / L * (L*(2*N))) := by gcongr; positivity [hPos 0]
    _ = cost 0 L * (|τ| * (2*N)) := by field_simp
    _ ≤ P L := Finset.single_le_sum
      (fun m _ => mul_nonneg (hPos m) (by positivity)) (by decide : 0 ∈ Finset.range 4)

end QG.Scalar.Fields
