import QG.Scalar.Geometry.Normalization.CalibrationSignedWaitGraph
import QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Probes.Moments.ResponseCutStonePrice

/-! Lift the installed physical and ordinary Stone prices to square sums
on the original preparation and once-inserted columns. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private columnLp columnLp_norm columnLp_summable spectral_column_integral
  from QG.Scalar.Geometry.Normalization.CalibrationGraphVariance

variable {H : Hilbert}

/-- A pointwise graph price lifts to the original column square sum. -/
private theorem columns_of_bound (v : ℕ → H.E) (y : lp (fun _ : ℕ => H.E) 2)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ j, ‖v j‖ ≤ K * ‖y j‖) :
    ∃ z : lp (fun _ : ℕ => H.E) 2, (∀ j, z j = v j) ∧ ‖z‖ ≤ K * ‖y‖ := by
  have hSq (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  simp only [mul_pow] at hSq
  have hY := (columnLp_summable y).mul_left (K ^ 2)
  have hS := Summable.of_nonneg_of_le (fun j => sq_nonneg ‖v j‖) hSq hY
  refine ⟨columnLp v hS, fun _ => rfl, le_of_sq_le_sq ?_ (mul_nonneg hK (norm_nonneg _))⟩
  rw [columnLp_norm, mul_pow, columnLp_norm y, ← tsum_mul_left]
  exact hS.tsum_le_tsum hSq hY

/-- A square-summed spectral graph certified with another decomposition
of the same normal state transfers to the original columns, with the
same square sum. Equality of the state gives equality of the spectral
law, which controls every original column through its summand measure. -/
theorem signedWait_spectral_columns_of_sameState (E : Spectrum H) (ρ σ : State H)
    (hSame : SameState ρ σ) (f : ℝ → ℝ) (hf : Measurable f)
    (y : lp (fun _ : ℕ => H.E) 2)
    (hy : ∀ j, Graph (E.mult fun e => (f e : ℂ)) (σ.vec j) (y j)) :
    ∃ u : lp (fun _ : ℕ => H.E) 2,
      (∀ j, Graph (E.mult fun e => (f e : ℂ)) (ρ.vec j) (u j)) ∧ ‖u‖ = ‖y‖ := by
  have hfm : Measurable (fun e => (f e : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hLaw := QG.Witness.sameLaw E hSame
  obtain ⟨hLp, hNorm⟩ := spectral_column_integral E σ f hf y hy (columnLp_summable y)
  have hInt : Integrable (fun e => f e ^ 2) (QG.Witness.stateLaw ρ E) :=
    hLaw ▸ hLp.integrable_sq
  have hEach (j : ℕ) : Integrable (fun e => f e ^ 2) (E.law (ρ.vec j)) :=
    hInt.mono_measure (Measure.le_sum (fun i => E.law (ρ.vec i)) j)
  have hDom (j : ℕ) : ∃ u, Graph (E.mult fun e => (f e : ℂ)) (ρ.vec j) u := by
    apply graphExists.mp
    apply (E.domain _ hfm _).mpr
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hEach j
  choose u hu using hDom
  have hSum : HasSum (fun j => ‖u j‖ ^ 2) (∫ e, f e ^ 2 ∂QG.Witness.stateLaw ρ E) := by
    have he (j : ℕ) : (∫ e, f e ^ 2 ∂E.law (ρ.vec j)) = ‖u j‖ ^ 2 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using (graphNorm E hfm (hu j)).symm
    simpa only [he, QG.Witness.stateLaw] using hasSum_integral_measure hInt
  refine ⟨columnLp u hSum.summable, hu, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [columnLp_norm]
  change (∑' j, ‖u j‖ ^ 2) = ‖y‖ ^ 2
  rw [hSum.tsum_eq, hLaw, hNorm, columnLp_norm]

/-- The ordinary inverse-tangent probe can be applied once before the
wait. An input graph of integer order `m + 1` gives a square-summable
ordinary graph of order `m` on exactly those inserted columns. The
probe may vary if its weighted amplitude norm is controlled. -/
theorem signedWait_ordinary_inserted_columns {ħ : ℝ} (S : Sectors H) (hħ : 0 < ħ)
    (m : ℕ) :
    let E := (S.fock ħ).energy
    ∃ K > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (m+1)) f) →
      ∀ {B : Spectrum H}, Stone B (fun s => S.displacement (s • f)) →
      ∀ (v : ℕ → H.E) (y : lp (fun _ : ℕ => H.E) 2),
        (∀ j, Graph (E.power ((m+1 : ℕ) : ℝ)) (v j) (y j)) →
        ∃ b : ℕ → H.E, (∀ j, Graph B.operator (v j) (b j)) ∧
          ∃ z : lp (fun _ : ℕ => H.E) 2,
            (∀ j, Graph (E.power (m : ℝ)) (b j) (z j)) ∧
            ‖z‖ ≤ (K * normAmp (weightAmp (labelWeight (m+1)) f)) * ‖y‖ := by
  let E := (S.fock ħ).energy
  have hE := (S.energyScale hħ).nonnegative
  obtain ⟨K, hK, hPrice⟩ := ordinary_linear_energy_graph S hħ m
  refine ⟨K, hK, ?_⟩
  intro f hf hfw B hStone v y hy
  obtain ⟨T, U, _, _, hU, _, hT, hTransport, _⟩ := hPrice hf hfw hStone
  let b j := T (Removal.graphInverse E m (y j))
  refine ⟨b, fun j => ?_, ?_⟩
  · have hInput : v j =
        Removal.graphInverse E 1 (Removal.graphInverse E m (y j)) := by
      rw [← Removal.graphInverse_add hE, Nat.add_comm 1 m]
      exact (Removal.graphInverse_iff hE (m+1) _ _).mp (hy j)
    rw [hInput]
    exact hT _
  obtain ⟨z, hz, hNorm⟩ := columns_of_bound (fun j => U (y j)) y
    (mul_nonneg hK.le (Real.sqrt_nonneg _))
    (fun j => (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _)))
  refine ⟨z, fun j => ?_, hNorm⟩
  apply (Removal.graphInverse_iff hE m _ _).mpr
  rw [hz]
  exact hTransport _

/-- The installed physical Stone price supplies the first term of the
signed comparison from the first ordinary energy graph of the endpoint
difference in cut coordinates. The scalar shift acts on the endpoint
difference in the Hilbert norm. -/
theorem signedWait_centered_read_columns {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (labelWeight 1) f))
    (h₀ : Amplitude (weightAmp (labelWeight 0) f)) :
    ∃ K ≥ (0 : ℝ), ∀ (m : ℝ) (v y : lp (fun _ : ℕ => x.H.E) 2),
      (∀ j, Graph ((S.fock c.hbar).energy.power 1) (x.J.symm (v j)) (y j)) →
      ∃ r : lp (fun _ : ℕ => x.H.E) 2,
        (∀ j, Graph ((w.Φ f).mult fun e => ((e - m : ℝ) : ℂ)) (v j) (r j)) ∧
        ‖r‖ ≤ K * ‖y‖ + |m| * ‖v‖ := by
  obtain ⟨K, hK, hPrice⟩ := response_physical_stone_price w a S B hx hf h₁ h₀
  refine ⟨K, hK, fun m v y hy => ?_⟩
  choose d hd hBound using fun j => hPrice (v j) (y j) (hy j)
  obtain ⟨z, hz, hNorm⟩ := columns_of_bound d y hK hBound
  refine ⟨z - m • v, ?_, ?_⟩
  · intro j
    change Graph ((w.Φ f).mult fun e => ((e - m : ℝ) : ℂ)) (v j) (z j - m • v j)
    rw [hz, sub_eq_add_neg, ← neg_smul]
    exact (shiftGraph (w.Φ f) (-m) _ _).mpr (hd j)
  · exact (norm_sub_le z (m • v)).trans
      (add_le_add hNorm (by rw [norm_smul, Real.norm_eq_abs]))

open ScalarModel.BH ScalarModel.BH.Composite QG.Canonical.BH.Calibration

/-- The complete preparation in the physical cut has one ordinary
displacement, the exact Wick twist, and the Weyl phase of the same three
ordered factors. A moving reference must start with this twist on its
residual column as well as the indicated scalar phase. -/
theorem signedWait_load_in_cut {c : Constants} {x : Realized c} {p : Prior} {n : ℕ}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} {w : Field x}
    {A : Canonical.BH.Continuation g J} {a R : ℝ}
    (T : Control p w A a n) (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = E.boundary S B) {s : Amp} (hs : recentered T.diff x R s)
    (hL : 0 < length c R) (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude T.velocity) :
    let L := length c R
    let y := R • dilate L (toAmp units (A.y a))
    let u := dilate L (R⁻¹ • (multiplier T.diff T.mass • T.velocity))
    let r := dilate L s
    let f := (u + y) + r
    ∀ v : x.H.E,
      loadOrder w R (A.y a) s (multiplier T.diff T.mass • T.velocity) v =
        (ordinaryPhase u y * ordinaryPhase (u + y) r) •
          x.J (S.displacement f (E.twist S B (shift f) v)) := by
  intro L y u r f v
  have hy₀ : Amplitude y := amplitude_smul (R : ℂ) (dilate_valid hL hy)
  have hu₀ : Amplitude u := dilate_valid hL
    (amplitude_smul ((R⁻¹ : ℝ) : ℂ) (amplitude_smul (multiplier T.diff T.mass : ℂ) hv))
  have hr₀ : Amplitude r := dilate_valid hL hs.1
  have hrZero : shift r = 0 := recentered_shift_zero T.diff hL hs
  have hF : x.F.D = S.displacement := by unfold Realized.F; rw [hx]; rfl
  have hrW : S.displacement r v = E.W S B r v := by
    rw [Shear.W_apply, hrZero, E.twist_zero]
  change w.W u (w.W y (x.J (x.F.D r v))) = _
  rw [hF, hrW, field_action x E S B hx w hy₀, field_action x E S B hx w hu₀,
    E.W_mul S B hu₀ hy₀, E.W_mul S B (amplitude_add hu₀ hy₀) hr₀]
  simp only [map_smul, smul_smul, E.W_apply, f]

end QG.Scalar.Geometry
