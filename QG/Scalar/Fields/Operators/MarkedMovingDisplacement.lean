import QG.Scalar.Fields.Operators.Lines
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Spectral.SparseDisplacement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv

/-! The moving ordinary displacement on the maximal free-energy graph. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

variable {H : Hilbert} (S : Sectors H) {h : ℝ}

private theorem ordinaryStone_exists {f : Amp} (hf : Amplitude f) :
    ∃ A : Spectrum H, Stone A (fun t => S.displacement (t • f)) :=
  stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)

/-- The ordinary Stone column depends boundedly on the weighted label,
uniformly in that label. The free-energy graph input is maximal. -/
theorem marked_ordinary_stone_graph_price (hh : 0 < h) :
    ∃ C > 0, ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
      ∀ {A : Spectrum H}, Stone A (fun t => S.displacement (t • f)) →
      ∀ {v z : H.E}, Graph ((S.fock h).energy.power 1) v z →
        ∃ y, Graph A.operator v y ∧ ‖y‖ ≤ C * normAmp (weightAmp (labelWeight 1) f) * ‖z‖ := by
  let E := (S.fock h).energy
  have hE := S.energyScale hh
  obtain ⟨C, hC, hReal⟩ := ordinary_linear_energy_graph S hh 0
  refine ⟨C, hC, fun {f} hf hw {A} hA {v z} hz => ?_⟩
  obtain ⟨T, _, _, hT, _, _, hGraph, _, _⟩ := hReal hf hw hA
  refine ⟨T z, ?_, (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))⟩
  have he := (Removal.graphInverse_iff hE.nonnegative 1 v z).mp (by exact_mod_cast hz)
  rw [he]
  exact hGraph z

/-- A unitary ordinary displacement costs its weighted label against
the entering free-energy graph vector, uniformly in the line parameter. -/
theorem marked_ordinary_displacement_price (hh : 0 < h) :
    ∃ C > 0, ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
      ∀ {v z : H.E}, Graph ((S.fock h).energy.power 1) v z →
        ‖S.displacement f v - v‖ ≤ C * normAmp (weightAmp (labelWeight 1) f) * ‖z‖ := by
  obtain ⟨C, hC, hPrice⟩ := marked_ordinary_stone_graph_price S hh
  refine ⟨C, hC, fun {f} hf hw {v z} hz => ?_⟩
  obtain ⟨A, hA⟩ := ordinaryStone_exists S hf
  obtain ⟨y, hy, hNorm⟩ := hPrice hf hw hA hz
  let F (s : ℝ) := S.displacement (s • f) v
  have hd (s : ℝ) : HasDerivAt F (Complex.I • S.displacement (s • f) y) s :=
    (stoneAlong hA hy s).2
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := F) (f' := fun s => Complex.I • S.displacement (s • f) y)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => by
      simpa only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map] using hNorm)
  simpa only [F, one_smul, zero_smul, S.displacement_zero] using hb

private theorem weightAmp_real_smul (w : Space3 → ℝ) (b : ℝ) (f : Amp) :
    weightAmp w (b • f) = b • weightAmp w f := by
  funext k i
  simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem ampLp_real_smul {f : Amp} (hf : Amplitude f) (b : ℝ) :
    ampLp (b • f) = b • ampLp f := by
  rw [show b • f = (b : ℂ) • f by ext k i; simp [Complex.real_smul]]
  exact ampLp_smul _ hf

private theorem displacement_stationary_deriv (hh : 0 < h) {f : ℝ → Amp}
    (hf : ∀ b, Amplitude (f b)) (hw : ∀ b, Amplitude (weightAmp (labelWeight 1) (f b)))
    (h0 : f 0 = 0) (hd : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b))) 0 0)
    {v z : H.E} (hz : Graph ((S.fock h).energy.power 1) v z) :
    HasDerivAt (fun b => S.displacement (f b) v) 0 0 := by
  obtain ⟨C, hC, hPrice⟩ := marked_ordinary_displacement_price S hh
  have hw0 : weightAmp (labelWeight 1) (f 0) = 0 := by rw [h0]; funext k; exact smul_zero _
  have hs := hd.tendsto_slope_zero
  simp only [zero_add, hw0, ampLp_zero, sub_zero] at hs
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  simp only [zero_add, h0, S.displacement_zero, sub_zero]
  have hLimit := (hs.norm.const_mul C).mul_const ‖z‖
  simp only [norm_zero, mul_zero, zero_mul] at hLimit
  apply squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) hLimit
  simp only [norm_smul, ampLp_norm (hw b), Real.norm_eq_abs]
  calc
    _ ≤ |b⁻¹| * (C * normAmp (weightAmp (labelWeight 1) (f b)) * ‖z‖) :=
      mul_le_mul_of_nonneg_left (hPrice (hf b) (hw b) hz) (abs_nonneg _)
    _ = _ := by ring

private theorem displacement_phase_deriv {f g : ℝ → Amp} {f' g' : Amp}
    (hf : ∀ b, Amplitude (f b)) (hg : ∀ b, Amplitude (g b))
    (hf' : Amplitude f') (hg' : Amplitude g')
    (hd : HasDerivAt (fun b => ampLp (f b)) (ampLp f') 0)
    (he : HasDerivAt (fun b => ampLp (g b)) (ampLp g') 0) :
    HasDerivAt (fun b => Complex.exp (Complex.I * (pairAmp (f b) (g b)).im))
      ((Complex.I * ((pairAmp f' (g 0) + pairAmp (f 0) g').im : ℝ)) *
        Complex.exp (Complex.I * (pairAmp (f 0) (g 0)).im)) 0 := by
  have hPair := hd.inner (𝕜 := ℂ) he
  simp only [ampLp_inner (hf _) (hg _), ampLp_inner hf' (hg _), ampLp_inner (hf _) hg'] at hPair
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hPair
  change HasDerivAt (fun b => (pairAmp (f b) (g b)).im)
    (pairAmp (f 0) g' + pairAmp f' (g 0)).im 0 at him
  simpa only [mul_comm, add_comm] using (him.ofReal_comp.const_mul Complex.I).cexp

private theorem ordinary_displacement_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (v : H.E) :
    S.displacement (f+g) v = Complex.exp (Complex.I * (pairAmp f g).im) •
      S.displacement f (S.displacement g v) := by
  rw [S.displacement_mul hf hg, smul_smul, ordinaryPhase, ← Complex.exp_add]
  simp

/-- A differentiable ordinary displacement contributes the maximal Stone
column of the centre velocity and the scalar Weyl phase. Differentiability
of the label is used both in Lebesgue L² and in the weighted label norm. -/
theorem marked_ordinary_displacement_derivative (hh : 0 < h) {f : ℝ → Amp} {g : Amp}
    (hf : ∀ b, Amplitude (f b)) (hw : ∀ b, Amplitude (weightAmp (labelWeight 1) (f b)))
    (hg : Amplitude g) (hgw : Amplitude (weightAmp (labelWeight 1) g))
    (hd : HasDerivAt (fun b => ampLp (f b)) (ampLp g) 0)
    (hdw : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b)))
      (ampLp (weightAmp (labelWeight 1) g)) 0)
    {v z y : H.E} (hz : Graph ((S.fock h).energy.power 1) v z)
    {A : Spectrum H} (hA : Stone A (fun b => S.displacement (b • g)))
    (hy : Graph A.operator v y) :
    HasDerivAt (fun b => S.displacement (f b) v)
      (S.displacement (f 0) (Complex.I • (y + (pairAmp (f 0) g).im • v))) 0 := by
  let d (b : ℝ) := f b - f 0
  let l (b : ℝ) : Amp := b • g
  let e (b : ℝ) := d b - l b
  have hD (b : ℝ) : Amplitude (d b) := amplitude_sub (hf b) (hf 0)
  have hL (b : ℝ) : Amplitude (l b) := line_valid hg b
  have hE (b : ℝ) : Amplitude (e b) := amplitude_sub (hD b) (hL b)
  have hEW (b : ℝ) : Amplitude (weightAmp (labelWeight 1) (e b)) := by
    simp only [e, d, l, weightAmp_sub, weightAmp_real_smul]
    exact amplitude_sub (amplitude_sub (hw b) (hw 0)) (line_valid hgw b)
  have h₀d : d 0 = 0 := sub_self _
  have h₀l : l 0 = 0 := zero_smul _ _
  have h₀e : e 0 = 0 := by simp [e, h₀d, h₀l]
  have hDiff : HasDerivAt (fun b => ampLp (d b)) (ampLp g) 0 := by
    simpa only [d, ampLp_sub (hf _) (hf 0)] using hd.sub_const (ampLp (f 0))
  have hLin : HasDerivAt (fun b => ampLp (l b)) (ampLp g) 0 := by
    simpa only [l, ampLp_real_smul hg, one_smul] using
      (hasDerivAt_id' (0 : ℝ)).smul_const (ampLp g)
  have hErr : HasDerivAt (fun b => ampLp (e b)) 0 0 := by
    have heq (b : ℝ) : ampLp (e b) = ampLp (d b) - ampLp (l b) := ampLp_sub (hD b) (hL b)
    simpa only [heq, sub_self, Pi.sub_def] using hDiff.sub hLin
  have hLinW : HasDerivAt (fun b : ℝ => b • ampLp (weightAmp (labelWeight 1) g))
      (ampLp (weightAmp (labelWeight 1) g)) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (ampLp (weightAmp (labelWeight 1) g))
  have hErrW : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (e b))) 0 0 := by
    have heq (b : ℝ) : ampLp (weightAmp (labelWeight 1) (e b)) =
        ampLp (weightAmp (labelWeight 1) (f b)) - ampLp (weightAmp (labelWeight 1) (f 0)) -
          b • ampLp (weightAmp (labelWeight 1) g) := by
      simp only [e, d, l, weightAmp_sub, weightAmp_real_smul,
        ampLp_sub (hw _) (hw 0), ampLp_real_smul hgw,
        ampLp_sub (amplitude_sub (hw _) (hw 0)) (line_valid hgw _)]
    simpa only [heq, sub_self, Pi.sub_def] using
        (hdw.sub_const (ampLp (weightAmp (labelWeight 1) (f 0)))).sub hLinW
  have hOrbitE := displacement_stationary_deriv S hh hE hEW h₀e hErrW hz
  have hOrbitL := (hA.2 v y).mpr hy
  have hOrbitLE := response_moving_clock_deriv (fun b => S.displacement (l b))
    (fun u => (ordinary_continuous S hg u).continuousAt) hOrbitE (by
      simpa only [h₀e, S.displacement_zero] using hOrbitL)
  have hPhaseLE := displacement_phase_deriv hL hE hg zero_amplitude hLin
    (by simpa only [ampLp_zero] using hErr)
  have hsum (b : ℝ) : l b + e b = d b := add_sub_cancel _ _
  have hOrbitD : HasDerivAt (fun b => S.displacement (d b) v) (Complex.I • y) 0 := by
    have he (b : ℝ) : (Complex.exp (Complex.I * (pairAmp (l b) (e b)).im)) •
        S.displacement (l b) (S.displacement (e b) v) = S.displacement (d b) v := by
      rw [← ordinary_displacement_add S (hL b) (hE b) v, hsum]
    have hPhase₀ : pairAmp (l 0) (e 0) = 0 := by simp [h₀e, pairAmp]
    have hPhase'₀ : pairAmp g (e 0) + pairAmp (l 0) 0 = 0 := by simp [h₀e, pairAmp]
    have hprod := hPhaseLE.smul hOrbitLE
    change HasDerivAt (fun b => Complex.exp (Complex.I * (pairAmp (l b) (e b)).im) •
        S.displacement (l b) (S.displacement (e b) v)) _ 0 at hprod
    simpa only [he, hPhase₀, hPhase'₀, Complex.zero_im, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, zero_smul, map_zero, add_zero, one_smul] using
       hprod
  have hPhase := displacement_phase_deriv (fun _ => hf 0) hD zero_amplitude hg
    (by simpa only [ampLp_zero] using hasDerivAt_const (0 : ℝ) (ampLp (f 0))) hDiff
  have hOp := ((unitaryOp (S.displacement (f 0))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hOrbitD
  change HasDerivAt (fun b => S.displacement (f 0) (S.displacement (d b) v))
    (S.displacement (f 0) (Complex.I • y)) 0 at hOp
  have hprod := hPhase.smul hOp
  change HasDerivAt (fun b => Complex.exp (Complex.I * (pairAmp (f 0) (d b)).im) •
      S.displacement (f 0) (S.displacement (d b) v)) _ 0 at hprod
  have he (b : ℝ) : Complex.exp (Complex.I * (pairAmp (f 0) (d b)).im) •
      S.displacement (f 0) (S.displacement (d b) v) = S.displacement (f b) v := by
    simpa only [d, add_sub_cancel] using (ordinary_displacement_add S (hf 0) (hD b) v).symm
  have hp (a : Amp) : pairAmp a 0 = 0 := by simp [pairAmp]
  have hCoeff : S.displacement (f 0) (Complex.I • y) +
      (Complex.I * ((pairAmp (f 0) g).im : ℝ)) • S.displacement (f 0) v =
      S.displacement (f 0) (Complex.I • (y + (pairAmp (f 0) g).im • v)) := by
    simp only [smul_add, map_add, map_smul, ← Complex.coe_smul, smul_smul]
  simpa only [he, h₀d, hp, zero_add, Complex.zero_im, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_smul, mul_one, S.displacement_zero, hCoeff] using hprod

/-- In a moving centre, the generator of the label velocity acts on the
column currently present at the comparison date. The column derivative
is transported by the same displacement. -/
theorem marked_moving_displacement_derivative (hh : 0 < h) {f : ℝ → Amp} {g : Amp}
    (hf : ∀ b, Amplitude (f b)) (hw : ∀ b, Amplitude (weightAmp (labelWeight 1) (f b)))
    (hg : Amplitude g) (hgw : Amplitude (weightAmp (labelWeight 1) g))
    {t : ℝ} (hd : HasDerivAt (fun b => ampLp (f b)) (ampLp g) t)
    (hdw : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b)))
      (ampLp (weightAmp (labelWeight 1) g)) t)
    {v : ℝ → H.E} {v' z y : H.E} (hv : HasDerivAt v v' t)
    (hz : Graph ((S.fock h).energy.power 1) (v t) z)
    {A : Spectrum H} (hA : Stone A (fun b => S.displacement (b • g)))
    (hy : Graph A.operator (v t) y) :
    HasDerivAt (fun b => S.displacement (f b) (v b))
      (S.displacement (f t) (v' + Complex.I • (y + (pairAmp (f t) g).im • v t))) t := by
  have hs : HasDerivAt (fun b : ℝ => t+b) 1 0 := (hasDerivAt_id' 0).const_add t
  have hs' : HasDerivAt (fun b : ℝ => b-t) 1 t := (hasDerivAt_id' t).sub_const t
  have hd₀ := (by rwa [add_zero] : HasDerivAt (fun b => ampLp (f b)) (ampLp g) (t+0)).scomp 0 hs
  have hdw₀ := (by rwa [add_zero] : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b)))
      (ampLp (weightAmp (labelWeight 1) g)) (t+0)).scomp 0 hs
  have hFix := marked_ordinary_displacement_derivative S hh (f := fun b => f (t+b))
    (fun b => hf _) (fun b => hw _) hg hgw
    (by simpa only [Function.comp_def, one_smul] using hd₀)
    (by simpa only [Function.comp_def, one_smul] using hdw₀) hz hA hy
  have hFix' : HasDerivAt (fun b => S.displacement (f b) (v t))
      (S.displacement (f t) (Complex.I • (y + (pairAmp (f t) g).im • v t))) t := by
    have hc := hFix.scomp_of_eq t hs' (sub_self t).symm
    simpa only [Function.comp_def, add_sub_cancel, add_zero, one_smul] using hc
  have hCont (u : H.E) : ContinuousAt (fun b => S.displacement (f b) u) t :=
    S.displacement_tendsto hf (hf t) hd.continuousAt.tendsto u
  simpa only [map_add, add_comm] using
    response_moving_clock_deriv (fun b => S.displacement (f b)) hCont hv hFix'

end QG.Scalar.Fields
