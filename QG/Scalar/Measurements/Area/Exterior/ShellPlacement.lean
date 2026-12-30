import QG.Scalar.Measurements.Area.Exterior.ShellRatio

/-! The two physical mixed placements on a single pair of shell packets. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Boson.Removal
open QG.Boson.TensorTests QG.Scalar.Binding.ReceiptWickExteriorSlice QG.Scalar.Barriers
open QG.Scalar.Measurements.Area.LowBlock QG.Scalar.Measurements.Area.Synthesis

namespace QG.Scalar.Measurements.Area.Exterior

open private mixedNormalization screenedRatio_smul from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private otherShellLeg shell_windows_radii screenedRatio_otherLeg shellDirection shell_ratio_scaled
  from QG.Scalar.Measurements.Area.Exterior.ShellRatio
open private shellProfile_zero_of_weight from QG.Scalar.Measurements.Area.Exterior.ShellProfile

variable {c : Constants} {L R t β : ℝ} {d : ℕ}

private def firstShellChart (p : MomentumPair) : MomentumPair := (p.1, -p.1-p.2)
private def secondShellChart (p : MomentumPair) : MomentumPair := (-p.1-p.2, p.1)

private theorem firstShellChart_preserving : MeasurePreserving firstShellChart volume volume :=
  plane_pair 0 2 (by decide)

private theorem secondShellChart_preserving : MeasurePreserving secondShellChart volume volume :=
  plane_pair 2 0 (by decide)

private theorem chart_mark (t : ℝ) (k x : Space3) :
    -(t • k) - t • (-k-x) = t • x := by
  rw [← smul_neg, ← smul_sub]
  congr 1
  abel

private theorem chart_mark_swap (t : ℝ) (k x : Space3) :
    -(t • (-k-x)) - t • k = t • x := by
  rw [show -(t • (-k-x)) - t • k = -(t • k) - t • (-k-x) by abel, chart_mark t k x]

private theorem shell_plateau_first {a : Shear c} (h : BandScale a.cut L R t) {k x : Space3}
    (hx : firstWindow x ≠ 0) (hy : secondWindow (-k-x) ≠ 0) :
    labWeight a.cut L (t • k, t • (-k-x)) = 1 := by
  rw [labWeight_eq, chart_mark]
  apply h.window_plateau hx hy ![t • k,t • x,t • (-k-x)]
  intro i
  fin_cases i
  · refine Or.inr (Or.inr ?_)
    change t • k = t • (-x-(-k-x))
    rw [otherShellLeg]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private theorem shell_plateau_second {a : Shear c} (h : BandScale a.cut L R t) {k x : Space3}
    (hx : firstWindow x ≠ 0) (hy : secondWindow (-k-x) ≠ 0) :
    labWeight a.cut L (t • (-k-x), t • k) = 1 := by
  rw [labWeight_eq, chart_mark_swap]
  apply h.window_plateau hx hy ![t • (-k-x),t • x,t • k]
  intro i
  fin_cases i
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · refine Or.inr (Or.inr ?_)
    change t • k = t • (-x-(-k-x))
    rw [otherShellLeg]

private theorem shellRatio_chart {t : ℝ} (ht : 0 < t) (k x : Space3) (i l : Axis) :
    screenedRatio (t • x) (t • k) i l = screenedRatio (t • x) (t • (-k-x)) i l := by
  rw [screenedRatio_smul ht, screenedRatio_smul ht, screenedRatio_otherLeg k x]

private theorem shellProfile_scalar (j : ModeIndex) (s : ℕ) (m n : CartIndex d) (k x : Space3) :
    shellProfile j s sc m n (k,x) =
      ∑ i : Axis, ∑ l : Axis,
        ((pairWeight k x * (‖k‖^s / ‖k‖) * (x i * x l) : ℝ) : ℂ) *
          (Complex.I * whiteSlotAxis j) * fourierMonomial m x * fourierMonomial n (-k-x) *
          (angularFiber modes j (‖k‖⁻¹ • k) (tt i l) : ℂ) := by
  simp only [shellProfile, shellScreen, sc, tensorQuadratic, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  push_cast
  ring

private theorem shellProfile_tensor (j : ModeIndex) (s : ℕ) (a b : Axis)
    (m n : CartIndex d) (k x : Space3) :
    shellProfile j s (tt a b) m n (k,x) =
      ∑ i : Axis, ∑ l : Axis,
        ((pairWeight k x * (‖k‖^s / ‖k‖) * (x i * x l) : ℝ) : ℂ) *
          (Complex.I * whiteSlotAxis j) * fourierMonomial m x * fourierMonomial n (-k-x) *
          (angularFiber modes j (‖k‖⁻¹ • k) sc : ℂ) * (‖-k-x‖^4 : ℝ) *
          screenCoordinate (tt a b) (-k-x) (tt i l) := by
  simp only [shellProfile, shellScreen, tt, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  push_cast
  ring

private def shellFactor (c : Constants) (t : ℝ) (s : ℕ) : ℝ :=
  -2*mixedNormalization c * (t^s / t^4)

private theorem shellCoordinate_scalar (x : Space3) (q : Unit) :
    screenCoordinate (.inr q) x sc = 1 := rfl
private theorem shellCoordinate_scalar_self (x : Space3) :
    screenCoordinate sc x sc = 1 := rfl
private theorem shellCoordinate_scalar_tensor (x : Space3) (q : Unit) (a b : Axis) :
    screenCoordinate (.inr q) x (tt a b) = 0 := rfl
private theorem shellCoordinate_tensor_scalar (x : Space3) (a b : Axis) :
    screenCoordinate (.inl (a,b)) x sc = 0 := rfl

private theorem shellPlacement_pointwise (a : Shear c) (h : BandScale a.cut L R t)
    (hβ : 2*t ≤ β) (j : ModeIndex) (s : ℕ) (b : Component) (m n : CartIndex d)
    (r u g : Amp) (k x : Space3)
    (hr : r (t • x) = fun i => ((t * Real.sqrt t)⁻¹ : ℝ) * legProfile none m x i)
    (hu : u (t • (-k-x)) = fun i => ((t * Real.sqrt t)⁻¹ : ℝ) * legProfile (some b) n (-k-x) i)
    (hg : g (t • k) = fun i => if ‖t • k‖ ≤ β then
        ((‖t • k‖^s / Real.sqrt ‖t • k‖ : ℝ) : ℂ) * (Complex.I * whiteSlotAxis j) *
          (angularFiber modes j (‖t • k‖⁻¹ • (t • k)) i : ℂ) else 0) :
    placement c a.cut L r u g (t • (-k-x),t • k) +
      placement c a.cut L r g u (t • k,t • (-k-x)) =
        (shellFactor c t s : ℂ) * shellProfile j s b m n (k,x) := by
  by_cases hx : firstWindow x = 0
  · simp [placement, markedEntry, chart_mark, chart_mark_swap, hr, legProfile, legWeight,
      shellProfile, pairWeight, hx]
  by_cases hy : secondWindow (-k-x) = 0
  · rcases b with ⟨a,b⟩ | ⟨⟩ <;>
      simp [placement, markedEntry, chart_mark, chart_mark_swap, hu, legProfile, legWeight,
        shellProfile, pairWeight, hy]
  have hk : ‖t • k‖ ≤ β := by
    rw [norm_smul_of_nonneg h.pos.le]
    exact (mul_le_mul_of_nonneg_left (shell_windows_radii hx hy).2.1.le h.pos.le).trans
      (by simpa [mul_comm] using hβ)
  have hCoeff (i l : Axis) := congrArg Complex.ofReal
    (shell_ratio_scaled h.pos hx hy s i l)
  have hCut₁ := shell_plateau_first h hx hy
  have hCut₂ := shell_plateau_second h hx hy
  rcases b with ⟨a',b'⟩ | ⟨⟩
  · rw [show Sum.inl (a',b') = tt a' b' from rfl, shellProfile_tensor]
    simp only [placement, markedEntry, chart_mark, chart_mark_swap,
      hCut₁,hCut₂,mul_one,hr,hu,hg,ite_eq_left hk,shellDirection h.pos, legProfile, legWeight,
      Option.getD_some,Option.getD_none]
    simp only [shellCoordinate_scalar_self, shellCoordinate_tensor_scalar, mul_zero,
      Finset.sum_const_zero, add_zero, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [shellRatio_chart h.pos k x]
    have hh := hCoeff i l
    push_cast at hh
    simp only [shellFactor, tt]
    push_cast
    linear_combination hh *
      (2 * (mixedNormalization c : ℂ) * (Complex.I * whiteSlotAxis j) *
        fourierMonomial m x * fourierMonomial n (-k-x) *
        (angularFiber modes j (‖k‖⁻¹ • k) sc : ℂ) * (‖-k-x‖ : ℂ)^4 *
        screenCoordinate (.inl (a',b')) (-k-x) (.inl (i,l)))
  · rw [show Sum.inr () = sc from rfl, shellProfile_scalar]
    simp only [placement, markedEntry, chart_mark, chart_mark_swap,
      hCut₁,hCut₂,mul_one,hr,hu,hg,ite_eq_left hk,shellDirection h.pos, legProfile, legWeight,
      Option.getD_some,Option.getD_none]
    simp only [shellCoordinate_scalar, shellCoordinate_scalar_self, shellCoordinate_scalar_tensor, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have hh := hCoeff i l
    push_cast at hh
    simp only [shellFactor]
    push_cast
    linear_combination hh *
      (2 * (mixedNormalization c : ℂ) * (Complex.I * whiteSlotAxis j) *
        fourierMonomial m x * fourierMonomial n (-k-x) *
        (angularFiber modes j (‖k‖⁻¹ • k) (tt i l) : ℂ))

private theorem shellPlacement_ae (a : Shear c) (h : BandScale a.cut L R t) (hβ : 2*t ≤ β)
    (j : ModeIndex) (s : ℕ) (b : Component) (m n : CartIndex d) :
    let r := frameRep (shellLeg h.pos none m)
    let u := frameRep (shellLeg h.pos (some b) n)
    let g := frameRep (whiteMomentGenerator β j s)
    (fun p : MomentumPair =>
      placement c a.cut L r u g (t • secondShellChart p) +
        placement c a.cut L r g u (t • firstShellChart p)) =ᵐ[volume]
      fun p => (shellFactor c t s : ℂ) * shellProfile j s b m n p := by
  dsimp only
  have hLeg (a : Fin 3) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) h.pos.ne').comp
      (plane_leg_quasiMeasurePreserving a)
  filter_upwards [(hLeg 1).ae (shellLeg_frameRep h.pos none m),
    (hLeg 2).ae (shellLeg_frameRep h.pos (some b) n),
    (hLeg 0).ae (whiteMomentGenerator_frameRep β j s)] with p hr hu hg
  apply shellPlacement_pointwise a h hβ j s b m n _ _ _ p.1 p.2
  · change frameRep (shellLeg h.pos none m) (t • p.2) = fun i =>
      ((t * Real.sqrt t)⁻¹ : ℝ) * legProfile none m (t⁻¹ • (t • p.2)) i at hr
    simpa only [inv_smul_smul₀ h.pos.ne'] using hr
  · change frameRep (shellLeg h.pos (some b) n) (t • (-p.1-p.2)) = fun i =>
      ((t * Real.sqrt t)⁻¹ : ℝ) * legProfile (some b) n (t⁻¹ • (t • (-p.1-p.2))) i at hu
    simpa only [inv_smul_smul₀ h.pos.ne'] using hu
  · exact hg

private theorem shell_integral_scaled {T : MomentumPair → MomentumPair}
    (hT : MeasurePreserving T volume volume) (ht : 0 < t)
    {F : MomentumPair → ℂ} (hF : Integrable F) :
    (∫ p, F (t • T p)) = (t^6)⁻¹ • ∫ p, F p := by
  let : (volume : Measure MomentumPair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hDim : Module.finrank ℝ MomentumPair = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  have h := (integrable_comp_smul_iff volume F ht.ne').mpr hF
  rw [plane_integral_comp hT h.aestronglyMeasurable,
    Measure.integral_comp_smul_of_nonneg volume F t (hR := ht.le), hDim]

/-- The physical shear on one shell pair and a moment generator, with
both mixed placements evaluated in their common unit-scale chart. -/
theorem scaledShear_shellLeg_moment (a : Shear c) (h : BandScale a.cut L R t) (hβ : 2*t ≤ β)
    (j : ModeIndex) (s : ℕ) (b : Component) (m n : CartIndex d) :
    scaledShear a h.Lpos (shellLeg h.pos none m) (shellLeg h.pos (some b) n)
      (whiteMomentGenerator β j s) =
        (-2*mixedNormalization c * t^(s+2)) * (∫ p, shellProfile j s b m n p).re := by
  let r := shellLeg h.pos none m
  let u := shellLeg h.pos (some b) n
  let g := whiteMomentGenerator β j s
  let F := placement c a.cut L (frameRep r) (frameRep u) (frameRep g)
  let G := placement c a.cut L (frameRep r) (frameRep g) (frameRep u)
  have hK := markedEntry_mem c a.cut h.Lpos (frameRep_real r).1
  have hF : Integrable F := placement_integrable a.cut L r u g hK
  have hG : Integrable G := placement_integrable a.cut L r g u hK
  let : (volume : Measure MomentumPair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hFc : Integrable (fun p => F (t • secondShellChart p)) :=
    secondShellChart_preserving.integrable_comp_of_integrable
      ((integrable_comp_smul_iff volume F h.pos.ne').mpr hF)
  have hGc : Integrable (fun p => G (t • firstShellChart p)) :=
    firstShellChart_preserving.integrable_comp_of_integrable
      ((integrable_comp_smul_iff volume G h.pos.ne').mpr hG)
  have hTotal : (t^6 : ℝ) • (∫ p, F (t • secondShellChart p) + G (t • firstShellChart p)) =
      (∫ p, F p) + (∫ p, G p) := by
    rw [integral_add hFc hGc, shell_integral_scaled secondShellChart_preserving h.pos hF,
      shell_integral_scaled firstShellChart_preserving h.pos hG,
      smul_add, smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ h.pos.ne'), one_smul, one_smul]
  have hCut : (t^6 : ℝ) * shellFactor c t s = -2*mixedNormalization c * t^(s+2) := by
    rw [shellFactor, pow_add, ← mul_div_assoc]
    field_simp [h.pos.ne']
  rw [scaledShear_scalar a h.Lpos (shellLeg_markedBand h.pos m).1]
  change (∫ p, F p).re + (∫ p, G p).re = _
  rw [← Complex.add_re, ← hTotal, integral_congr_ae (shellPlacement_ae a h hβ j s b m n),
    integral_const_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hCut,
    Complex.re_ofReal_mul]

end QG.Scalar.Measurements.Area.Exterior
