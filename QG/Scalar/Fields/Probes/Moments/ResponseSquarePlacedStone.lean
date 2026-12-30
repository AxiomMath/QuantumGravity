import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacedGraphs
import QG.Scalar.Fields.Operators.Frequency

/-! Higher ordinary graph prices for the physical Stone insertion. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private response_square_le_energy from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
open private responseSquareEnergyObservable from QG.Scalar.Fields.Probes.Moments.ResponseSquareResidual

variable {c : Constants} {x : Realized c}

/-- Ordinary graph control for the physical Stone insertion, with a loss
    of one shifted-energy order. Both graph values are in the cut frame. -/
theorem response_physical_stone_graph_price
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (m : ℕ) :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ {probe : Amp}, Amplitude probe →
      Amplitude (weightAmp (labelWeight (m+1)) probe) →
      Amplitude (weightAmp (labelWeight 0) probe) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power ((m+1 : ℕ) : ℝ)) v z →
        ∃ b, Graph (w.Φ probe).operator (x.J v) b ∧
          (S.fock c.hbar).energy.graphBound m (x.J.symm b)
            ((C * normAmp (weightAmp (labelWeight (m+1)) probe) +
              D * normAmp (weightAmp (labelWeight 0) probe)) * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  have hE := S.energyScale c.quantum
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, D, hD, hSymbol⟩ :=
    a.realizes_symbol S hs (Removal.graphInverse E) (Removal.graphInverse_self hE.nonnegative)
      hWaves m
  refine ⟨C, hC, D, hD, ?_⟩
  intro probe hp hm h₀ v z hz
  obtain ⟨T, U, _, _, hU, _, hStone, hRewrite, _⟩ :=
    Removal.extend_realization c.quantum hE.nonnegative (hE.core zero_le_one)
      (hSymbol probe hp hm h₀) (cut_graph a S B hp (generators_spec a S B hp).1)
  have hv := (Removal.graphInverse_iff hE.nonnegative (m+1) _ _).mp hz
  rw [Nat.add_comm, Removal.graphInverse_add hE.nonnegative] at hv
  have hCut : Graph (generators a S B probe).1.operator v (T (Removal.graphInverse E m z)) :=
    hv.symm ▸ hStone _
  refine ⟨x.J (T (Removal.graphInverse E m z)), (field_graph x a S B hx w hp freqMeas _ _).mp hCut,
    U z, ?_, (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))⟩
  rw [x.J.symm_apply_apply, hRewrite]
  exact (Removal.graphInverse_iff hE.nonnegative m _ _).mpr rfl

/-- In physical dilation the polynomial label weight becomes smaller
    and the singular part costs at most one power of the dilation. -/
theorem response_dilated_label_weight_bound {L : ℝ} (hL : 1 ≤ L)
    {f : Amp} (hf : Amplitude f) (m : ℕ) (hw : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight m) (dilate L f)) ∧
      normAmp (weightAmp (labelWeight m) (dilate L f)) ≤
        L * normAmp (weightAmp (labelWeight m) f) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hWeight (k : Space3) : labelWeight m k ≤ L * labelWeight m (L • k) := by
    have hNorm : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL₀.le]
    unfold labelWeight
    rw [hNorm, Real.mul_rpow hL₀.le (norm_nonneg _)]
    have hLexp : L ^ (3/4 : ℝ) ≤ L := by
      nth_rw 2 [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hInv : L ^ (-3/4 : ℝ) * L ≥ 1 := by
      rw [show (-3/4 : ℝ) = -(3/4) by ring, Real.rpow_neg hL₀.le, mul_comm, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hL₀ _)).2 hLexp
    have hSing : 1 + ‖k‖ ^ (-3/4 : ℝ) ≤
        L * (1 + L ^ (-3/4 : ℝ) * ‖k‖ ^ (-3/4 : ℝ)) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm L (L^(-3/4 : ℝ))]
      exact add_le_add hL (le_mul_of_one_le_left (by positivity) hInv)
    rw [mul_left_comm L]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg k]) _)
      hSing (by positivity) (by positivity)
  let F := weightAmp (labelWeight m) (dilate L f)
  let G := (L : ℂ) • dilate L (weightAmp (labelWeight m) f)
  have hDil := dilate_valid hL₀ hf
  have hG := amplitude_smul (L : ℂ) (dilate_valid hL₀ hw)
  have hDom (k : Space3) (i : Component) : ‖F k i‖ ≤ ‖G k i‖ := by
    simp only [F, G, weightAmp, dilate, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by unfold labelWeight; positivity : 0 ≤ labelWeight m k),
      Real.norm_of_nonneg hL₀.le,
      Real.norm_of_nonneg (by unfold labelWeight; positivity : 0 ≤ labelWeight m (L • k))]
    calc
      _ ≤ (L * labelWeight m (L • k)) * (‖(L : ℝ) ^ (3/2 : ℝ)‖ * ‖f (L • k) i‖) :=
        mul_le_mul_of_nonneg_right (hWeight k) (by positivity)
      _ = _ := by ring
  have hF : Amplitude F := by
    refine ⟨fun i => (hG.1 i).mono ?_ (Eventually.of_forall fun k => hDom k i), ?_⟩
    · exact (Complex.continuous_ofReal.measurable.comp
        (LabelBounds.measurable_labelWeight m)).aestronglyMeasurable.mul
        (hDil.1 i).aestronglyMeasurable
    · filter_upwards [hDil.2] with k hk
      exact screen_smul (labelWeight m k : ℂ) hk
  refine ⟨hF, (normAmp_le_of_component_le hF hG hDom).trans_eq ?_⟩
  rw [← ampLp_norm hG, ampLp_smul _ (dilate_valid hL₀ hw), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hL₀.le, ampLp_norm (dilate_valid hL₀ hw)]
  simp only [normAmp, dilate_pair hL₀]

/-- The graph estimate on the difference of actual Stone columns costs
    one ordinary energy order and at most one power of the probe dilation. -/
theorem response_annular_vacuum_dilated_stone_difference_graphs
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (factors : Factors x)
    (hF : x.F = S.fock c.hbar) (hFactors : FactorBounds factors)
    {f probe : Amp} (hf : Annular f) (hp : Annular probe) (m N : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {J η : ℝ}, 0 < η → responseCoherentSquareCenter (dilate L f) + η ≤ J →
      (∀ v, factors.placement ((responseSquareObservable.spectral S).P (Set.Iio J) v) =
        (responseSquareObservable.spectral S).P (Set.Iio J) v) →
      let ψ := x.J.symm (w.W (dilate L f) (x.J S.vac))
      ∀ {b : x.H.E}, Graph (w.Φ (dilate L probe)).operator (x.J ψ) b →
        ∃ b₁ b₂, Graph (w.Φ (dilate L probe)).operator (x.J (factors.placement ψ)) b₁ ∧
          Graph (w.Φ (dilate L probe)).operator (x.J (factors.placement.symm ψ)) b₂ ∧
          (S.fock c.hbar).energy.graphBound m (x.J.symm b₁ - x.J.symm b)
            (C * (η^(N+1))⁻¹ * ((L^2)⁻¹)^N) ∧
          (S.fock c.hbar).energy.graphBound m (x.J.symm b₂ - x.J.symm b)
            (C * (η^(N+1))⁻¹ * ((L^2)⁻¹)^N) := by
  obtain ⟨C, hC, D, hD, hPrice⟩ := response_physical_stone_graph_price w a S B hx m
  obtain ⟨K, hK, hDiff⟩ := response_annular_vacuum_placement_difference_graphs
    w a S B hx factors hF hFactors hf (N+1) (q := ((m+1 : ℕ) : ℝ)) (by positivity)
  let A₁ := normAmp (weightAmp (labelWeight (m+1)) probe)
  let A₀ := normAmp (weightAmp (labelWeight 0) probe)
  have hA₁ : 0 ≤ A₁ := Real.sqrt_nonneg _
  have hA₀ : 0 ≤ A₀ := Real.sqrt_nonneg _
  let A := C*A₁ + D*A₀ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*K, mul_pos hA hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hDiff] with L hL hDiffL
  intro J η hη hGap hFix
  dsimp only
  let ψ := x.J.symm (w.W (dilate L f) (x.J S.vac))
  intro b hb
  change Graph (w.Φ (dilate L probe)).operator (x.J ψ) b at hb
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let g := dilate L probe
  have hg : Amplitude g := dilate_valid hL₀ hp.1
  obtain ⟨hg₁, hg₁n⟩ := response_dilated_label_weight_bound hL hp.1 (m+1)
    (response_annular_label_weight hp (m+1))
  obtain ⟨hg₀, hg₀n⟩ := response_dilated_label_weight_bound hL hp.1 0
    (response_annular_label_weight hp 0)
  let cost := C * normAmp (weightAmp (labelWeight (m+1)) g) +
    D * normAmp (weightAmp (labelWeight 0) g)
  have hCost₀ : 0 ≤ cost := by unfold cost normAmp; positivity
  have hCost : cost ≤ L*A := by
    calc
      _ ≤ C * (L*A₁) + D * (L*A₀) :=
        add_le_add (mul_le_mul_of_nonneg_left hg₁n hC.le) (mul_le_mul_of_nonneg_left hg₀n hD.le)
      _ = L * (C*A₁ + D*A₀) := by ring
      _ ≤ L*A := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hL₀.le
  have hScale : L * ((L^2)⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos hL₀ 2)).2 (le_self_pow₀ hL (by decide))
  have hOne (P : Unitary x.H x.H)
      (hP : (S.fock c.hbar).energy.graphBound ((m+1 : ℕ) : ℝ) (P ψ - ψ)
        (K * (η^(N+1))⁻¹ * ((L^2)⁻¹)^(N+1))) :
      ∃ b', Graph (w.Φ g).operator (x.J (P ψ)) b' ∧
        (S.fock c.hbar).energy.graphBound m (x.J.symm b' - x.J.symm b)
          (A*K * (η^(N+1))⁻¹ * ((L^2)⁻¹)^N) := by
    obtain ⟨y, hy, hyn⟩ := hP
    obtain ⟨d, hd, z, hz, hzn⟩ := hPrice hg hg₁ hg₀ hy
    have hAdd := graphMem.mpr ((w.Φ g).operator.graph.add_mem (graphMem.mp hd) (graphMem.mp hb))
    have hPlaced : Graph (w.Φ g).operator (x.J (P ψ)) (d+b) := by
      simpa only [Prod.fst_add, Prod.snd_add, map_sub, sub_add_cancel] using hAdd
    refine ⟨d+b, hPlaced, z, ?_, ?_⟩
    · simpa only [map_add, add_sub_cancel_right] using hz
    · refine hzn.trans ((mul_le_mul hCost hyn (norm_nonneg _) (by positivity)).trans ?_)
      rw [pow_succ]
      calc
        _ = (A*K * (η^(N+1))⁻¹ * ((L^2)⁻¹)^N) * (L * (L^2)⁻¹) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hScale
  obtain ⟨hPlus, hMinus⟩ := hDiffL hη hGap hFix
  obtain ⟨b₁, hb₁, hb₁n⟩ := hOne _ hPlus
  obtain ⟨b₂, hb₂, hb₂n⟩ := hOne _ hMinus
  exact ⟨b₁, b₂, hb₁, hb₂, hb₁n, hb₂n⟩

/-- A centered physical squared-momentum power is controlled by twice
    its ordinary energy order, including a nonzero real center. -/
theorem response_centered_square_moment_of_energy_graph
    (S : Sectors x.H) (β : ℝ) (N : ℕ) {v y : x.H.E}
    (hy : Graph ((S.fock c.hbar).energy.power (2 * (N : ℝ))) v y) :
    ∃ z, Graph (responseSquareMoment S β N) v z ∧
      ‖z‖ ≤ ((c.hbar^2)⁻¹ + |β|)^N * ‖y‖ := by
  let A := responseSquareEnergyObservable c.hbar
  let E := A.spectral S
  let g (e : ℝ) : ℂ := (((e-β)^N : ℝ) : ℂ)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hf := powerMeas (2 * (N : ℝ))
  have hY : Graph (E.mult (powerSymbol (2 * (N : ℝ)) ∘ Prod.snd)) v y :=
    (A.spectral_graph S (hf.comp measurable_snd) v y).mpr ((S.energy_graph hf v y).mp hy)
  let C := (c.hbar^2)⁻¹ + |β|
  have hC : 0 ≤ C := by positivity
  have hDom : ∀ᵐ p ∂E.law v, ‖g p.1‖ ≤ C^N * ‖powerSymbol (2 * (N : ℝ)) p.2‖ := by
    have hMeas : MeasurableSet {p : ℝ × ℝ | ‖g p.1‖ ≤ C^N * ‖powerSymbol (2 * (N : ℝ)) p.2‖} :=
      measurableSet_le (hg.comp measurable_fst).norm
        (measurable_const.mul (hf.comp measurable_snd).norm)
    rw [A.spectral_law, Measure.ae_sum_iff]
    intro i
    rw [ae_map_iff (A.label_measurable i).aemeasurable hMeas]
    apply ae_of_all
    intro k
    let e := (freeTotal c.hbar k).1
    have he : 0 ≤ e := by
      change 0 ≤ (freeTotal c.hbar k).1
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun j _ => mul_nonneg c.quantum.le (norm_nonneg (k j))
    let s := responseSquareObservable.value i.1 k
    have hs : 0 ≤ s := by
      change 0 ≤ ∑ j : Fin i.1, ‖k j‖ ^ (2 : ℕ)
      exact Finset.sum_nonneg fun j _ => sq_nonneg ‖k j‖
    have hUpper : s ≤ ((c.hbar^2)⁻¹) * (1+e)^2 := by
      calc
        _ ≤ (e/c.hbar)^2 := response_square_le_energy (c := c) k
        _ ≤ ((1+e)/c.hbar)^2 := pow_le_pow_left₀ (div_nonneg he c.quantum.le)
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) c.quantum.le) 2
        _ = _ := by rw [div_pow, div_eq_mul_inv, mul_comm]
    have hShift : |s-β| ≤ C*(1+e)^2 := by
      calc
        _ ≤ s + |β| := by simpa only [abs_of_nonneg hs] using abs_sub s β
        _ ≤ (c.hbar^2)⁻¹ * (1+e)^2 + |β| * (1+e)^2 :=
          add_le_add hUpper (le_mul_of_one_le_right (abs_nonneg β)
            (one_le_pow₀ (le_add_of_nonneg_right he)))
        _ = _ := by dsimp only [C]; ring
    change ‖g s‖ ≤ C^N * ‖powerSymbol (2 * (N : ℝ)) e‖
    simp only [g, powerSymbol, Complex.norm_real, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+e) _)]
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Real.rpow_natCast, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hShift _
  obtain ⟨z, hz, hzn⟩ :=
    graphOfDomination (hg.comp measurable_fst) (hf.comp measurable_snd) hY (by positivity) hDom
  refine ⟨z, ?_, hzn⟩
  change Graph ((responseSquareObservable.spectral S).mult g) v z
  exact (responseSquareObservable.spectral_graph S hg v z).mpr
    ((A.spectral_graph S (hg.comp measurable_fst) v z).mp hz)

/-- A centered moment on the unplaced dilated-probe output extends to
    both placed outputs. The proof prices the actual Stone differences
    at order twice the centered moment order. -/
theorem response_annular_vacuum_transfer_placed_stone_moment
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (factors : Factors x)
    (hF : x.F = S.fock c.hbar) (hFactors : FactorBounds factors)
    {f probe : Amp} (hf : Annular f) (hp : Annular probe) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {J η : ℝ}, 0 < η → responseCoherentSquareCenter (dilate L f) + η ≤ J →
      (∀ v, factors.placement ((responseSquareObservable.spectral S).P (Set.Iio J) v) =
        (responseSquareObservable.spectral S).P (Set.Iio J) v) →
      let ψ := x.J.symm (w.W (dilate L f) (x.J S.vac))
      ∀ {β : ℝ} {b z : x.H.E}, Graph (w.Φ (dilate L probe)).operator (x.J ψ) b →
        Graph (responseSquareMoment S β N) (x.J.symm b) z →
        ∃ b₁ b₂ z₁ z₂, Graph (w.Φ (dilate L probe)).operator (x.J (factors.placement ψ)) b₁ ∧
          Graph (w.Φ (dilate L probe)).operator (x.J (factors.placement.symm ψ)) b₂ ∧
          Graph (responseSquareMoment S β N) (x.J.symm b₁) z₁ ∧
          Graph (responseSquareMoment S β N) (x.J.symm b₂) z₂ ∧
          max ‖z₁‖ ‖z₂‖ ≤ ‖z‖ + ((c.hbar^2)⁻¹ + |β|)^N *
            (C * (η^(N+1))⁻¹ * ((L^2)⁻¹)^N) := by
  obtain ⟨C, hC, hDifference⟩ := response_annular_vacuum_dilated_stone_difference_graphs
    w a S B hx factors hF hFactors hf hp (2*N) N
  refine ⟨C, hC, ?_⟩
  filter_upwards [hDifference] with L hDifferenceL
  intro J η hη hGap hFix
  dsimp only
  intro β b z hb hz
  obtain ⟨b₁, b₂, hb₁, hb₂, h₁, h₂⟩ := hDifferenceL hη hGap hFix hb
  let E := (S.fock c.hbar).energy
  let W := C * (η^(N+1))⁻¹ * ((L^2)⁻¹)^N
  have hOne (b' : x.H.E) (hb' : E.graphBound (2 * N : ℕ) (x.J.symm b' - x.J.symm b) W) :
      ∃ z', Graph (responseSquareMoment S β N) (x.J.symm b') z' ∧
        ‖z'‖ ≤ ‖z‖ + ((c.hbar^2)⁻¹ + |β|)^N * W := by
    obtain ⟨v, hv, hvn⟩ := hb'
    have hv' : Graph (E.power (2 * (N : ℝ))) (x.J.symm b' - x.J.symm b) v := by
      exact_mod_cast hv
    obtain ⟨d, hd, hdn⟩ := response_centered_square_moment_of_energy_graph S β N hv'
    have hAdd := graphMem.mpr ((responseSquareMoment S β N).graph.add_mem
      (graphMem.mp hd) (graphMem.mp hz))
    refine ⟨d+z, ?_, ?_⟩
    · simpa only [Prod.fst_add, Prod.snd_add, sub_add_cancel] using hAdd
    · rw [add_comm ‖z‖]
      exact (norm_add_le _ _).trans (add_le_add (hdn.trans
        (mul_le_mul_of_nonneg_left hvn (by positivity))) le_rfl)
  obtain ⟨z₁, hz₁, hz₁n⟩ := hOne b₁ h₁
  obtain ⟨z₂, hz₂, hz₂n⟩ := hOne b₂ h₂
  exact ⟨b₁, b₂, z₁, z₂, hb₁, hb₂, hz₁, hz₂, max_le hz₁n hz₂n⟩

end QG.Scalar.Fields
