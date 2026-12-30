import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick

/-! Uniform propagation through finite low-frequency prefixes of a probe. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields
open scoped BigOperators Topology

namespace QG.Scalar.Dynamics.Radiation

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private local_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick

set_option autoImplicit false

private def probeIterate_band (lo hi : ℝ) : Set Space3 :=
  {k | lo < ‖k‖ ∧ ‖k‖ ≤ hi}

private theorem probeIterate_band_measurable (lo hi : ℝ) :
    MeasurableSet (probeIterate_band lo hi) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

private def probeIterate_prefix (j : ℕ) : Set Space3 :=
  probeIterate_band (2*((2 : ℝ)^j)⁻¹) 2

private def probeIterate_dyad (j : ℕ) : Set Space3 :=
  probeIterate_band (((2 : ℝ)^j)⁻¹) (2*((2 : ℝ)^j)⁻¹)

private theorem probeIterate_prefix_zero : probeIterate_prefix 0 = ∅ := by
  ext k
  simp only [probeIterate_prefix, probeIterate_band, pow_zero, inv_one, mul_one, mem_ofPred_eq,
    mem_empty_iff_false, iff_false]
  exact fun h => h.2.not_gt h.1

private theorem probeIterate_prefix_split (j : ℕ) (f : Amp) :
    (probeIterate_prefix (j+1)).indicator f =
      (probeIterate_dyad j).indicator f + (probeIterate_prefix j).indicator f := by
  classical
  have hScale : 2*((2 : ℝ)^(j+1))⁻¹ = ((2 : ℝ)^j)⁻¹ := by
    rw [pow_succ]
    field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) j)]
  have hTop : 2*((2 : ℝ)^j)⁻¹ ≤ 2 := by
    simpa using mul_le_mul_of_nonneg_left
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))) (by norm_num : (0 : ℝ) ≤ 2)
  funext k
  have hMem : k ∈ probeIterate_prefix (j+1) ↔
      k ∈ probeIterate_dyad j ∨ k ∈ probeIterate_prefix j := by
    change (2*((2 : ℝ)^(j+1))⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2) ↔
      (((2 : ℝ)^j)⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2*((2 : ℝ)^j)⁻¹) ∨
      (2*((2 : ℝ)^j)⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2)
    rw [hScale]
    constructor
    · intro hk
      rcases le_or_gt ‖k‖ (2*((2 : ℝ)^j)⁻¹) with hb | hb
      · exact Or.inl ⟨hk.1, hb⟩
      · exact Or.inr ⟨hb, hk.2⟩
    · rintro (hk | hk)
      · exact ⟨hk.1, hk.2.trans hTop⟩
      · exact ⟨(by linarith [show 0 ≤ ((2 : ℝ)^j)⁻¹ by positivity, hk.1]), hk.2⟩
  by_cases hd : k ∈ probeIterate_dyad j
  · have hp : k ∉ probeIterate_prefix j := fun hp => hd.2.not_gt hp.1
    simp [hMem, hd, hp]
  · by_cases hp : k ∈ probeIterate_prefix j <;> simp [hMem, hd, hp]

private theorem probeIterate_weyl_succ (c : Constants) (f : Amp) (hf : Amplitude f)
    (s : ℝ) (j : ℕ) (v : completedHilbert.E) :
    (lateShear c).W completedSectors whiteBasis (s • (probeIterate_prefix (j+1)).indicator f) v =
      (lateShear c).W completedSectors whiteBasis (s • (probeIterate_dyad j).indicator f)
        ((lateShear c).W completedSectors whiteBasis (s • (probeIterate_prefix j).indicator f) v) := by
  let g := s • (probeIterate_dyad j).indicator f
  let h := s • (probeIterate_prefix j).indicator f
  have hg : Amplitude g := line_valid (amplitude_indicator hf (probeIterate_band_measurable _ _)) s
  have hh : Amplitude h := line_valid (amplitude_indicator hf (probeIterate_band_measurable _ _)) s
  have hZero : pairAmp g h = 0 := local_pair_zero (V := probeIterate_dyad j)
    (Eventually.of_forall fun k hk => by simp [g, indicator_of_notMem hk])
    (Eventually.of_forall fun k hk => by
      have hOut : k ∉ probeIterate_prefix j := fun hIn => hk.2.not_gt hIn.1
      simp [h, indicator_of_notMem hOut])
  have hPhase : ordinaryPhase g h = 1 := real_phase (by rw [← pair_conj g h, hZero, map_zero])
  have hSum : g + h = s • (probeIterate_prefix (j+1)).indicator f := by
    rw [probeIterate_prefix_split, smul_add]
  have hProduct := (lateShear c).W_mul completedSectors whiteBasis hg hh v
  rw [hPhase, one_smul, hSum] at hProduct
  exact hProduct.symm

private theorem probeIterate_weyl_add (c : Constants) {f : Amp} (hf : Amplitude f)
    (s t : ℝ) (v : completedHilbert.E) :
    (lateShear c).W completedSectors whiteBasis ((s+t) • f) v =
      (lateShear c).W completedSectors whiteBasis (s • f)
        ((lateShear c).W completedSectors whiteBasis (t • f) v) := by
  have hPhase : ordinaryPhase (s • f) (t • f) = 1 := real_phase (by
    change pairAmp ((s : ℂ) • f) ((t : ℂ) • f) = pairAmp ((t : ℂ) • f) ((s : ℂ) • f)
    simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
    ring)
  symm
  rw [(lateShear c).W_mul completedSectors whiteBasis (line_valid hf s) (line_valid hf t),
    hPhase, one_smul, ← add_smul]

private theorem probeIterate_add_error (U : Unitary completedHilbert completedHilbert)
    {x y z : completedHilbert.E} {A B : ℝ} (hA : ‖x-y‖ ≤ A) (hB : ‖U y-z‖ ≤ B) :
    ‖U x-z‖ ≤ A+B := calc
  _ ≤ ‖U x-U y‖ + ‖U y-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  _ = ‖x-y‖ + ‖U y-z‖ := by rw [← map_sub, U.norm_map]
  _ ≤ _ := add_le_add hA hB

private theorem probeIterate_geometric {q : ℝ} (hq : 0 ≤ q) (hOne : q < 1) (j : ℕ) :
    ∑ i ∈ Finset.range j, q^i ≤ (1-q)⁻¹ :=
  ((summable_geometric_of_lt_one hq hOne).sum_le_tsum _ (fun i _ => pow_nonneg hq i)).trans_eq
    (tsum_geometric_of_lt_one hq hOne)

private theorem probeIterate_rapid (A N : ℝ) :
    ∀ᶠ d : ℝ in atTop, A*Real.exp (-(d^(1/2 : ℝ))) ≤ d^(-N) := by
  have hLim : Tendsto (fun d : ℝ => d^N * Real.exp (-(d^(1/2 : ℝ)))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*N) 1 zero_lt_one).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
    change (d^(1/2 : ℝ))^(2*N) * Real.exp (-1*(d^(1/2 : ℝ))) = _
    rw [neg_one_mul, ← Real.rpow_mul (zero_le_one.trans hd), show (1/2 : ℝ)*(2*N) = N by ring]
  have hLimA : Tendsto (fun d : ℝ => A * (d^N * Real.exp (-(d^(1/2 : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLim.const_mul A
  have hSmall := hLimA.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSmall] with d hd hD
  have hd₀ := zero_lt_one.trans_le hd
  rw [Real.rpow_neg hd₀.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hd₀ _)]
  calc
    _ = A * (d^N * Real.exp (-(d^(1/2 : ℝ)))) := by ring
    _ ≤ _ := hD

/-- A uniform short step on each dyad gives one pair of caps for all
finite low-frequency prefixes, at the original probe strength. -/
theorem probeLow_iterate (c : Constants) (z : Label) {m : ℕ} (hm : 0 < m)
    (h : ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, ∀ a : ProbePoint, ∀ T ≥ (1 : ℝ),
      let r := (2 : ℝ)^j
      let f := {k : Space3 | r⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2*r⁻¹}.indicator (probeLeg c z a)
      let U := (lateShear c).W completedSectors whiteBasis ((m : ℝ)⁻¹ • f)
      let T' := (1+r^(-(1/2) : ℝ))*T
      ∀ v, ShiftCap c (T*d) v → SquareCap c (T*d^(17/20 : ℝ)) v →
        ∃ y, ShiftCap c (T'*d) y ∧ SquareCap c (T'*d^(17/20 : ℝ)) y ∧
          ‖y‖ ≤ ‖v‖ ∧ ‖U v-y‖ ≤ 2*Real.exp (-(d^(1/2 : ℝ)+(j : ℝ)))*‖v‖) :
    ∀ K ≥ (1 : ℝ), ∃ D ≥ K, ∀ N ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, ∀ a : ProbePoint,
      let f := {k : Space3 | 2*((2 : ℝ)^j)⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2}.indicator (probeLeg c z a)
      let U := (lateShear c).W completedSectors whiteBasis f
      ∀ v, ShiftCap c (K*d) v → SquareCap c (K*d^(17/20 : ℝ)) v →
        ∃ y, ShiftCap c (D*d) y ∧ SquareCap c (D*d^(17/20 : ℝ)) y ∧
          ‖y‖ ≤ ‖v‖ ∧ ‖U v-y‖ ≤ d^(-N)*‖v‖ := by
  let q := (2 : ℝ)^(-(1/2) : ℝ)
  let ρ := Real.exp (-1)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hρ : 0 ≤ ρ := Real.exp_nonneg _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let G := Real.exp ((1-q)⁻¹)
  let A := 2*(1-ρ)⁻¹
  have hG : 1 ≤ G := Real.one_le_exp (inv_nonneg.mpr (sub_nonneg.mpr hq₁.le))
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hρ₁.le))
  let s := (m : ℝ)⁻¹
  have hs : (m : ℝ)*s = 1 := mul_inv_cancel₀ ((Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne')
  intro K hK
  refine ⟨K*G^m, le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ hG), ?_⟩
  intro N _
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), probeIterate_rapid ((m : ℝ)*A) N]
    with d hStep hd hRapid j a f U v hvD hvS
  have hd₀ := zero_le_one.trans hd
  have hSquare := Real.rpow_nonneg hd₀ (17/20 : ℝ)
  let label := probeLeg c z a
  let F (l : ℕ) := (probeIterate_prefix l).indicator label
  let V (l : ℕ) := (lateShear c).W completedSectors whiteBasis (s • F l)
  let Vstep (l : ℕ) := (lateShear c).W completedSectors whiteBasis
    (s • (probeIterate_dyad l).indicator label)
  let root := d^(1/2 : ℝ)
  let cap (l : ℕ) := Real.exp (∑ i ∈ Finset.range l, q^i)
  let err (l : ℕ) := (2*Real.exp (-root)) * (∑ i ∈ Finset.range l, ρ^i)
  have hShort (T : ℝ) (hT : 1 ≤ T) (x : completedHilbert.E)
      (hxD : ShiftCap c (T*d) x) (hxS : SquareCap c (T*d^(17/20 : ℝ)) x) :
      ∃ y, ShiftCap c ((T*G)*d) y ∧ SquareCap c ((T*G)*d^(17/20 : ℝ)) y ∧
        ‖y‖ ≤ ‖x‖ ∧ ‖V j x-y‖ ≤ (A*Real.exp (-root))*‖x‖ := by
    have hPrefix (l : ℕ) :
        ∃ y, ShiftCap c ((T*cap l)*d) y ∧ SquareCap c ((T*cap l)*d^(17/20 : ℝ)) y ∧
          ‖y‖ ≤ ‖x‖ ∧ ‖V l x-y‖ ≤ err l*‖x‖ := by
      induction l with
      | zero =>
        refine ⟨x, ?_, ?_, le_rfl, ?_⟩
        · simpa only [cap, Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one]
        · simpa only [cap, Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one]
        · have hFzero : F 0 = (0 : Amp) := by
            funext k
            simp [F, probeIterate_prefix_zero]
          simp [V, hFzero, Shear.W_zero, err]
      | succ l ih =>
        obtain ⟨y, hyD, hyS, hy, hyErr⟩ := ih
        have hCap₁ : 1 ≤ cap l := Real.one_le_exp (Finset.sum_nonneg fun i _ => pow_nonneg hq i)
        obtain ⟨w, hwD, hwS, hw, hwErr⟩ :=
          hStep l a (T*cap l) (one_le_mul_of_one_le_of_one_le hT hCap₁) y hyD hyS
        have hQ : ((2 : ℝ)^l)^(-(1/2) : ℝ) = q^l := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (l : ℝ),
            Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        have hStretch : (1+((2 : ℝ)^l)^(-(1/2) : ℝ))*(T*cap l) ≤ T*cap (l+1) := calc
          _ ≤ Real.exp (q^l)*(T*cap l) := by
            rw [hQ, add_comm 1]
            exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
          _ = _ := by dsimp only [cap]; rw [Finset.sum_range_succ, Real.exp_add]; ring
        have hStepErr : ‖Vstep l y-w‖ ≤ 2*Real.exp (-(root+(l : ℝ)))*‖y‖ := hwErr
        refine ⟨w, hwD.mono (mul_le_mul_of_nonneg_right hStretch hd₀),
          ShiftRows.square_cap_mono hwS (mul_le_mul_of_nonneg_right hStretch hSquare), hw.trans hy, ?_⟩
        have hSucc : V (l+1) x = Vstep l (V l x) :=
          probeIterate_weyl_succ c label (probeLeg_valid z a) s l x
        have hExp : Real.exp (-(root+(l : ℝ))) = Real.exp (-root)*ρ^l := by
          rw [show -(root+(l : ℝ)) = -root+(l : ℝ)*(-1) by ring, Real.exp_add, Real.exp_nat_mul]
        rw [hSucc]
        calc
          _ ≤ err l*‖x‖ + 2*Real.exp (-(root+(l : ℝ)))*‖y‖ :=
            probeIterate_add_error (Vstep l) hyErr hStepErr
          _ ≤ err l*‖x‖ + 2*Real.exp (-(root+(l : ℝ)))*‖x‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hy (by positivity)) _
          _ = _ := by dsimp only [err]; rw [Finset.sum_range_succ, hExp]; ring
    obtain ⟨y, hyD, hyS, hy, hyErr⟩ := hPrefix j
    have hCap : T*cap j ≤ T*G := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (probeIterate_geometric hq hq₁ j)) (zero_le_one.trans hT)
    have hErr : err j ≤ A*Real.exp (-root) := calc
      _ ≤ (2*Real.exp (-root))*(1-ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left (probeIterate_geometric hρ hρ₁ j) (by positivity)
      _ = _ := by dsimp only [A]; ring
    exact ⟨y, hyD.mono (mul_le_mul_of_nonneg_right hCap hd₀),
      ShiftRows.square_cap_mono hyS (mul_le_mul_of_nonneg_right hCap hSquare), hy,
      hyErr.trans (mul_le_mul_of_nonneg_right hErr (norm_nonneg x))⟩
  have hF : Amplitude (F j) := amplitude_indicator (probeLeg_valid z a) (probeIterate_band_measurable _ _)
  let W (l : ℕ) := (lateShear c).W completedSectors whiteBasis (((l : ℝ)*s) • F j)
  have hRepeat (l : ℕ) :
      ∃ y, ShiftCap c ((K*G^l)*d) y ∧ SquareCap c ((K*G^l)*d^(17/20 : ℝ)) y ∧
        ‖y‖ ≤ ‖v‖ ∧ ‖W l v-y‖ ≤ ((l : ℝ)*A*Real.exp (-root))*‖v‖ := by
    induction l with
    | zero => exact ⟨v, by simpa, by simpa, le_rfl, by simp [W, Shear.W_zero]⟩
    | succ l ih =>
      obtain ⟨y, hyD, hyS, hy, hyErr⟩ := ih
      have hT : 1 ≤ K*G^l := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hG)
      obtain ⟨w, hwD, hwS, hw, hwErr⟩ := hShort (K*G^l) hT y hyD hyS
      have hSucc : W (l+1) v = V j (W l v) := by
        dsimp only [W, V]
        rw [Nat.cast_succ, show ((l : ℝ)+1)*s = s+(l : ℝ)*s by ring]
        exact probeIterate_weyl_add c hF s ((l : ℝ)*s) v
      refine ⟨w, ?_, ?_, hw.trans hy, ?_⟩
      · simpa only [pow_succ, mul_assoc] using hwD
      · simpa only [pow_succ, mul_assoc] using hwS
      · rw [hSucc]
        calc
          _ ≤ ((l : ℝ)*A*Real.exp (-root))*‖v‖ + (A*Real.exp (-root))*‖y‖ :=
            probeIterate_add_error (V j) hyErr hwErr
          _ ≤ ((l : ℝ)*A*Real.exp (-root))*‖v‖ + (A*Real.exp (-root))*‖v‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hy (by positivity)) _
          _ = _ := by rw [Nat.cast_succ]; ring
  obtain ⟨y, hyD, hyS, hy, hyErr⟩ := hRepeat m
  have hFinal : W m v = U v := by
    dsimp only [W, U]
    rw [hs, one_smul]
    rfl
  rw [← hFinal]
  exact ⟨y, hyD, hyS, hy, hyErr.trans (mul_le_mul_of_nonneg_right hRapid (norm_nonneg v))⟩

end QG.Scalar.Dynamics.Radiation
