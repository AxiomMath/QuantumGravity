import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareIdealFitted
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReadout
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! The single and filtered pair on the actual fitted closing column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering QG.Spectral Fields

open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private endpoint_weighted_smul from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLabels
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private softReadout_pair_norm from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReadout

variable {c : Constants} {x : Realized c} {f : Factors x}
variable {L b : ℕ → ℝ} {y : ℕ → Amp}

/-- The chosen single reads the literal normalized fitted amplitude at
every index, including indices of zero strength. -/
theorem softReadout_fittedSingle_waves (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hy : ∀ n, Amplitude (toAmp c (y n))) (n : ℕ) :
    let g := toAmp c ((b n^2)⁻¹ • y n)
    let v := closingList_fittedIdealSingle S b y n
    Amplitude g ∧ S.wave 1 v =ᵐ[volume] rareSingleSector g ∧
      (∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) ∧ finiteCount x 1 v := by
  let g := toAmp c ((b n^2)⁻¹ • y n)
  have hgEq : g = (b n^2)⁻¹ • toAmp c (y n) := endpoint_weighted_smul _ _ _
  have hg : Amplitude g := hgEq ▸ (line_valid (hy n) ((b n^2)⁻¹))
  obtain ⟨hv,hv₀⟩ := closingList_pulseSingle_spec S (clockLabel g).property
  have h₁ : finiteCount x 1 (closingList_fittedIdealSingle S b y n) :=
    (finiteCount_iff 1 _).mpr fun m hm => by
      rw [hF]
      exact hv₀ m (by omega)
  exact ⟨hg,hv.trans (EventuallyEq.of_eq (congrArg rareSingleSector (clockLabel_valid hg))),hv₀,h₁⟩

private theorem softReadout_fittedSingle_secondGraph (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {g : Amp} (hg : Amplitude g) (hX : X 2 (toEnergy c g))
    {v : x.H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector g)
    (hv₀ : ∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) :
    x.F.energy.graphBound 2 v (normAmp g + (2+c.hbar)*(1+c.hbar)*xNorm 2 (toEnergy c g)) := by
  let q (k : Space3) := (2+c.hbar*‖k‖)*Real.sqrt (c.hbar*‖k‖) / bracket k^2
  let B := (2+c.hbar)*(1+c.hbar)
  have hB : 0 ≤ B := by dsimp [B]; positivity [c.quantum]
  have hqM : Measurable q := by unfold q bracket; fun_prop
  have hBr (k : Space3) : 0 < bracket k := by unfold bracket; positivity
  have hq (k : Space3) : |q k| ≤ B := by
    have hx : 0 ≤ c.hbar*‖k‖ := mul_nonneg c.quantum.le (norm_nonneg _)
    have hsqrtSq := Real.sq_sqrt hx
    have hBrSq : bracket k ^ 2 = 1+‖k‖^2 := Real.sq_sqrt (by positivity)
    have hBr₁ : 1 ≤ bracket k := (sq_le_sq₀ zero_le_one (hBr k).le).mp (by
      rw [hBrSq]; nlinarith [sq_nonneg ‖k‖])
    have hBr₂ : ‖k‖ ≤ bracket k := (sq_le_sq₀ (norm_nonneg _) (hBr k).le).mp (by
      rw [hBrSq]; linarith)
    have hsqrt : Real.sqrt (c.hbar*‖k‖) ≤ 1+c.hbar*‖k‖ := by
      nlinarith [sq_nonneg (Real.sqrt (c.hbar*‖k‖)-1)]
    have hE := mul_le_mul_of_nonneg_left hBr₂ c.quantum.le
    have h₂ : 2+c.hbar*‖k‖ ≤ (2+c.hbar)*bracket k := by
      rw [add_mul]
      linarith
    have h₁ : 1+c.hbar*‖k‖ ≤ (1+c.hbar)*bracket k := by
      rw [add_mul,one_mul]
      linarith
    rw [abs_of_nonneg (show 0 ≤ q k by dsimp [q]; positivity),div_le_iff₀ (by positivity [hBr k])]
    calc
      _ ≤ ((2+c.hbar)*bracket k)*((1+c.hbar)*bracket k) :=
        mul_le_mul h₂ (hsqrt.trans h₁) (Real.sqrt_nonneg _) (by positivity [c.quantum,hBr k])
      _ = _ := by dsimp [B]; ring
  let a := weightedAmp (xWeight 2 (toEnergy c g)) q
  let l := g+a
  have ha : Amplitude a := weighted_amp_of_bound hX hqM hB hq
  have hl : Amplitude l := amplitude_add hg ha
  have hlEq (k : Space3) : l k = (1+c.hbar*‖k‖)^2 • g k := by
    have hqEq : q k * bracket k^2 = (2+c.hbar*‖k‖)*Real.sqrt (c.hbar*‖k‖) :=
      div_mul_cancel₀ _ (pow_ne_zero _ (hBr k).ne')
    simp only [l,a,Pi.add_apply,weightedAmp,xWeight,toEnergy,smul_smul]
    rw [← mul_assoc (q k),hqEq,mul_assoc,← pow_two,
      Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))]
    conv_lhs => arg 1; rw [← one_smul ℝ (g k)]
    rw [← add_smul]
    congr 1
    ring
  obtain ⟨w,hw,hw₀⟩ := exists_rareSingleVector S hl
  have hw₂ : S.wave 1 w =ᵐ[volume] fun k s =>
      (((1 + (1:ℝ)*c.hbar*(∑ j, ‖k j‖)) ^ (2:ℝ) : ℝ) : ℂ) * rareSingleSector g k s := by
    filter_upwards [hw] with k hk
    rw [hk]
    funext s
    simp only [rareSingleSector,hlEq,Pi.smul_apply,Complex.real_smul,one_mul,Fin.sum_univ_one,Real.rpow_two]
  have hGraph := rareReturn_ordered_waveGraph S c (L := 1) (p := 2) hv hw₂ hv₀ hw₀
  rw [one_mul,← hF] at hGraph
  have hInner := sector_only_pairing S hw₀ w
  rw [sectorInner_congr hw hw,rareSingleSector_exponential,exponential_inner] at hInner
  simp only [Nat.factorial_one,Nat.cast_one,div_one,pow_one] at hInner
  have hwNorm : ‖w‖ = normAmp l := by
    rw [normAmp, ← hInner, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  refine ⟨w,hGraph,?_⟩
  rw [hwNorm]
  exact (normAmp_add_bound hg ha).trans
    (add_le_add le_rfl (normAmp_weighted_le hX hqM hB hq))

set_option maxHeartbeats 900000 in
/-- One fixed bound controls the fitted label and the second graph of
its single. The same label restores the fitted displacement, and the
single has the eventual inverse-scale end error. -/
theorem softReadout_fittedSingle {p : Packets x} {A : CollisionData} {full : Bool}
    (hAssigned : Assigned x f) (gLaw : GeneratorLaw p A full) (hRadial : RadialGroup.RadialEnds f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H) (hEnds : InnerEnds x Z)
    (hPart : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    {e : Canonical.Background x} {d : History} {r : Amp} (hr : Canonical.ReturnWave e d r)
    (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hFit : FittedReturn e d b y) (hy : ∀ n, Amplitude (toAmp c (y n))) :
    ∃ N ≥ (0 : ℝ), ∀ᶠ n in atTop,
      let g := toAmp c ((b n^2)⁻¹ • y n)
      let v := closingList_fittedIdealSingle S b y n
      let s := countScale L b n
      Amplitude g ∧ normAmp g ≤ N ∧
      (S.wave 1 v =ᵐ[volume] rareSingleSector g) ∧
      (∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) ∧ finiteCount x 1 v ∧
      x.F.energy.graphBound 2 v N ∧ s ∈ Icc (0 : ℝ) 1 ∧
      s • g = L n • toAmp c (y n) ∧
      ‖innerIdentification x Z (x.J.trans x.energyMap) (L n) v - v‖ ≤ (L n)^(-(1:ℝ)) := by
  obtain ⟨M,hM,hBounds⟩ := hFit.displacement hr hsmall.2 2
  obtain ⟨C,hC,hReadout⟩ := softReadout_single hAssigned gLaw hRadial S hF Z hEnds hPart
  let B := (2+c.hbar)*(1+c.hbar)
  let N := M+B*M
  have hB : 0 ≤ B := by dsimp [B]; positivity [c.quantum]
  have hMN : M ≤ N := le_add_of_nonneg_right (mul_nonneg hB hM)
  refine ⟨N,hM.trans hMN,?_⟩
  filter_upwards [hBounds,hsmall.1.eventually_ge_atTop (max 1 (C*N)),
    hsmall.2.eventually self_mem_nhdsWithin,hs.eventually (gt_mem_nhds zero_lt_one)]
    with n hBounds' hL hn hSmall
  let g := toAmp c ((b n^2)⁻¹ • y n)
  let v := closingList_fittedIdealSingle S b y n
  let s := countScale L b n
  have hb : b n ≠ 0 := hn
  obtain ⟨hg,hv,hv₀,hvCount⟩ := softReadout_fittedSingle_waves (b := b) S hF hy n
  obtain ⟨z,hz,hzN⟩ := softReadout_fittedSingle_secondGraph S hF hg hBounds'.2.1 hv hv₀
  have hN : ‖z‖ ≤ N := hzN.trans
    (add_le_add hBounds'.2.2.2 (mul_le_mul_of_nonneg_left hBounds'.2.2.1 hB))
  have hL₁ := (le_max_left _ _).trans hL
  have hLp := zero_lt_one.trans_le hL₁
  refine ⟨hg,hBounds'.2.2.2.trans hMN,hv,hv₀,hvCount,⟨z,hz,hN⟩,⟨?_,hSmall.le⟩,?_,?_⟩
  · exact mul_nonneg hLp.le (sq_nonneg _)
  · have hLabel : g = (b n^2)⁻¹ • toAmp c (y n) := endpoint_weighted_smul _ _ _
    change s • g = _
    rw [hLabel,smul_smul]
    change (L n*b n^2*(b n^2)⁻¹) • toAmp c (y n) = _
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hb),mul_one]
  · calc
      _ ≤ C*(L n)^(-(2:ℝ))*‖z‖ := hReadout hL₁ hvCount hz
      _ ≤ C*(L n)^(-(2:ℝ))*N := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (C*N)*(L n)^(-(2:ℝ)) := by ring
      _ ≤ L n*(L n)^(-(2:ℝ)) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) (by positivity)
      _ = _ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (L n)]
        rw [← Real.rpow_add hLp]
        norm_num

/-- The actual filtered closing column stays in occupation two and its
uniform norm bound implies the required subpower price at a diverging scale. -/
theorem softReadout_filteredPair_support_norm (S : Sectors x.H) (d : History) (hd : closing c d)
    (D : RareGapCut) (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop,
      let u := rareReturn_filteredPairColumn (x := x) S d hd D (L n)
      (∀ m, m ≠ 2 → S.wave m u =ᵐ[volume] 0) ∧ ‖u‖ ≤ (L n)^(1/8 : ℝ) := by
  obtain ⟨C,_,hC⟩ := softReadout_pair_norm (x := x) S d hd D
  filter_upwards [hL.eventually ((tendsto_rpow_atTop
    (show 0 < (1/8 : ℝ) by norm_num)).eventually_ge_atTop C)] with n hn
  exact ⟨(rareReturn_filteredPairColumn_spec S d hd D (L n)).2,(hC _).trans hn⟩

end QG.Scalar.Dynamics.Radiation
