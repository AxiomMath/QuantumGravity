import QG.Scalar.Laboratory.Newton.Probes.NewtonHitIncident
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadSelectedBand
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadSelectedWeyl
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadTight

/-! Selected occupation suppression for broad incident inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Broad inputs have rapid decay in the selected detector after physical
displacement and dilation, uniformly over all eligible bands and mode lists. -/
theorem BroadInputs.selected_suppression {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (h : BroadInputs (base c) L R D v) {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {B : ℝ}, 0 < B → B ≤ K * L n →
      ∀ {V : Set Space3}, MeasurableSet V → (∀ k ∈ V, B^(-(5/4 : ℝ)) ≤ frequency c k) →
      ∀ {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
        (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0),
      (∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) → ∀ (i : Fin d) {f : Amp},
      Amplitude f → (L n)^(-1/8 : ℝ) ≤ |(pairAmp (dilate (L n) f) (e i)).re| →
      ∀ {m : ℕ}, (m : ℝ) ≤ K * (L n)^(3/2 : ℝ) →
        ‖newton_hit_occupation_cut completedSectors e he ho m
          (completedSectors.scaling (L n) (completedSectors.displacement (L n • f) (v n)))‖ ≤
            (L n)^(-p) * D n := by
  obtain ⟨a, u, hCap, hPower, _, hRapid⟩ := h.tight hL
  obtain ⟨q, hq⟩ := exists_nat_ge (p + 1)
  let K' := max K (1 : ℝ)
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_right K 1)
  filter_upwards [hL.eventually_ge_atTop (2 : ℝ), h.1, hCap, hPower 20,
    hRapid (p + 1) (by linarith), hL.eventually (broad_selected_band c hK),
    hL.eventually (broad_selected_suppression completedSectors hK' q)]
    with n hl₂ hInput hCap hPower hRapid hBand hSupp
  intro B hB hBK V hV hFloor d e he ho hs i f hf hOverlap m hm
  let l := L n
  let w := (u n).val
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl₂
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hD : 0 ≤ D n := (norm_nonneg _).trans hCap.2.2
  have ha : a n ≤ l^(1/20 : ℝ) := by
    have hRoot := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hCap.1) 20)
      hPower (by norm_num : (0 : ℝ) ≤ 1/20)
    rw [← Real.rpow_natCast (a n) 20, ← Real.rpow_mul (zero_le_one.trans hCap.1)] at hRoot
    norm_num at hRoot
    exact hRoot
  have hEnergy : boundedEnergy (base c) (l^(1/2 : ℝ)) w := by
    apply boundedEnergy_mono _ hCap.2.1
    calc
      _ ≤ l^(41/100 : ℝ) * l^(1/20 : ℝ) :=
        mul_le_mul hInput.2.1 ha (zero_le_one.trans hCap.1) (by positivity)
      _ = l^(46/100 : ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  let g : Amp := (l : ℂ) • dilate l f
  have hg : Amplitude g := amplitude_smul (l : ℂ) (dilate_valid hl₀ hf)
  have hSignal : l^(7/8 : ℝ) ≤ |(pairAmp g (e i)).re| := calc
    _ = l * l^(-1/8 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hl₀.ne']
      norm_num
    _ ≤ l * |(pairAmp (dilate l f) (e i)).re| :=
      mul_le_mul_of_nonneg_left hOverlap hl₀.le
    _ = _ := by
      dsimp only [g]
      rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_pos hl₀]
  have hm' : (m : ℝ) ≤ K' * l^(3/2 : ℝ) :=
    hm.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))
  have hn' : (⌊l⌋₊ : ℝ) ≤ K' * l^(3/2 : ℝ) := calc
    _ ≤ l := Nat.floor_le hl₀.le
    _ ≤ l^(3/2 : ℝ) := Real.self_le_rpow_of_one_le hl (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_right K 1)
  let U : Unitary completedHilbert completedHilbert :=
    (completedSectors.displacement (l • f)).trans (completedSectors.scaling l)
  let Y := newton_hit_occupation_cut completedSectors e he ho m
  have hMove : U w = completedSectors.displacement g (completedSectors.scaling l w) := by
    change completedSectors.scaling l (completedSectors.displacement (l • f) w) = _
    have hScale :=
      completedSectors.scaling_displacement hl₀ (amplitude_smul (l : ℂ) hf) w
    rw [dilate_smul_amp, Complex.coe_smul] at hScale
    exact hScale
  have hExact := hSupp hm' hn' e he ho hV hs i hg hSignal (completedSectors.scaling l w)
    (hBand hB hBK hV hFloor hEnergy)
  have hRate : (l^q)⁻¹ ≤ l^(-(p+1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hl₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hq)
  have hLow : ‖Y (U w)‖ ≤ l^(-(p+1)) * D n := by
    rw [hMove]
    rw [(completedSectors.scaling l).norm_map w] at hExact
    exact hExact.trans (mul_le_mul hRate hCap.2.2 (norm_nonneg _) (by positivity))
  have hY : ‖Y‖ ≤ 1 := by
    simpa only [sub_sub_cancel] using
      (newton_hit_occupation_complement_star e he ho m).one_sub.norm_le
  have hTail : ‖Y (U (v n - w))‖ ≤ l^(-(p+1)) * D n := calc
    _ ≤ ‖U (v n - w)‖ := by simpa only [one_mul] using Y.le_of_opNorm_le hY (U (v n - w))
    _ = ‖v n - w‖ := U.norm_map _
    _ ≤ _ := hRapid
  change ‖Y (U (v n))‖ ≤ _
  have hSplit : Y (U (v n)) = Y (U (v n - w)) + Y (U w) := by
    rw [map_sub, map_sub, sub_add_cancel]
  rw [hSplit]
  calc
    _ ≤ l^(-(p+1)) * D n + l^(-(p+1)) * D n :=
      (norm_add_le _ _).trans (add_le_add hTail hLow)
    _ = (2 * l^(-(p+1))) * D n := by ring
    _ ≤ (l * l^(-(p+1))) * D n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl₂ (by positivity)) hD
    _ = _ := by
      rw [mul_comm l, ← Real.rpow_add_one hl₀.ne', show -(p + 1) + 1 = -p by ring]

end QG.Scalar.Dynamics.Radiation
