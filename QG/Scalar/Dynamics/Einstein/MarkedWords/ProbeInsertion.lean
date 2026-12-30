import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeQuadratic
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStone
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutDisplacement
import QG.Scalar.Dynamics.Einstein.Fluctuations.OrdinaryWords
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFamilies
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! The scaled physical generator on all controlled input sequences. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Removal Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory (jointLabelWeight ordinary_linear_joint_insertion)
open QG.Scalar.Measurements.Laboratory.PlanePrice
open private probe_joint_label from QG.Scalar.Dynamics.Einstein.MarkedWords.CutDisplacement
open private free_stone from QG.Scalar.Dynamics.Einstein.Fluctuations.OrdinaryWords

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)

include hx hF in
/-- One joint power pays for the entire insertion. The difference on
the cut has an additional inverse three quarters power of L. -/
theorem probe_insert_price {f : Amp} (hf : Probe c f) (m : ℕ) :
    let E := S.jointEnergy c.hbar 1
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z}, Graph (E.power (m+1 : ℕ)) v z →
      ∃ a b, Graph (w.freeΦ f).operator v a ∧
        Graph (w.Φ (dilate L f)).operator (cutEntry x L v) (cutEntry x L b) ∧
        E.graphBound m b (C * ‖z‖) ∧
        E.graphBound m (b - a) (C * L^(-3/4 : ℝ) * ‖z‖) := by
  intro E
  have hE := S.joint_nonnegative c.quantum zero_le_one
  have hStone := free_stone w S hF hf.1
  obtain ⟨D,hD,hLin⟩ := ordinary_linear_joint_insertion S c.quantum m
  obtain ⟨K,hK,hQuad⟩ := probe_quadratic_graph A S B (by norm_num : (0 : ℝ) < 1/4)
  let τ := -1 / c.hbar
  let C := D * normAmp (weightAmp (jointLabelWeight (m+1)) f)
  let R := |τ| * K m * normAmp (weightAmp (probeRemovalWeight (2*(m+1)+2)) f)
  have hC : 0 ≤ C := mul_nonneg hD.le (Real.sqrt_nonneg _)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (abs_nonneg _) (hK m).le) (Real.sqrt_nonneg _)
  refine ⟨C + R, add_nonneg hC hR, ?_⟩
  intro L hL v z hz
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨a, ha, hA⟩ := hLin hf.1 (probe_joint_label hf (m+1)) hStone hz
  let Q := (A.form (shift (dilate L f))).quadraticPart.pullback (dilationFrame hL₀)
  have hQ := hQuad hL hf
  obtain ⟨p,hp,_⟩ := powerMono hE (show (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) by simp) hz
  obtain ⟨T,_,_,_,_,_,hT,_,_⟩ := hQ 0
  let q := T p
  have hq : Graph (Q.stoneSpectrum S B).operator v q := by
    rw [(graphInverse_iff hE 1 v p).mp (by simpa only [Nat.cast_one] using hp)]
    exact hT p
  have hq' := bound_smul (τ : ℂ) (hQ.insert_bound hE m hz hq)
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.coe_smul,
    show L^(1/4 : ℝ)/L = L^(-3/4 : ℝ) by
      rw [show (-3/4 : ℝ) = 1/4 - 1 by norm_num, Real.rpow_sub hL₀, Real.rpow_one]] at hq'
  have hErr : E.graphBound m (τ • q) (R * L^(-3/4 : ℝ) * ‖z‖) := by
    exact bound_enlarge hq' (by dsimp only [R]; exact le_of_eq (by ring))
  refine ⟨a, a + τ • q, ha, ?_, ?_, ?_⟩
  · simp only [cutEntry, LinearIsometryEquiv.trans_apply, hF]
    exact (Fields.field_graph x A S B hx w (dilate_valid hL₀ hf.1) freqMeas _ _).mp
      (cut_stone_of_quadratic A S B hL₀ hf.1 hStone ha hq)
  · apply bound_enlarge (bound_add hA hErr)
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hR (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)))
      (norm_nonneg _))
  · rw [add_sub_cancel_left]
    exact bound_enlarge hErr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)) (norm_nonneg _))

include hx hF in
/-- The simultaneous graphs at all fixed orders use the same columns,
by uniqueness of each of the two maximal Stone graphs. -/
theorem cutInsertions : CutInsertions w S := by
  intro L hL hp f hf v hv
  let E := S.jointEnergy c.hbar 1
  have hLarge := hL.eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨C,hC,hFirst⟩ := probe_insert_price w hx hF hf 0
  obtain ⟨D,hD,hv₀⟩ := hv 1 (1/4) (by norm_num)
  let Good (n : ℕ) := 1 ≤ L n ∧ E.graphBound (1 : ℕ) (v n) (D * L n^(1/4 : ℝ))
  have hGood : ∀ᶠ n in atTop, Good n := hLarge.and hv₀
  have hchoose (n : ℕ) (hn : Good n) : ∃ a b, Graph (w.freeΦ f).operator (v n) a ∧
      Graph (w.Φ (dilate (L n) f)).operator (cutEntry x (L n) (v n))
        (cutEntry x (L n) b) ∧ ‖b - a‖ ≤ C*D*L n^(-(1/2) : ℝ) := by
    obtain ⟨z,hz,hzn⟩ := hn.2
    obtain ⟨a,b,ha,hb,_,t,ht,htn⟩ := hFirst hn.1 hz
    rw [Nat.cast_zero, powerZero] at ht
    refine ⟨a,b,ha,hb,?_⟩
    rw [ht]
    apply htn.trans
    calc
      _ ≤ C * L n^(-3/4 : ℝ) * (D * L n^(1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hzn (by positivity [hp n])
      _ = _ := by
        rw [show (-(1/2) : ℝ) = -3/4 + 1/4 by norm_num, Real.rpow_add (hp n)]
        ring
  choose! a b ha hb hdiff using hchoose
  refine ⟨a,b,?_,hGood.mono fun n hn => ⟨ha n hn,hb n hn⟩,?_⟩
  · intro m p hp'
    obtain ⟨R,hR,hCost⟩ := probe_insert_price w hx hF hf m
    obtain ⟨Z,hZ,hv'⟩ := hv (m+1) p hp'
    refine ⟨R*Z, mul_nonneg hR hZ, ?_⟩
    filter_upwards [hGood, hv'] with n hn hn'
    obtain ⟨z,hz,hzn⟩ := hn'
    obtain ⟨_,u,_,hu,hBound,_⟩ := hCost hn.1 hz
    rw [(cutEntry x (L n)).injective (graphUnique (hb n hn) hu), mul_assoc]
    exact bound_enlarge hBound (mul_le_mul_of_nonneg_left hzn hR)
  · apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hGood.mono hdiff)
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hL).const_mul (C*D)

end QG.Scalar.Dynamics.Einstein
