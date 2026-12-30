import QG.Scalar.Laboratory.Newton.Flow.NewtonBandWait
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftAction

/-! Quantitative temporal transport between the fitted soft factors. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Laboratory (NewtonDyadMotion NewtonDyadResidual NewtonSoftAction NewtonWeight)
open private newton_bounded_temporal from QG.Scalar.Laboratory.Newton.Flow.NewtonBandWait

set_option autoImplicit false
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1200000 in
/-- At a fixed signed time, the soft factors preserve the joint-graph
transport bound and the temporal comparison has a uniform norm rate. -/
theorem newton_soft_transport_rate {H : Hilbert} {c : Constants} {S : Sectors H}
    {flat : Spectral H Four} {pulse V : Unitary H H} {a : ℝ} {O : ℕ → Op H}
    (h : NewtonDyadResidual c S flat pulse a O .joint) (soft : NewtonSoftAction c S V)
    {P : Set Amp} (hP : ∀ h ∈ P, Amplitude h ∧ 0 < normAmp h)
    (hc : IsCompact (ampLp '' P)) (t : ℝ) :
    ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {p M A : ℝ}, 17 ≤ p → 0 ≤ M → 0 < A →
      A * Real.exp (|t| * M + 1) ≤ min (L/4) (L^(1/4:ℝ)) →
      ∀ {f : ℝ → Amp},
      NewtonDyadMotion c S a O P r L t p M (A * Real.exp (|t| * M + 1)) f .joint →
      let E := S.jointEnergy c.hbar 1
      let U (s : ℝ) := (S.displacement (L • f s)).trans (S.scaling L)
      ∀ (x : H.E) {v : H.E}, E.graphBound p v A →
        ‖x‖ ≤ 1 → ‖x - V (U 0 v)‖ ≤ 4 * L^(-15/16:ℝ) →
        ∃ w, E.graphBound p w (A * Real.exp (|t| * M + 1)) ∧ ‖w‖ ≤ 2 ∧
          ‖flat.bounded (fun b => forward c.hbar (L*t) b.1) (pulse x) -
            pulse (V (U t w))‖ ≤ L^(-59/64:ℝ) := by
  obtain ⟨r, hr, transport⟩ := h.transport hP hc
  obtain ⟨ρ, hρ, hSoft⟩ := soft P hP hc
  let D := 7 + 2 * |t| * c.hbar⁻¹
  have hDecay : Tendsto (fun L : ℝ => D * L^(-(1/64):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/64)).const_mul D
  refine ⟨min r ρ, lt_min hr hρ, ?_⟩
  filter_upwards [transport, hSoft, eventually_ge_atTop (1:ℝ),
    hDecay.eventually_le_const zero_lt_one] with L move hApply hL hSmall
  intro p M A hp hM hA hPrice f hMotion E U x v hv hx hxNear
  let K := A * Real.exp (|t| * M + 1)
  have hE : E.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have h₁₆ : (16:ℝ) ≤ p := by linarith only [hp]
  have hA_K : A ≤ K := le_mul_of_one_le_right hA.le (Real.one_le_exp (by positivity))
  obtain ⟨hf, hfw, hLocal⟩ := hMotion
  have hMotion' : NewtonDyadMotion c S a O P r L t p M K f .joint := by
    refine ⟨hf, hfw, fun s hs => ?_⟩
    obtain ⟨hsE, ⟨q, hq, hDist⟩, hRest⟩ := hLocal s hs
    exact ⟨hsE, ⟨q, hq, hDist.trans (min_le_left _ _)⟩, hRest⟩
  have hAt (s : ℝ) (hs : s ∈ uIcc 0 t) {u : H.E} (hu : E.graphBound p u K) :
      ‖V (U s u) - U s u‖ ≤ L⁻¹ := by
    obtain ⟨hsE, ⟨q, hq, hDist⟩, hWeights, _, h₁₇, _⟩ := hLocal s hs
    obtain ⟨y, hy, hyNorm⟩ := hu
    obtain ⟨w, hw, hwNorm⟩ := powerMono hE h₁₆ hy
    exact (hApply q hq hsE (hDist.trans (min_le_right _ _)) (hf s) hWeights h₁₇
      (NewtonWeight.free .joint (by norm_num)
        ⟨w, hw, hwNorm.trans (hyNorm.trans (le_min_iff.mp hPrice).2)⟩)).1
  obtain ⟨y, hy, hyNorm⟩ := hv
  have hvK : E.graphBound p v K := ⟨y, hy, hyNorm.trans hA_K⟩
  have hIn : ‖x - U 0 v‖ ≤ 4 * L^(-15/16:ℝ) + L⁻¹ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (V (U 0 v)) _).trans
      (add_le_add hxNear (hAt 0 left_mem_uIcc hvK))
  obtain ⟨w, _, hw, hMove⟩ := move hp hM hA (le_min_iff.mp hPrice).1 hMotion' x ⟨y, hy, hyNorm⟩
  let z := flat.bounded (fun b => forward c.hbar (L*t) b.1) (pulse x)
  have hOut : ‖pulse (U t w) - pulse (V (U t w))‖ ≤ L⁻¹ := by
    rw [← map_sub, pulse.norm_map, norm_sub_rev]
    exact hAt t right_mem_uIcc hw
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hInv : L⁻¹ ≤ L^(-15/16:ℝ) := by
    rw [← Real.rpow_neg_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hLocalRate : L^(-31/32:ℝ) ≤ L^(-15/16:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hWaitPrice : |t| * (c.hbar⁻¹ * (L^(-31/32:ℝ) + L⁻¹)) ≤
      |t| * (c.hbar⁻¹ * (L^(-15/16:ℝ) + L^(-15/16:ℝ))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hLocalRate hInv) (inv_nonneg.mpr c.quantum.le))
      (abs_nonneg t)
  have hErr : ‖z - pulse (V (U t w))‖ ≤ L^(-59/64:ℝ) := calc
    _ ≤ ‖z - pulse (U t w)‖ + ‖pulse (U t w) - pulse (V (U t w))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * L^(-15/16:ℝ) + L⁻¹ + L⁻¹ +
        |t| * (c.hbar⁻¹ * (L^(-31/32:ℝ) + L⁻¹)) + L⁻¹ :=
      add_le_add (hMove.trans (add_le_add (add_le_add hIn le_rfl) le_rfl)) hOut
    _ ≤ 4 * L^(-15/16:ℝ) + L^(-15/16:ℝ) + L^(-15/16:ℝ) +
        |t| * (c.hbar⁻¹ * (L^(-15/16:ℝ) + L^(-15/16:ℝ))) + L^(-15/16:ℝ) :=
      add_le_add (add_le_add (add_le_add (add_le_add le_rfl hInv) hInv) hWaitPrice) hInv
    _ = (D * L^(-(1/64):ℝ)) * L^(-59/64:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hL₀, show -(1/64:ℝ) + -59/64 = -15/16 by norm_num]
      dsimp only [D]
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hL₀.le _) hSmall
  have hz : ‖z‖ ≤ 1 :=
    (newton_bounded_temporal flat c.hbar (L*t) (pulse x)).trans ((pulse.norm_map x).le.trans hx)
  have hwNorm : ‖w‖ ≤ 2 := by
    have hTriangle := norm_le_insert' (pulse (V (U t w))) z
    rw [norm_sub_rev, pulse.norm_map, V.norm_map, (U t).norm_map] at hTriangle
    have hUnit : L^(-59/64:ℝ) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hL (show (-59/64:ℝ) ≤ 0 by norm_num)
    linarith only [hTriangle, hz, hErr, hUnit]
  exact ⟨w, hw, hwNorm, hErr⟩

end QG.Scalar.Fields
