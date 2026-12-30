import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeChain
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeBudget
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeDyad
import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion

/-! A common short time for every low dyadic piece. On a shell of
radius 1/r the two transfers cost O(r^(-7/8)) and O(r^(-7/4)).
For the second bound charge at most r^(9/8) times the square cap. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants}

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

private theorem dyad_active {V : Set Space3} (hV : MeasurableSet V)
    {G u D S : ℝ} (hG : 1 ≤ G) (hu : 0 < u) (hD : 0 ≤ D)
    (edge : ∀ k ∈ V, (G*u)⁻¹ ≤ c.hbar*‖k‖ ∧ ‖k‖ ≤ 2)
    {v : completedHilbert.E} (hv : ShiftCap c (2*D) v) (hs : SquareCap c (2*S) v) :
    (impulseActiveEnergy completedSectors c.hbar hV).P (Iic (2*G*min D (u*S))) v = v := by
  rcases min_choice D (u*S) with e | e
  · rw [e]
    exact probeCap_mono (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 2*G) hD)
      (probeActive_energy hV hv)
  · rw [e, show 2*G*(u*S) = G*u*(2*S) by ring]
    exact probeActive_square hV (mul_pos (zero_lt_one.trans_le hG) hu) edge hs

private theorem dyad_stretch {q x w : ℝ} (hx : 0 ≤ x) (hq : q ≤ 1) (h : w ≤ q*x) :
    x+w ≤ (1+q)*x ∧ x+w ≤ 2*x := by
  rw [add_mul,one_mul]
  exact ⟨add_le_add le_rfl h,by linarith only [h,mul_le_of_le_one_left hx hq]⟩

theorem probeDyad_step (c : Constants) (z : Label) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, ∀ a : ProbePoint, ∀ T ≥ (1 : ℝ),
      let r := (2 : ℝ)^j
      let f := {k : Space3 | r⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2*r⁻¹}.indicator (probeLeg c z a)
      let U := (lateShear c).W completedSectors whiteBasis ((m : ℝ)⁻¹ • f)
      let T' := (1+r^(-(1/2) : ℝ))*T
      ∀ v, ShiftCap c (T*d) v → SquareCap c (T*d^(17/20 : ℝ)) v →
        ∃ y, ShiftCap c (T'*d) y ∧ SquareCap c (T'*d^(17/20 : ℝ)) y ∧
          ‖y‖ ≤ ‖v‖ ∧ ‖U v-y‖ ≤ 2*Real.exp (-(d^(1/2 : ℝ)+(j : ℝ)))*‖v‖ := by
  obtain ⟨C,hC,chain⟩ := probePiece_chain c z
  obtain ⟨K,hK,regions⟩ := probeDyad_local c
  let G := max 1 (K/c.hbar)
  let M := max 1 (max (c.hbar*K) ((c.hbar*K)^2))
  have hG : 1 ≤ G := le_max_left ..
  have hM : 1 ≤ M := le_max_left ..
  have hB : 1 ≤ C*(1+2*G) := one_le_mul_of_one_le_of_one_le hC (by linarith only [hG])
  obtain ⟨m,hm,budget⟩ := probeDyad_budget hB hM
  refine ⟨m, hm,?_⟩
  filter_upwards [budget,eventually_ge_atTop (1:ℝ)] with d hSteps hd j a T hT r f U T' v hv hs
  obtain ⟨n,hn,price,tail,hD,hS⟩ := hSteps j T hT
  obtain ⟨V,hV,edges,locality⟩ := regions j
  let H : Set Space3 := {k | r⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2*r⁻¹}
  have hH : MeasurableSet H := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hf : Amplitude f := amplitude_indicator (probeLeg_valid z a) hH
  have hLoc : ProbeLocal c f V :=
    locality f hf (ae_of_all _ fun k hk => indicator_of_notMem (show k ∉ H from hk) _)
  let X := T*d
  let Y := T*d^(17/20:ℝ)
  let u := r^(9/8:ℝ)
  let A := 2*G*min X (u*Y)
  let q := r^(-(1/2):ℝ)
  let b := M*r^(-(7/8):ℝ)
  let b' := M*r^(-(7/4):ℝ)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr₀ := zero_lt_one.trans_le hr
  have hK₀ := zero_lt_one.trans_le hK
  have hG₀ := zero_lt_one.trans_le hG
  have hM₀ := zero_lt_one.trans_le hM
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hT hd
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hT (Real.one_le_rpow hd (by norm_num))
  have hu : 1 ≤ u := Real.one_le_rpow hr (by norm_num)
  have hu₀ := zero_lt_one.trans_le hu
  have hMin : 1 ≤ min X (u*Y) := le_min hX (one_le_mul_of_one_le_of_one_le hu hY)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (zero_le_one.trans hMin)
  have hq : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hb : 0 < b := mul_pos hM₀ (Real.rpow_pos_of_pos hr₀ _)
  have hb' : 0 < b' := mul_pos hM₀ (Real.rpow_pos_of_pos hr₀ _)
  have hhi (k) (hk : k ∈ V) :
      c.hbar*‖k‖ ≤ c.hbar*K*r^(-(7/8):ℝ) :=
    (mul_le_mul_of_nonneg_left (edges k hk).2.1 c.quantum.le).trans_eq (mul_assoc ..).symm
  have h₁ (k) (hk : k ∈ V) : c.hbar*‖k‖ ≤ b :=
    (hhi k hk).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (Real.rpow_nonneg hr₀.le _))
  have h₂ (k) (hk : k ∈ V) : |clippedSquareLeg c.hbar k| ≤ b' := by
    rw [clippedSquareLeg, ite_eq_left (edges k hk).2.2, abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (mul_nonneg c.quantum.le (norm_nonneg _)) (hhi k hk) 2).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast hr₀.le, show -(7/8:ℝ)*(2:ℕ) = -(7/4) by norm_num]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..))
      (Real.rpow_nonneg hr₀.le _)
  have edge (k) (hk : k ∈ V) : (G*u)⁻¹ ≤ c.hbar*‖k‖ ∧ ‖k‖ ≤ 2 := by
    refine ⟨?_,(edges k hk).2.2⟩
    calc
      _ ≤ ((K/c.hbar)*u)⁻¹ :=
        inv_anti₀ (by positivity [c.quantum]) (mul_le_mul_of_nonneg_right (le_max_right ..) hu₀.le)
      _ = c.hbar*(K*u)⁻¹ := by field_simp [c.quantum.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (edges k hk).1 c.quantum.le
  have hx := dyad_stretch (zero_le_one.trans hX) hq hD
  have hy := dyad_stretch (zero_le_one.trans hY) hq hS
  have hAct (w) (h : ShiftCap c (X+n*(3*b)) w)
      (g : SquareCap c (Y+n*(3*b')) w) :
      (impulseActiveEnergy completedSectors c.hbar hV).P (Iic A) w = w :=
    dyad_active hV hG hu₀ (zero_le_one.trans hX) edge (h.mono hx.2) (ShiftRows.square_cap_mono g hy.2)
  have hSize : C*(1+A) ≤ C*(1+2*G)*min X (u*Y) := by
    rw [mul_assoc C,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hMin le_rfl) (zero_le_one.trans hC)
  obtain ⟨y,hyD,hyS,hyn,err⟩ := chain a hH hV hLoc (clippedSquareLeg_measurable c.hbar)
    hb hb' h₁ h₂ hn (X := X) (Y := Y) (A := A) (t := (m:ℝ)⁻¹) (zero_le_one.trans hX) hA hAct
    ((mul_le_mul_of_nonneg_left hSize (by positivity)).trans price) v hv hs
  refine ⟨y,hyD.mono (hx.1.trans_eq (mul_assoc ..).symm),
    ShiftRows.square_cap_mono hyS (hy.1.trans_eq (mul_assoc ..).symm),hyn,err.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg tail)) (by norm_num)) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
