import QG.Cutoffs.Differentiate

/-! Heat and real time at the same letter. The real increment has phase
−itH/ℏ, including when the initial complex time is zero. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Recognition

abbrev Date := {z : ℂ // 0 ≤ z.re}

def flightFactor (z : Date) (hbar t e : ℝ) : ℂ :=
  Complex.exp (-(z.val + Complex.I * (t / hbar : ℝ)) * (max 0 e : ℝ))

theorem flightContinuous (z : Date) (hbar t : ℝ) : Continuous (flightFactor z hbar t) := by
  unfold flightFactor
  fun_prop

theorem flightBound (z : Date) (hbar t e : ℝ) : ‖flightFactor z hbar t e‖ ≤ 1 := by
  rw [flightFactor, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero,
    add_zero, mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr z.property) (le_max_left _ _)

theorem flightBorel (z : Date) (hbar t : ℝ) : IsBoundedBorel (flightFactor z hbar t) :=
  ⟨(flightContinuous z hbar t).measurable, 1, flightBound z hbar t⟩

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar}

def flight (D : Dynamics H hbar) (z : Date) (t : ℝ) : Op H :=
  D.energy.bounded (flightFactor z hbar t)

theorem flightNorm (D : Dynamics H hbar) (z : Date) (t : ℝ) : ‖flight D z t‖ ≤ 1 :=
  boundedNorm D.energy (flightBorel z _ t) zero_le_one (flightBound z _ t)

theorem flightAdd (D : Dynamics H hbar) (z : Date) (s t : ℝ) (v : H.E) :
    flight D z (s + t) v = D.S.act (.wait t) (flight D z s v) := by
  rw [D.wait, flight, flight, boundedMul _ (forwardBB _ _) (flightBorel _ _ _)]
  apply boundedCongr _ (flightBorel _ _ _) (bbMul (forwardBB _ _) (flightBorel _ _ _))
  filter_upwards [positiveAE D.positive v] with e he
  simp only [flightFactor, Pi.mul_apply, forward, max_eq_right he, ← Complex.exp_add,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
  congr 1
  ring

theorem flightZero (D : Dynamics H hbar) (v : H.E) : flight D ⟨0, le_rfl⟩ 0 v = v := by
  have he : flightFactor ⟨0, le_rfl⟩ hbar 0 = 1 := by ext; simp [flightFactor]
  rw [flight, he, boundedOne]

theorem waitZero (D : Dynamics H hbar) (x : H.E) : D.S.act (.wait 0) x = x := by
  rw [D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

theorem waitDerivative {x y : H.E} (h : Graph D.energy.operator x y) :
    HasDerivAt (fun t => D.S.act (.wait t) x) ((-Complex.I / hbar) • y) 0 := by
  let U (t : ℝ) := D.S.act (.wait (-t * hbar))
  have hu (t : ℝ) (v : H.E) : U t v = D.energy.bounded (wave t) v := by
    rw [waveForward D.S.hbar_pos]
    exact D.wait _ _
  have hs := ((hasDerivAt_id' (0 : ℝ)).neg).div_const hbar
  have hl := (derivGraph D.energy hu x y h).scomp_of_eq 0 hs (by simp)
  have hh := D.S.hbar_pos.ne'
  have he (t : ℝ) : -(-t / hbar) * hbar = t := by field_simp
  simp only [U, Function.comp_def, Pi.neg_apply, he] at hl
  rw [← Complex.coe_smul, smul_smul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, show -(1 : ℂ) / hbar * Complex.I = -Complex.I / hbar by ring] at hl
  exact hl

/-- The domain needed for time differentiation is the energy graph at
the output of this flight. The suffix may have its own time dependence. -/
theorem flightDerivative {x : ℝ → H.E} {v w : H.E} {z : Date} {s : ℝ}
    (hx : HasDerivAt x v 0) (hw : Graph D.energy.operator (flight D z s (x 0)) w) :
    HasDerivAt (fun t => flight D z (s + t) (x t))
      (flight D z s v + (-Complex.I / hbar) • w) 0 := by
  simp only [flightAdd]
  have ha : IsSelfAdjoint D.energy.operator := D.energy.real id measurable_id
  apply unitaryDerivative (fun t => D.S.act (.wait t)) (waitZero D) _
    (fixedDerivative _ hx) (waitDerivative hw)
  exact orbitAtZero _ ha.dense_domain (waitZero D) fun u hu =>
    (waitDerivative (D := D) (x := u) (y := D.energy.operator ⟨u,hu⟩) ⟨hu,rfl⟩).continuousAt

end QG.Cutoffs
