import QG.Scalar.Fields.Transfers.MovingDistinguishedTransferEnergy
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The single upper-energy subtraction in the actual ordered trial. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral Recognition
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight

variable {H : Hilbert}

/-- The upper distinguished energy uses the physical frequency and the
square of the cutoff at the actual endpoint. -/
def movingUpperEnergyWeight (h : ℝ) (cut : Space3 → ℝ) (k : Space3) : ℝ :=
  h * ‖k‖ * cut k ^ 2

theorem movingUpperEnergyWeight_measurable (h : ℝ) {cut : Space3 → ℝ}
    (hcut : Measurable cut) : Measurable (movingUpperEnergyWeight h cut) :=
  (measurable_norm.const_mul h).mul (hcut.pow_const 2)

/-- Joint reading of (E) and (H_r^a) on the unmodified Cartesian
shells. The cutoff in the second component is the upper one. -/
def movingMassMeasurements (h : ℝ) (cut : Space3 → ℝ) (hcut : Measurable cut) :
    ShellObservable (ℝ × ℝ) where
  value n k := ((freeTotal h k).1, ∑ i, movingUpperEnergyWeight h cut (k i))
  measurable n := (measurable_fst.comp ((ShellObservable.charge h).measurable n)).prodMk
    (Finset.measurable_sum _ fun i _ =>
      (movingUpperEnergyWeight_measurable h hcut).comp (measurable_pi_apply i))
  perm n σ k := by
    apply Prod.ext
    · exact congrArg (fun z : Four => z.1) ((ShellObservable.charge h).perm n σ k)
    · exact Equiv.sum_comp σ fun i => movingUpperEnergyWeight h cut (k i)

/-- The literal mass gate from the ordered wait. The upper hard cutoff
decides the interpolation between the full and subtracted energies. -/
def movingMassGateSymbol (f g : ℝ → ℝ) (r σ E A : ℝ) : ℝ :=
  f (E/r) + g (A/(r*σ)) * (f ((E-A)/r) - f (E/r))

private theorem movingMassGateSymbol_convex (f g : ℝ → ℝ) (r σ E A : ℝ) :
    movingMassGateSymbol f g r σ E A =
      (1-g (A/(r*σ)))*f (E/r) + g (A/(r*σ))*f ((E-A)/r) := by
  unfold movingMassGateSymbol
  ring

/-- The physical gate is bounded by the original window height. -/
theorem movingMassGateSymbol_bound {f g : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t, |f t| ≤ M) (hg : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (r σ E A : ℝ) : |movingMassGateSymbol f g r σ E A| ≤ M := by
  rw [movingMassGateSymbol_convex]
  have h₀ := (hg (A/(r*σ))).1
  have h₁ : 0 ≤ 1-g (A/(r*σ)) := sub_nonneg.mpr (hg (A/(r*σ))).2
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₁]
    calc
      _ ≤ (1-g (A/(r*σ)))*M + g (A/(r*σ))*M :=
        add_le_add (mul_le_mul_of_nonneg_left (hf _) h₁) (mul_le_mul_of_nonneg_left (hf _) h₀)
      _ = M := by ring)

/-- The upper subtraction can enlarge only the upper energy edge. The
proof uses the same cutoff that occurs in the operator. -/
theorem movingMassGateSymbol_support {f g : ℝ → ℝ} {r σ a b E A : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hA : 0 ≤ A)
    (hf : ∀ t, f t ≠ 0 → t ∈ Ioo a b) (hg : ∀ t ≥ 2, g t = 0)
    (hgate : movingMassGateSymbol f g r σ E A ≠ 0) :
    E/r ∈ Ioo a (b+2*σ) := by
  by_cases hE : f (E/r) = 0
  · have hsub : f ((E-A)/r) ≠ 0 := by
      intro hz
      exact hgate (by simp [movingMassGateSymbol,hE,hz])
    have hg' : g (A/(r*σ)) ≠ 0 := by
      intro hz
      exact hgate (by simp [movingMassGateSymbol,hE,hz])
    have hA' : A/r < 2*σ := by
      have hv : A/(r*σ) < 2 := lt_of_not_ge (fun ht => hg' (hg _ ht))
      exact (div_lt_iff₀ hr).mpr (by
        have ha := (div_lt_iff₀ (mul_pos hr hσ)).mp hv
        linarith [mul_comm r σ])
    have hs := hf _ hsub
    have he := sub_div E A r
    have hAr := div_nonneg hA hr.le
    constructor <;> linarith [hs.1,hs.2]
  · exact ⟨(hf _ hE).1,(hf _ hE).2.trans (by linarith)⟩

/-- The bounded operator is diagonal in the original Hilbert carrier,
with exactly the joint free and upper distinguished energy readings. -/
def movingMassGate (S : Sectors H) (h r σ : ℝ) (cut : Space3 → ℝ) (hcut : Measurable cut)
    (f g : ℝ → ℝ) : Op H :=
  ((movingMassMeasurements h cut hcut).spectral S).bounded
    (fun p => (movingMassGateSymbol f g r σ p.1 p.2 : ℂ))

private theorem movingMassGate_borel {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (hM : ∀ t, |f t| ≤ M) (hG : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (r σ : ℝ) :
    IsBoundedBorel (fun p : ℝ × ℝ => (movingMassGateSymbol f g r σ p.1 p.2 : ℂ)) := by
  refine ⟨?_,M,fun p => ?_⟩
  · have h₁ := hf.comp (measurable_fst.div_const r : Measurable fun p : ℝ × ℝ => p.1/r)
    have h₂ := hf.comp ((measurable_fst.sub measurable_snd).div_const r :
      Measurable fun p : ℝ × ℝ => (p.1-p.2)/r)
    have h₃ := hg.comp (measurable_snd.div_const (r*σ) :
      Measurable fun p : ℝ × ℝ => p.2/(r*σ))
    exact (h₁.add (h₃.mul (h₂.sub h₁))).complex_ofReal
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using movingMassGateSymbol_bound hM hG r σ p.1 p.2

/-- On each occupation the mass gate has its literal scalar multiplier,
with no count restriction or intermediate-mass subtraction. -/
theorem movingMassGate_wave (S : Sectors H) (h r σ : ℝ) {cut : Space3 → ℝ}
    (hcut : Measurable cut) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (hM : ∀ t, |f t| ≤ M) (hG : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (movingMassGate S h r σ cut hcut f g v) k =
      (movingMassGateSymbol f g r σ (freeTotal h k).1
        (∑ i, movingUpperEnergyWeight h cut (k i)) : ℂ) • S.wave n v k :=
  (movingMassMeasurements h cut hcut).spectral_bounded S (movingMassGate_borel hf hg hM hG r σ) n v

/-- The ordered mass gate is a bounded self-adjoint part of the trial. -/
theorem movingMassGate_selfAdjoint (S : Sectors H) (h r σ : ℝ) {cut : Space3 → ℝ}
    (hcut : Measurable cut) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (hM : ∀ t, |f t| ≤ M) (hG : ∀ t, g t ∈ Icc (0 : ℝ) 1) :
    IsSelfAdjoint (movingMassGate S h r σ cut hcut f g) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  unfold movingMassGate
  rw [boundedAdj _ (movingMassGate_borel hf hg hM hG r σ)]
  congr 1
  funext p
  exact Complex.conj_ofReal _

/-- Its operator norm has the original mass-window height as an upper bound. -/
theorem movingMassGate_norm (S : Sectors H) (h r σ : ℝ) {cut : Space3 → ℝ}
    (hcut : Measurable cut) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (hM : ∀ t, |f t| ≤ M) (hG : ∀ t, g t ∈ Icc (0 : ℝ) 1) :
    ‖movingMassGate S h r σ cut hcut f g‖ ≤ M := by
  apply boundedNorm _ (movingMassGate_borel hf hg hM hG r σ) ((abs_nonneg _).trans (hM 0))
  intro p
  simpa only [Complex.norm_real,Real.norm_eq_abs] using movingMassGateSymbol_bound hM hG r σ p.1 p.2

/-- The single subtracted gate stays inside every physical energy shell
containing its enlarged interval, in both operator orders. -/
theorem movingMassGate_energy_support (S : Sectors H) {h r σ : ℝ}
    (hh : 0 ≤ h) (hr : 0 < r) (hσ : 0 < σ) {cut : Space3 → ℝ} (hcut : Measurable cut)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M a b : ℝ} (hM : ∀ t, |f t| ≤ M) (hG : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (hf' : ∀ t, f t ≠ 0 → t ∈ Ioo a b) (hg' : ∀ t ≥ 2, g t = 0)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : Ioo (r*a) (r*(b+2*σ)) ⊆ J) :
    let P := (S.fock h).energy.P J
    let D := movingMassGate S h r σ cut hcut f g
    P * D = D ∧ D * P = D := by
  intro P D
  have hLeft : P * D = D := by
    apply ContinuousLinearMap.ext
    intro v
    change P (D v) = D v
    apply S.ext
    intro n
    have hw : ∀ᵐ k ∂volume, S.wave n (P (D v)) k = ind J (freeTotal h k).1 • S.wave n (D v) k := by
      dsimp only [P]
      rw [← boundedInd _ hJ]
      exact Sectors.energy_bounded_wave S (h := h) (indBB hJ) n (D v)
    filter_upwards [hw,movingMassGate_wave S h r σ hcut hf hg hM hG n v] with k hk hp
    rw [hk,hp]
    let e := (freeTotal h k).1
    let u := ∑ i, movingUpperEnergyWeight h cut (k i)
    by_cases hzero : movingMassGateSymbol f g r σ e u = 0
    · change ind J e • ((movingMassGateSymbol f g r σ e u : ℂ) • _) =
        (movingMassGateSymbol f g r σ e u : ℂ) • _
      simp only [hzero,Complex.ofReal_zero,zero_smul,smul_zero]
    · have hua : 0 ≤ u := Finset.sum_nonneg fun i _ => by
        unfold movingUpperEnergyWeight
        positivity
      obtain ⟨ha,hb⟩ := movingMassGateSymbol_support hr hσ hua hf' hg' hzero
      have hj : e ∈ J := hsub ⟨by linarith [(lt_div_iff₀ hr).mp ha],
        by linarith [(div_lt_iff₀ hr).mp hb]⟩
      change ind J e • _ = _
      simp [ind,hj]
  have hP : IsSelfAdjoint P := (S.fock h).energy.symm _ hJ
  have hD : IsSelfAdjoint D := movingMassGate_selfAdjoint S h r σ hcut hf hg hM hG
  exact ⟨hLeft,by simpa only [star_mul,hP.star_eq,hD.star_eq] using congrArg star hLeft⟩

/-- At a strict upper-energy plateau, the derivative uses the subtraction
of the upper measurement, including its derivative along the same path. -/
theorem movingMassGateSymbol_derivative_plateau {f g E A : ℝ → ℝ}
    {r σ t e' a' f' : ℝ}
    (hG : ∀ u ≤ 1, g u = 1) (hA : HasDerivAt A a' t) (hE : HasDerivAt E e' t)
    (ht : A t/(r*σ) < 1) (hf : HasDerivAt f f' ((E t-A t)/r)) :
    HasDerivAt (fun q => movingMassGateSymbol f g r σ (E q) (A q))
      (f' * ((e'-a')/r)) t := by
  have hl := hf.scomp t ((hE.sub hA).div_const r)
  rw [mul_comm f', ← smul_eq_mul]
  apply hl.congr_of_eventuallyEq
  filter_upwards [((hA.continuousAt.div_const (r*σ)).eventually_lt continuousAt_const ht)] with q hq
  rw [Function.comp_apply,Pi.sub_apply,movingMassGateSymbol,hG _ hq.le]
  ring

end QG.Scalar.Fields
