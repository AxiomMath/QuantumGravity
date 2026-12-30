import QG.Scalar.Dynamics.Einstein.Rotations.TinyLaunch
import QG.Boson.JointFlight
import QG.Spectral.Forms

/-! The tiny launch on the shifted free-energy and unshifted root graphs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Geometry (freeEnergy)
open private OrderedEnergies orderedShell joint_power_wave from QG.Boson.JointFlight

/-- The shifted free-energy graph is bounded by the same order of the
joint graph, with constant one. -/
theorem free_of_joint_graph {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) (m : ℕ)
    {v y : H.E} (hy : Graph ((S.jointEnergy h 1).power m) v y) :
    (S.fock h).energy.graphBound m v ‖y‖ := by
  let A := orderedShell hh.le (zero_le_one : (0 : ℝ) ≤ 1)
  let f (q : OrderedEnergies) := powerSymbol m q.1.1
  let g (q : OrderedEnergies) := powerSymbol m q.1.2
  have hf : Measurable f := (powerMeas m).comp (measurable_fst.comp measurable_subtype_coe)
  have hg : Measurable g := (powerMeas m).comp (measurable_snd.comp measurable_subtype_coe)
  have hy' : Graph ((A.spectral S).mult g) v y :=
    (A.spectral_graph S hg v y).mpr ((joint_power_wave S h 1 m v y).mp hy)
  have hDom (q : OrderedEnergies) : ‖f q‖ ≤ (1 : ℝ) * ‖g q‖ := by
    have h₀ : 0 ≤ 1 + q.1.1 := by linarith [q.2.1]
    have h₁ : 0 ≤ 1 + q.1.2 := h₀.trans (add_le_add le_rfl q.2.2)
    simp only [f, g, powerSymbol, Real.rpow_natCast, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁, one_mul]
    exact pow_le_pow_left₀ h₀ (add_le_add le_rfl q.2.2) m
  obtain ⟨u, hu, huN⟩ := graphOfDomination hf hg hy' zero_le_one (ae_of_all _ hDom)
  refine ⟨u, ?_, by simpa only [one_mul] using huN⟩
  exact (S.energy_graph (hbar := h) (powerMeas m) v u).mpr ((A.spectral_graph S hf v u).mp hu)

/-- One shifted free-energy power controls the original square-root graph. -/
theorem free_root_of_power_one {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {v y : H.E} (hy : Graph ((S.fock h).energy.power 1) v y) :
    ∃ q, Graph (S.fock h).energy.root v q ∧ ‖q‖ ≤ ‖y‖ := by
  have hDom : ∀ᵐ e ∂(S.fock h).energy.law v, ‖rad e‖ ≤ (1 : ℝ) * ‖powerSymbol 1 e‖ := by
    filter_upwards [positiveAE (S.energyScale hh).nonnegative v] with e he
    have h : 0 ≤ 1 + e := by positivity
    rw [rad, powerSymbol, Real.rpow_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg h, one_mul]
    exact (Real.sqrt_le_iff.mpr ⟨h, by nlinarith [sq_nonneg e]⟩)
  obtain ⟨q, hq, hqN⟩ := graphOfDomination radMeas (powerMeas 1) hy zero_le_one hDom
  unfold rad at hq
  exact ⟨q, hq, by simpa only [one_mul] using hqN⟩

/-- The comoving tiny-launch bounds also hold in the original free-energy
graph, at the same order and with the same coefficients. -/
theorem tiny_launch_energy {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) (m : ℕ) {n : ℕ} (z : Fin n → Label) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(-3/4 : ℝ) →
      let v := (x.F.scaling L).symm (x.J.symm (launch w (b • a) L))
      let E := x.F.energy
      let M := C * (L*b) * (1+L*b)^(4*m+2)
      E.graphBound m (v - S.displacement ((L*b) • amplitude c.hbar a) S.vac) (M * L^(-3/4 : ℝ)) ∧
      E.graphBound m (v - S.vac) M := by
  have hTransfer {u : x.H.E} {P : ℝ} (hu : (S.jointEnergy c.hbar 1).graphBound m u P) :
      x.F.energy.graphBound m u P := by
    obtain ⟨y, hy, hyN⟩ := hu
    obtain ⟨q, hq, hqN⟩ := free_of_joint_graph S c.quantum m hy
    rw [hF]
    exact ⟨q, hq, hqN.trans hyN⟩
  obtain ⟨C, hC, hJoint⟩ := tiny_launch_joint w A S B hx hF hJ m z
  refine ⟨C, hC, hJoint.mono fun L hAt a ha haEnergy b hb hbL => ?_⟩
  obtain ⟨hClose, hVac⟩ := hAt a ha haEnergy b hb hbL
  exact ⟨hTransfer hClose, hTransfer hVac⟩

end QG.Scalar.Dynamics.Einstein
