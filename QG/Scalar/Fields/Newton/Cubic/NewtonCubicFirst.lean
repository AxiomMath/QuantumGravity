import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicNormal
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! The first coefficient of a translated Newton cubic sandwich is the
ordinary Stone column of a single direction. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The combined first-order label of the radial derivative and the
translated shell velocity. -/
def newtonCubicDirection (c : Constants) (L φ α β : ℝ) (a g : Amp) : Amp :=
  (-(L*(2*φ*α*β))/c.hbar) • a + φ^2 • g

/-- At every vector of the joint smooth core the literal first coefficient
equals minus ℏ times the Stone column of the combined direction. -/
theorem newton_cubic_first (c : Constants) {L : ℝ} (hL : 1 ≤ L) {a g : Amp}
    (ha : Amplitude a) (hg : Amplitude g) {X Y : Spectrum completedHilbert}
    (hX : Stone X (fun t => completedSectors.displacement (t • a)))
    (hY : Stone Y (fun t => completedSectors.displacement (t • g))) :
    let J := completedSectors.jointEnergy c.hbar 1
    ∀ (U R : Module.End ℂ (movingEnergyCore J)),
      (∀ v, Graph X.operator v.val (U v).val) →
      (∀ v, Graph Y.operator v.val (R v).val) →
      ∀ (ψ : ℝ → ℝ) (x α : ℝ),
        let φ := ψ x
        let B := newtonProfileLinearCoefficient ψ x U
        let d := newtonCubicDirection c L φ α (deriv ψ x) a g
        Amplitude d ∧ ∀ v : movingEnergyCore J, ∃ (Z : Spectrum completedHilbert) (z : completedHilbert.E),
          Stone Z (fun t => completedSectors.displacement (t • d)) ∧ Graph Z.operator v.val z ∧
            L • (newtonCubicFirst φ α B (newtonCubicLine c L R) v).val = -c.hbar • z := by
  intro J U R hU hR ψ x α φ B d
  let S := completedSectors
  let b : ℝ := -(L*(2*φ*α*deriv ψ x))/c.hbar
  have hba : Amplitude (b • a) := line_valid ha b
  have hpg : Amplitude (φ^2 • g) := line_valid hg (φ^2)
  have hd : Amplitude d := amplitude_add hba hpg
  obtain ⟨Xb,hXb⟩ := stone_exists _ (ordinary_line S hba) (ordinary_continuous S hba)
  obtain ⟨Yp,hYp⟩ := stone_exists _ (ordinary_line S hpg) (ordinary_continuous S hpg)
  obtain ⟨Z,hZ⟩ := stone_exists _ (ordinary_line S hd) (ordinary_continuous S hd)
  refine ⟨hd, fun v => ⟨Z,b • (U v).val + φ^2 • (R v).val,hZ,?_,?_⟩⟩
  · exact ordinary_graph_add S hba hpg hXb hYp hZ
      (ordinary_graph_real_smul S b hX hXb (hU v))
      (ordinary_graph_real_smul S (φ^2) hY hYp (hR v))
  · have hL₀ := zero_lt_one.trans_le hL
    have hBcoeff : L*(2*φ*α*deriv ψ x) = -c.hbar*b := by
      dsimp only [b]
      field_simp [c.quantum.ne']
    have hRcoeff : L*(φ^2*(-c.hbar/L)) = -c.hbar*φ^2 := by
      field_simp [hL₀.ne']
    simp only [newtonCubicFirst, newtonCubicLine, B, newtonProfileLinearCoefficient,
      LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, ← Complex.ofReal_mul, Complex.coe_smul, smul_add, smul_smul,
      ← hBcoeff, ← hRcoeff]

/-- Finite addition of shell directions adds their first coefficients
at the same vector. -/
theorem newton_cubic_first_sum (c : Constants) (s : Finset ℕ)
    (d : ℕ → Amp) (u : ℕ → completedHilbert.E) (v : completedHilbert.E)
    (h : ∀ i ∈ s, Amplitude (d i) ∧ ∃ (Z : Spectrum completedHilbert) (z : completedHilbert.E),
      Stone Z (fun t => completedSectors.displacement (t • d i)) ∧
        Graph Z.operator v z ∧ u i = -c.hbar • z) :
    Amplitude (∑ i ∈ s, d i) ∧ ∃ (Z : Spectrum completedHilbert) (z : completedHilbert.E),
      Stone Z (fun t => completedSectors.displacement (t • (∑ i ∈ s, d i))) ∧
        Graph Z.operator v z ∧ (∑ i ∈ s, u i) = -c.hbar • z := by
  let S := completedSectors
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨Z,hZ⟩ := stone_exists _ (ordinary_line S zero_amplitude) (ordinary_continuous S zero_amplitude)
    refine ⟨zero_amplitude,Z,0,hZ,?_,by simp⟩
    apply (hZ.2 v 0).mp
    simpa only [smul_zero, S.displacement_zero] using
      hasDerivAt_const (0 : ℝ) v
  | insert i s hi ih =>
    obtain ⟨hiAmp,X,x,hX,hx,hui⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨hsAmp,Y,y,hY,hy,hus⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hd := amplitude_add hiAmp hsAmp
    obtain ⟨Z,hZ⟩ := stone_exists _ (ordinary_line S hd) (ordinary_continuous S hd)
    refine ⟨hd,Z,x+y,hZ,ordinary_graph_add S hiAmp hsAmp hX hY hZ hx hy,?_⟩
    rw [hui, hus, smul_add]

end QG.Scalar.Fields
