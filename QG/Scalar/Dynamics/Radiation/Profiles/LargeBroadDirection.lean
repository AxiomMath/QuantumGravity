import QG.Scalar.Fields.Newton.Cubic.NewtonCubicFirst
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileJet

/-! The first broad cubic coefficient on the ordinary energy core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The first direction of the two ordered profile factors. -/
def broadProfileDirection (χ ψ : ℝ → ℝ) (x z : ℝ) (a b : Amp) : Amp :=
  (χ x * deriv ψ z) • b + (deriv χ x * ψ z) • a

/-- The two profile derivatives and the translated shell velocity together
give one ordinary Stone column on the smooth ordinary energy core. -/
theorem broad_first_direction (c : Constants) {L : ℝ} (hL : 1 ≤ L)
    {a b g : Amp} (ha : Amplitude a) (hb : Amplitude b) (hg : Amplitude g)
    {X Y G : Spectrum completedHilbert}
    (hX : Stone X (fun t => completedSectors.displacement (t • a)))
    (hY : Stone Y (fun t => completedSectors.displacement (t • b)))
    (hG : Stone G (fun t => completedSectors.displacement (t • g))) :
    let E := (completedSectors.fock c.hbar).energy
    ∀ (U V R : Module.End ℂ (movingEnergyCore E)),
      (∀ v, Graph X.operator v.1 (U v).1) →
      (∀ v, Graph Y.operator v.1 (V v).1) →
      (∀ v, Graph G.operator v.1 (R v).1) →
      ∀ (χ ψ : ℝ → ℝ) (x z α : ℝ),
        let φ := χ x * ψ z
        let B := broadProfileFirst χ ψ x z U V
        let d := newtonCubicDirection c L φ α 1 (broadProfileDirection χ ψ x z a b) g
        Amplitude d ∧ ∀ v : movingEnergyCore E, ∃ (Z : Spectrum completedHilbert) (u : completedHilbert.E),
          Stone Z (fun t => completedSectors.displacement (t • d)) ∧ Graph Z.operator v.1 u ∧
          L • (newtonCubicFirst φ α B (newtonCubicLine c L R) v).1 = -c.hbar • u := by
  intro E U V R hU hV hR χ ψ x z α φ B d
  let S := completedSectors
  let p := χ x * deriv ψ z
  let q := deriv χ x * ψ z
  let e := broadProfileDirection χ ψ x z a b
  have hPa : Amplitude (p • b) := line_valid hb p
  have hQa : Amplitude (q • a) := line_valid ha q
  have he : Amplitude e := amplitude_add hPa hQa
  obtain ⟨Yₚ, hYₚ⟩ := stone_exists _ (ordinary_line S hPa) (ordinary_continuous S hPa)
  obtain ⟨X_q, hX_q⟩ := stone_exists _ (ordinary_line S hQa) (ordinary_continuous S hQa)
  obtain ⟨A, hA⟩ := stone_exists _ (ordinary_line S he) (ordinary_continuous S he)
  have hB (v : movingEnergyCore E) : Graph A.operator v.1 (B v).1 := by
    have hValue : (B v).1 = p • (V v).1 + q • (U v).1 := by
      simp only [B, broadProfileFirst, newtonProfileConstantCoefficient, newtonProfileLinearCoefficient,
        smul_mul_smul_comm, one_mul, mul_one, ← Complex.ofReal_mul, LinearMap.add_apply,
        LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul_of_tower, Complex.coe_smul, p, q]
    rw [hValue]
    exact ordinary_graph_add S hPa hQa hYₚ hX_q hA
      (ordinary_graph_real_smul S p hY hYₚ (hV v))
      (ordinary_graph_real_smul S q hX hX_q (hU v))
  let k := -(L * (2 * φ * α)) / c.hbar
  have hK : Amplitude (k • e) := line_valid he k
  have hG₁ : Amplitude (φ^2 • g) := line_valid hg (φ^2)
  have hdEq : d = k • e + φ^2 • g := by
    simp only [d, newtonCubicDirection, mul_one, k, e]
  have hd : Amplitude d := hdEq.symm ▸ amplitude_add hK hG₁
  obtain ⟨Aₖ, hAₖ⟩ := stone_exists _ (ordinary_line S hK) (ordinary_continuous S hK)
  obtain ⟨G₁, hG₁Stone⟩ := stone_exists _ (ordinary_line S hG₁) (ordinary_continuous S hG₁)
  obtain ⟨Z, hZ⟩ := stone_exists _ (ordinary_line S hd) (ordinary_continuous S hd)
  refine ⟨hd, fun v => ⟨Z, k • (B v).1 + φ^2 • (R v).1, hZ, ?_, ?_⟩⟩
  · exact ordinary_graph_add S hK hG₁ hAₖ hG₁Stone (by simpa only [hdEq] using hZ)
      (ordinary_graph_real_smul S k hA hAₖ (hB v))
      (ordinary_graph_real_smul S (φ^2) hG hG₁Stone (hR v))
  · have hL₀ := zero_lt_one.trans_le hL
    have hBcoeff : L*(2*φ*α) = -c.hbar*k := by
      dsimp only [k]
      field_simp [c.quantum.ne']
    have hRcoeff : L*(φ^2*(-c.hbar/L)) = -c.hbar*φ^2 := by
      field_simp [hL₀.ne']
    simp only [newtonCubicFirst, newtonCubicLine, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_smul_of_tower, ← Complex.ofReal_mul, Complex.coe_smul,
      smul_add, smul_smul, ← hBcoeff, ← hRcoeff]

end QG.Scalar.Dynamics.Radiation
