import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedPass

/-! One ordinary input and a family of high inputs with the original
price, selected before the first signed insertion. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private ordinary_sum from QG.Scalar.Dynamics.Einstein.MarkedWords.FixedPass
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option autoImplicit false
set_option maxHeartbeats 750000

theorem IncidentSeries.high {c : Constants} (R : ShiftRows c) {K p η : ℝ}
    (hK : 1 ≤ K) (hp : 1 ≤ p) (hη : 0 < η) :
    ∃ q ≥ (0:ℝ), ∃ C ≥ (1:ℝ), ∀ L ≥ (1:ℝ), ∀ {v : completedHilbert.E} {P : ℝ},
      0 ≤ P → ‖v‖ ≤ L^(-η)*P → R.IncidentSeries p K v P →
      ∃ (u : completedHilbert.E) (w : ℕ → completedHilbert.E),
        (base c).F.energy.graphBound p u (C*P) ∧ HasSum w (v-u) ∧ DyadicBudget p w P ∧
        ∀ j, R.Under (K*r j) (w j) ∧ R.Retained (K*r j) (w j) ∧
          (∀ i, R.col (w j) i ≠ 0 → r j ≤ (2:ℝ)^i.2.2) ∧ (w j ≠ 0 → L ≤ r j^q) := by
  obtain ⟨q,hq,G,hG,cut⟩ := IncidentSeries.cut R hK hp hη
  obtain ⟨F,hF,split⟩ := Under.high_rows R hK
  refine ⟨q,hq,G+2*(1+F)^p,hG.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro L hL v P hP hv h
  obtain ⟨a,z,⟨b,hb,hbN⟩,hs,hz,hPrice,hLen⟩ := cut L hL hP hv h
  choose u w he hu hw huCap hwU hwR hwRow using fun j => split j _ (hz j)
  obtain ⟨a',ha',b',hb',hbN'⟩ := ordinary_sum (zero_le_one.trans hF) hp hP u huCap
    (hPrice.lower hu)
  refine ⟨a+a',w,⟨b+b',graph_add (x := base c) hb hb',?_⟩,?_,hPrice.lower hw,
    fun j => ⟨hwU j,hwR j,hwRow j,?_⟩⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hbN hbN')
  · rw [← sub_sub]
    exact (hs.sub ha').congr_fun fun j => by rw [he j,add_sub_cancel_left]
  · intro hn
    apply hLen j
    intro hz
    have hSmall := hw j
    rw [hz,norm_zero] at hSmall
    exact hn (norm_le_zero_iff.mp hSmall)

end QG.Scalar.Dynamics.Radiation.ShiftRows
