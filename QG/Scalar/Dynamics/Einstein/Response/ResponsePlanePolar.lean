import QG.Scalar.Dynamics.Einstein.Response.ResponsePlaneWeight

/-! `sp:II:dy:brackets`. Take differences on the two incident legs after polarization,
before integrating over the plane. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein.ResponsePlane

open ScalarModel Boson Radiation

set_option autoImplicit false
set_option maxHeartbeats 1400000

def mixed (f g h : Amp) (p : Space3 × Space3) : ℝ :=
  ∑ i, product (weightAmp (labelWeight 4) f) (weightAmp (labelWeight 4) g) h i p

theorem polar_difference (c : Constants) {D : Amp → Space3 × Space3 → ℂ}
    (hD : PulsePlaneExpansion D) :
    ∃ B ≥ (0:ℝ), ∀ᵐ p ∂volume, ∀ f g h : Amp,
      ‖pulsePlanePolar D f (toEnergy c h) p - pulsePlanePolar D g (toEnergy c h) p‖ ≤
        B * (mixed (f-g) f h p + mixed g (f-g) h p) := by
  obtain ⟨ι, finite, C, K, F, hC, hExp⟩ := hD
  let _ : Fintype ι := finite
  let A := 4*C*Real.sqrt c.hbar
  refine ⟨(Fintype.card ι:ℝ) * A, by unfold A; positivity, ?_⟩
  filter_upwards [hExp] with p hp
  intro f g h
  let y := toEnergy c h
  let T (b : ι) (i : Fin 3) (u v : Amp) :=
    K b p * (F b i p y * F b (i+1) p u * F b (i+2) p v)
  have hPoly (u : Amp) : pulsePlanePolar D u y p = ∑ b, ∑ i, T b i u u := by
    rw [pulsePlanePolar, hp.1, hp.1, hp.1, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    simp only [T, Fin.prod_univ_three, Fin.sum_univ_three,
      (hp.2.2.1 b _ y u).1, (hp.2.2.1 b _ y u).2,
      show (0:Fin 3)+1 = 1 from rfl, show (0:Fin 3)+2 = 2 from rfl,
      show (1:Fin 3)+1 = 2 from rfl, show (1:Fin 3)+2 = 0 from rfl,
      show (2:Fin 3)+1 = 0 from rfl, show (2:Fin 3)+2 = 1 from rfl]
    ring
  have hMixed (b : ι) (u v : Amp) : ‖∑ i, T b i u v‖ ≤ A * mixed u v h p := by
    rw [mixed, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact weighted_term c p i u v h hC (hp.2.1 b) (hp.2.2.2 b _ y)
      (hp.2.2.2 b _ u) (hp.2.2.2 b _ v)
  have hDiff (b : ι) : (∑ i, T b i f f) - ∑ i, T b i g g =
      (∑ i, T b i (f-g) f) + ∑ i, T b i g (f-g) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T, (hp.2.2.1 b _ f g).2]
    ring
  rw [hPoly, hPoly, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : ι, (A * mixed (f-g) f h p + A * mixed g (f-g) h p) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [hDiff]
      exact (norm_add_le _ _).trans (add_le_add (hMixed b _ _) (hMixed b _ _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_add, ← mul_assoc]

end QG.Scalar.Dynamics.Einstein.ResponsePlane
