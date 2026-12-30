import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedDyad
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckPositive

/-! Uniform price and strict flux inequality for the physical signed
scalar on the very same near list, throughout an X₂ neighbourhood. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X x_sub)
open QG.Scalar.Geometry (xNorm_add_le)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Scalar coefficient of one row, including the actual two biased
copies, both exterior factors and the physical scale ratio. -/
def newtonSignedValue (f : Amp) (L : ℝ) (i : ℕ) : ℝ :=
  newtonDyadValue d P f L i (newtonDyadWick d a (fun j => b j) ℓ f L i)

/-- One uniform bound, independent of L, suffices for all the scalar
tests of the signed motion. The total is strictly above the physical
flux even if a row lies at an endpoint of the active window. -/
theorem newton_signed_sum (hP : P.controls) (hC : 0 < C₀)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {Q : Set Amp} (hQ : ∀ w ∈ Q, Amplitude w ∧ 0 < normAmp w)
    (hc : IsCompact (ampLp '' Q))
    (hX : ∀ w ∈ Q, X 2 w ∧ xNorm 2 w ≤ Real.sqrt (c.mass*a)/8)
    (cone : TrialPlanckPositive d P Q) :
    ∃ ρ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ w ∈ Q, ∀ {f : Amp},
      Amplitude f → (∀ u, Amplitude (weightAmp (labelWeight u) f)) →
      X 2 (toEnergy c f) → xNorm 2 (toEnergy c f - w) ≤ ρ →
      let y := toEnergy c f
      let e := normAmp y ^ 2
      ∃ I : Finset ℕ, I.card ≤ 5 ∧
        (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) ∧
        ‖flux y‖ < e + ∑ i ∈ I, newtonSignedValue d P f L i ∧
        |e + ∑ i ∈ I, newtonSignedValue d P f L i| ≤ min C L := by
  have ha := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  obtain ⟨K,hK,dyads⟩ := newton_signed_dyad_bound d P hP hC hSmall hb hℓ S hFree
  obtain ⟨lo,hlo,hi,hhi,r,hr,range⟩ := newton_energy_range hQ hc
  obtain ⟨s,hs,positive⟩ := cone
  let R := Real.sqrt (c.mass*a)/8
  have hR : 0 < R := div_pos (Real.sqrt_pos.mpr ha) (by norm_num)
  let D := 4*hi/(c.mass*a)*K
  have hD : 0 ≤ D := mul_nonneg (div_nonneg (by positivity) ha.le) hK
  have late := near_dyad_tail (B := hi) hlo ha dyads
  refine ⟨min R (min r s), lt_min hR (lt_min hr hs), hi + 5*D, by positivity, ?_⟩
  filter_upwards [late,positive,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (hi+5*D)]
    with L hRows hCone hL hLarge w hw f hf hfW hE hClose y e
  obtain ⟨hNear,hRest⟩ := le_min_iff.mp hClose
  have hGap := x_sub hE (hX w hw).1
  have hDist := (amplitude_norm_of_X hGap).2.trans hRest
  have hCap : xNorm 2 y ≤ Real.sqrt (c.mass*a)/4 := by
    have ht := xNorm_add_le hGap (hX w hw).1
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add hNear (hX w hw).2).trans_eq (by dsimp only [R]; ring))
  have he := range w hw (amplitude_norm_of_X hE).1 (hDist.trans (min_le_left _ _))
  obtain ⟨I,hCard,hI,hPos,lower⟩ :=
    hCone w hw hf hfW hE hCap (hDist.trans (min_le_right _ _))
  let v := newtonSignedValue d P f L
  have hPos' : 0 < e - ‖flux y‖ + ∑ i ∈ I, v i := hPos.trans_le lower
  refine ⟨I,hCard,hI,by change ‖flux y‖ < e + ∑ i ∈ I, v i; linarith only [hPos'],?_⟩
  have row (i : ℕ) (hi' : i ∈ I) : |v i| ≤ D := by
    have near := (hI i).mp hi'
    obtain ⟨price,scaleBound⟩ := hRows e he i near
    exact (price hL hf hfW hE hCap near.1).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (zero_lt_one.trans_le hL)).mpr scaleBound) hK)
  have sum : |∑ i ∈ I, v i| ≤ 5*D := by
    calc
      _ ≤ ∑ i ∈ I, |v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, D := Finset.sum_le_sum row
      _ = (I.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hD
  rw [min_eq_left hLarge]
  exact (abs_add_le e _).trans (add_le_add ((abs_of_nonneg (sq_nonneg _)).trans_le he.2) sum)

end QG.Scalar.Laboratory
