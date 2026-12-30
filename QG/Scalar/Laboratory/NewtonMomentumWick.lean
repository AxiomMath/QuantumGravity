import QG.Scalar.Fields.Newton.Activation.NewtonDyadicNormalization
import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Laboratory.NewtonMomentumBands

/-! Newton opening on the selected joint band from the actual Wick
values. The signed scalar comparison is local to one near radius. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral Fields
open Canonical.CellRegion (scale)
open private gram_band_power from QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀) (S : Sectors x.H) (Z : Unitary x.H x.H)

/-- Test the scalar on one active scale using the physical Taylor
values and the two Gram values at each of the actual lower edges.
The target remainder is in physical energy units. -/
def NewtonWickCentre (f : Amp) (L q η : ℝ) : Prop :=
  let e := normAmp (toEnergy c f)^2
  ∀ i : ℕ, L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e) →
    let w := newtonDyadWick d a b ℓ f L i
    (newtonGramValue d A f L i ≠ 0 → ∀ t, t = 1 ∨ t = 2 → |(w t).1| ≤ (P.b₀*a^3)/2) ∧
    |newtonDyadValue d P f L i w - AnnularFrame.chi (L*e/(c.mass*a)/scale i)^2 * (q - e)| ≤ η

/-- The two remaining tests concern one centre and the incident
projection in its frame. The centre precedes both tests. -/
def NewtonMomentumWick (energy : Label → ℝ) : Prop :=
  ∀ p : Test, HasCompactSupport p → p ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
    let z := α • momentumPulse p
    ∃ Q : Set Amp, (∀ q ∈ Q, Amplitude q ∧ 0 < normAmp q) ∧ IsCompact (ampLp '' Q) ∧
      ∃ θ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∃ f : Amp,
        Amplitude f ∧ (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧
        Amplitude (toEnergy c f) ∧ (∃ q ∈ Q, normAmp (toEnergy c f - q) ≤ η) ∧
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) ∧
        normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) ∧
        NewtonWickCentre d P f L (energy z) η ∧
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let W := ((S.displacement (L • amplitude c.hbar z)).trans (S.scaling L)).trans Z
        let E := S.jointEnergy c.hbar 1
        ∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
          let u := U.symm (W v)
          ‖u - E.P (Iic (L^(1/256:ℝ))) u‖ ≤ L^(-(7/8):ℝ)

variable {P S Z}

private theorem wick_sum {e a L η q : ℝ} (ha : 0 < a) (hL : 2*a ≤ L*e)
    (hη : 0 ≤ η) (g : ℕ → ℝ) (I : Finset ℕ) (hI : I.card ≤ 5)
    (hi : ∀ i, i ∈ I ↔ L*e/4 ≤ a*scale i ∧ a*scale i ≤ 4*(L*e))
    (h : ∀ i ∈ I, |g i - AnnularFrame.chi (L*e/a/scale i)^2 * (q - e)| ≤ η) :
    |e + ∑ i ∈ I, g i - q| ≤ 5*η := by
  let t (i : ℕ) := AnnularFrame.chi (L*e/a/scale i)^2 * (q - e)
  have hT : ∑ i ∈ I, t i = q - e := by
    unfold t
    rw [← Finset.sum_mul, newton_near_partition ha hL I hi, one_mul]
  have hEq : e + ∑ i ∈ I, g i - q = ∑ i ∈ I, (g i - t i) := by
    rw [Finset.sum_sub_distrib, hT]; ring
  rw [hEq]
  calc
    _ ≤ ∑ i ∈ I, |g i - t i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, η := Finset.sum_le_sum h
    _ = (I.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hη

/-- The field estimate supplies all six columns, including both count and energy windows,
with the same physical Wick values as the scalar test. -/
theorem NewtonMomentumWick.columns (hFree : x.F = S.fock c.hbar)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    (D : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    {energy : Label → ℝ} (test : NewtonMomentumWick d P S Z energy) :
    NewtonMomentumColumns d P S Z energy := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have ha := mul_pos hm A.a_pos
  have hPower := gram_band_power (S.joint_nonnegative c.quantum zero_le_one)
    (p := 16) (q := 31/256) (by norm_num) (by norm_num)
  intro p hc hn
  filter_upwards [test p hc hn] with α hα
  intro z
  obtain ⟨Q,hQ,compact,θ,hθ,fit⟩ := hα
  obtain ⟨ρ,hρ,wick⟩ := newton_wick_dyad d P S hFree hCost hQ compact
  obtain ⟨e₀,he₀,_,_,r,hr,range⟩ := newton_energy_range hQ compact
  refine ⟨Q,hQ,compact,θ,hθ,?_⟩
  intro η hη
  let ε := min (η/5) (min ρ r)
  have hε : 0 < ε := lt_min (by positivity) (lt_min hρ hr)
  have hεη : 5 * ε ≤ η := by linarith only [show ε ≤ η/5 from min_le_left _ _]
  filter_upwards [fit ε hε, wick, hPower, eventually_ge_atTop (2*(c.mass*a)/e₀),
    eventually_gt_atTop (0:ℝ)] with L hFit hWick hPow hL hL₀
  obtain ⟨f,hf,hfw,hE,⟨q,hq,hClose⟩,h₁₇,h₂,centre,frame⟩ := hFit
  let e := normAmp (toEnergy c f)^2
  let values := newtonDyadWick d a b ℓ f L
  let g := fun i => newtonDyadValue d P f L i (values i)
  have hClose' : normAmp (toEnergy c f - q) ≤ min ρ r := hClose.trans (min_le_right _ _)
  have he : e₀ ≤ e := (range q hq hE (hClose'.trans (min_le_right _ _))).1
  have hLarge : 2*(c.mass*a) ≤ L*e := ((div_le_iff₀ he₀).mp hL).trans
    (mul_le_mul_of_nonneg_left he hL₀.le)
  obtain ⟨I,hI,hi,_⟩ := newton_far_shell D (mul_pos hL₀ (he₀.trans_le he))
  have hSum := wick_sum (q := energy z) ha hLarge hε.le g I hI hi
    (fun i h => (centre i ((hi i).mp h)).2)
  refine ⟨e + ∑ i ∈ I, g i,hSum.trans hεη,f,values,hf,hfw,hE,
    ⟨q,hq,hClose.trans (by linarith only [hε,hεη])⟩,h₁₇,h₂,frame,?_⟩
  intro J _ hj
  have hSame : I = J := Finset.ext fun i => (hi i).trans (hj i).symm
  subst J
  refine ⟨rfl,?_⟩
  intro i h w hw hwN
  have hNear := (hi i).mp h
  exact hWick q hq hE (hClose'.trans (min_le_left _ _)) hf hfw h₁₇ i hNear
    (centre i hNear).1 (NewtonWeight.joint.free (c := c) (S := S) (by norm_num) (hPow hw hwN))

end QG.Scalar.Laboratory
