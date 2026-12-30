import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingGenerator
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingWeyl
import QG.Scalar.Fields.Returns.Closing.RareReturnWord
import QG.Spectral.SparseDisplacement
import QG.Cutoffs.Differentiate

/-! A signed installed Weyl increment on the comoving free-energy graph. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false

/-- Integrating the actual comoving generator over a bounded signed kick gives
a linear increment at every fixed ordinary free-energy order. -/
theorem response_comoving_increment {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ 1 →
      ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → 0 ≤ M → ∀ {v : x.H.E},
      x.F.energy.graphBound ((m : ℝ) + 1/2) v (R^((m : ℝ) + 1/2) * M) →
      x.F.energy.graphBound (m+1 : ℕ) v (R^(m+1) * M) →
      let U := QG.Scalar.Dynamics.Einstein.cutEntry x L
      x.F.energy.graphBound m
        (U.symm (w.W (t • dilate L (amplitude c.hbar z)) (U v) - U v))
        (C * |t| * Real.sqrt R * R^m * M) := by
  obtain ⟨D, hD, hGenerator⟩ := response_comoving_generator w hx hF z m
  obtain ⟨K, hK, hWeyl⟩ := response_comoving_weyl w A S B hx hF z m
  have hK₀ := zero_le_one.trans hK
  refine ⟨K*D, mul_nonneg hK₀ hD, ?_⟩
  filter_upwards [hGenerator, hWeyl] with L hGen hAction
  intro t ht R M hR hRL hM v hHalf hFull U
  have hLp := (zero_lt_one.trans_le hR).trans_le hRL
  let f := dilate L (amplitude c.hbar z)
  let g := t • f
  have hg : Amplitude g := line_valid (dilate_valid hLp (amplitude_valid c.quantum z)) t
  obtain ⟨a, ha, q, hq, hqn⟩ := hGen t hR hRL hM hHalf hFull
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  apply graphBound_of_displacementPowerCuts E hE (Nat.cast_nonneg m)
  intro n _
  let T := displacementPowerCut E m n
  let P := T.comp (unitaryOp U.symm)
  let W (s : ℝ) := w.W (s • g)
  let F (s : ℝ) := P (W s (U v))
  let dF (s : ℝ) := P (Complex.I • W s (U a))
  have hDer (s : ℝ) : HasDerivAt F (dF s) s :=
    Cutoffs.fixedDerivative P (stoneAlong (w.physical g hg) ha s).2
  have hNorm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖dF s‖ ≤ (K*D) * |t| * Real.sqrt R * R^m * M := by
    have hst : |s*t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans ht
    have hProp : E.graphBound m (U.symm (W s (U a))) (K * ‖q‖) := by
      simpa only [W, g, smul_smul] using hAction (s*t) hst hq
    obtain ⟨p, hp, hpn⟩ := hProp
    change ‖T (U.symm (Complex.I • W s (U a)))‖ ≤ _
    rw [map_smul, map_smul, norm_smul, Complex.norm_I, one_mul]
    calc
      _ ≤ K * ‖q‖ := (displacementPowerCut_norm_le E hE (Nat.cast_nonneg m) n hp).trans hpn
      _ ≤ K * (D * |t| * Real.sqrt R * R^m * M) :=
        mul_le_mul_of_nonneg_left hqn hK₀
      _ = _ := by ring
  have hBound := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := dF)
    (fun s _ => (hDer s).hasDerivWithinAt) (fun s hs => hNorm s ⟨hs.1, hs.2.le⟩)
  have hZero : w.W ((0 : ℝ) • g) (U v) = U v := fieldLine_zero w hg _
  change ‖T (U.symm (w.W ((1 : ℝ) • g) (U v))) -
    T (U.symm (w.W ((0 : ℝ) • g) (U v)))‖ ≤ _ at hBound
  simpa only [one_smul, hZero, ← map_sub] using hBound

end QG.Scalar.Fields
