import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSingle
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSum

/-! Put the terminal join in divided coordinates before expanding the
marked column. Its test factor includes the three-dimensional transfer
Jacobian and the ninth power from the ordered output duality. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.HardShift Fields

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private spaceDilation_average_change from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDilation

def softMarkExit (a : ℝ) (ρ : Equiv.Perm (Fin 3)) (x : Shell 1 × Shell 2) : Shell 3 :=
  Fin.append (a • x.2) (a^6 • x.1) ∘ ρ

def softMarkPoint (a : ℝ) (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4))
    (x : Shell 1 × Shell 2) (p : Space3) : Shell 4 :=
  fastTreeDaughters (softMarkExit a ρ x) (a • p) ∘ η

def softMarkOuter (c : Constants) (D : RareGapCut) (Y : SoftMarkArrow) (j : ℕ)
    (a s χ : ℝ) (q p : Space3) : ℂ :=
  (χ : ℂ) * (a : ℂ)^12 * (cis (s * (‖q‖ - (‖p‖ + ‖q-p‖))) * Y.value c D j 1 (p,q-p))

def softMarkProbe (c : Constants) (B d : ℝ) (i : Fin 2) (l : Spins 4) (h : Spins 2)
    (v : Shell 3 → ℂ) (w : ℂ) (y : Shell 4) (z : Sample) : ℂ :=
  w * (softMarkEntryFactor c B d (softMarkSlot c y) i l h z * v (softMarkLegs c y i z))

/-- The fixed spin integral of one join and one marked raising. -/
def SoftMarkJoined (c : Constants) (D : RareGapCut) (B : ℝ) (a s d : ℕ → ℝ)
    (Y : SoftMarkArrow) (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4))
    (χ : Shell 1 × Shell 2 → ℝ) (i : Fin 2) (l : Spins 4) (h : Spins 2)
    (v : ℕ → Shell 3 → ℂ) : Prop :=
  SoftMarkSum (fun j x p => softMarkSlot c (softMarkPoint (a j) ρ η x p))
    (fun j x p z => softMarkProbe c B (d j) i l h (v j)
      (softMarkOuter c D Y j (a j) (s j) (χ x) (softMarkExit (a j) ρ x 0) (a j • p))
      (softMarkPoint (a j) ρ η x p) z)

variable {c : Constants} {D : RareGapCut} {B : ℝ} {a s d r : ℕ → ℝ}
  {Y : SoftMarkArrow} {ρ : Equiv.Perm (Fin 3)} {η : Equiv.Perm (Fin 4)}
  {χ : Shell 1 × Shell 2 → ℝ} {i : Fin 2} {l : Spins 4} {h : Spins 2}

theorem softMarkPoint_quasi {t : ℝ} (ht : 0 < t) (ρ : Equiv.Perm (Fin 3))
    (η : Equiv.Perm (Fin 4)) :
    Measure.QuasiMeasurePreserving (Function.uncurry (softMarkPoint t ρ η)) volume volume := by
  have hscale : Measure.QuasiMeasurePreserving
      (fun x : Shell 1 × Shell 2 => (t^6 • x.1,t • x.2)) volume volume :=
    QuasiMeasurePreserving.prodMap
      (Measure.quasiMeasurePreserving_smul _ (pow_ne_zero _ ht.ne'))
      (Measure.quasiMeasurePreserving_smul _ ht.ne')
  have hexit : Measure.QuasiMeasurePreserving (softMarkExit t ρ) volume volume :=
    (shell_perm_preserving ρ).quasiMeasurePreserving.comp
      ((append_swap_volume_preserving 2 1).quasiMeasurePreserving.comp hscale)
  have he : Measure.QuasiMeasurePreserving
      (fun x : Shell 3 × Space3 => fastTreeDaughters x.1 x.2) volume volume := by
    simp_rw [← fastTreeChart_symm 2]
    exact ((fastTreeChart_preserving 2).symm _).quasiMeasurePreserving
  exact (shell_perm_preserving η).quasiMeasurePreserving.comp (he.comp
    (QuasiMeasurePreserving.prodMap hexit
      (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) ht.ne')))

theorem SoftMarkJoined.span {U : ℕ → Sector 2}
    (hterm : ∀ (X : SoftMarkArrow) (π : Equiv.Perm (Fin 3)) (m : Spins 2)
      (σ : Equiv.Perm (Fin 2)), SoftMarkJoined c D B a s d Y ρ η χ i l h
        (softMarkPerm π (softMarkSplit c D X r (softMarkStart U m σ))))
    {v : ℕ → Shell 3 → ℂ} (hv : v ∈ softMarkOneSpan c D r U) :
    SoftMarkJoined c D B a s d Y ρ η χ i l h v := by
  unfold softMarkOneSpan at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨X,π,m,σ,rfl⟩ := softMark_single_split hw
    exact hterm X π m σ
  | zero =>
    unfold SoftMarkJoined
    simp only [softMarkProbe,Pi.zero_apply,mul_zero]
    exact SoftMarkSum.zero _
  | add u v _ _ hu hv =>
    unfold SoftMarkJoined at *
    simpa only [softMarkProbe,Pi.add_apply,mul_add] using hu.add hv
  | smul z u _ hu =>
    unfold SoftMarkJoined at *
    refine (hu.const_mul z).congr (.of_forall fun _ => rfl) ?_
    exact .of_forall fun j => funext fun x => funext fun p => funext fun w => by
      simp only [softMarkProbe,Pi.smul_apply,smul_eq_mul]
      ring

/-- Dilation of the last join is an exact identity even before the
column is replaced by its sampled representative. -/
theorem softMark_outer_integral (c : Constants) (D : RareGapCut) (Y : SoftMarkArrow)
    (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4)) (j : ℕ) {s : ℕ → ℝ}
    {t : ℝ} (ht : 0 < t) (V : ℕ → Shell 4 → ℂ) (x : Shell 1 × Shell 2) :
    (∫ p, softMarkOuter c D Y j t (s j) 1 (softMarkExit t ρ x 0) (t • p) *
      V j (softMarkPoint t ρ η x p)) =
    (t : ℂ)^9 * softMarkPerm ρ (softMarkJoin c D Y s (softMarkPerm η V)) j
      (Fin.append (t • x.2) (t^6 • x.1)) := by
  let q := softMarkExit t ρ x
  let G (p : Space3) := cis (s j * (‖q 0‖ - (‖p‖ + ‖q 0 - p‖))) *
    (Y.value c D j 1 (p,q 0-p) * V j (fastTreeDaughters q p ∘ η))
  have hG : (∫ p, G p) = (t : ℂ)^3 * ∫ p, G (t • p) := by
    rw [← integral_const_mul]
    simpa only [Complex.real_smul,Complex.ofReal_pow] using
      (spaceDilation_average_change G ht).symm
  change _ = (t : ℂ)^9 * ∫ p, G p
  rw [hG,← mul_assoc,← pow_add,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  simp only [softMarkOuter,softMarkPoint,G,q,Complex.ofReal_one,one_mul,mul_assoc]

end QG.Scalar.Scattering
