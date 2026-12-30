import QG.Scalar.Measurements.Survey.Rim.PilotRimInverse
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Differentiation of the smooth weighted amplitudes used in the rim inverse. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open Filter Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem rimCost_iteratedLinear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} {t : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f t) :
    iteratedDeriv n (fun s => L (f s)) t = L (iteratedDeriv n f t) := by
  change iteratedDeriv n (L ∘ f) t = _
  unfold iteratedDeriv
  rw [L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

private theorem rimCost_iteratedSub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    iteratedDeriv n (fun s => f s - g s) t = iteratedDeriv n f t - iteratedDeriv n g t := by
  change iteratedDeriv n (f - g) t = _
  simpa only [iteratedDerivWithin_univ] using
    iteratedDerivWithin_sub (Set.mem_univ t) uniqueDiffOn_univ hf hg

private theorem rimCost_applicationBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    {A : ℝ → E →L[ℝ] F} {p : ℝ → E}
    (hA : ContDiffOn ℝ ∞ A U) (hp : ContDiffOn ℝ ∞ p U)
    (n : ℕ) {B : ℝ}
    (hB : ∀ i j : ℕ, i+j = n → ‖iteratedDeriv i A t (iteratedDeriv j p t)‖ ≤ B) :
    ‖iteratedDeriv n (fun s => A s (p s)) t‖ ≤ 2^n * B := by
  induction n generalizing A p with
  | zero => simpa using hB 0 0 rfl
  | succ n ih =>
    have hA' : ContDiffOn ℝ ∞ (deriv A) U := hA.deriv_of_isOpen hU le_rfl
    have hp' : ContDiffOn ℝ ∞ (deriv p) U := hp.deriv_of_isOpen hU le_rfl
    let f := fun s => deriv A s (p s)
    let g := fun s => A s (deriv p s)
    have hF : ContDiffOn ℝ ∞ f U := hA'.clm_apply hp
    have hG : ContDiffOn ℝ ∞ g U := hA.clm_apply hp'
    have hRule : deriv (fun s => A s (p s)) =ᶠ[𝓝 t] f + g := by
      filter_upwards [hU.mem_nhds ht] with s hs
      have dA := ((hA.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      have dp := ((hp.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      exact (dA.clm_apply dp).deriv
    have hFBound : ‖iteratedDeriv n f t‖ ≤ 2^n * B :=
      ih hA' hp (fun i j hij => by
        rw [← iteratedDeriv_succ']
        exact hB (i+1) j (by omega))
    have hGBound : ‖iteratedDeriv n g t‖ ≤ 2^n * B :=
      ih hA hp' (fun i j hij => by
        rw [← iteratedDeriv_succ']
        exact hB i (j+1) (by omega))
    rw [iteratedDeriv_succ', hRule.iteratedDeriv_eq n,
      iteratedDeriv_add ((hF.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        ((hG.contDiffAt (hU.mem_nhds ht)).of_le (by simp))]
    calc
      _ ≤ ‖iteratedDeriv n f t‖ + ‖iteratedDeriv n g t‖ := norm_add_le _ _
      _ ≤ 2^n * B + 2^n * B := add_le_add hFBound hGBound
      _ = _ := by rw [pow_succ]; ring

/-- All time derivatives of a weighted path are represented by single smooth amplitudes. -/
private theorem rimCost_coordinateJets {a b : ℝ} {g : ℝ → Amp}
    (hg : ∀ t ∈ Ioo a b, SmoothEnergy (g t))
    (hd : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ g) (Ioo a b)) :
    ∃ w : ℕ → ℝ → Amp, w 0 = g ∧ (∀ r t, t ∈ Ioo a b → SmoothEnergy (w r t)) ∧
      ∀ r m t, t ∈ Ioo a b → coordinates m (w r t) = iteratedDeriv r (coordinates m ∘ g) t := by
  let I := Ioo a b
  have hOpen : IsOpen I := isOpen_Ioo
  let Path := {p : ℝ → Amp // (∀ t ∈ I, SmoothEnergy (p t)) ∧
    ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ p) I}
  choose d hSmooth hReg hDeriv using fun p : Path =>
    pilotRimInverse_coordinateDerivative p.val p.property.1 p.property.2
  let derivative (p : Path) : Path := ⟨d p, hSmooth p, hReg p⟩
  let paths (n : ℕ) : Path := Nat.rec ⟨g, hg, hd⟩ (fun _ p => derivative p) n
  refine ⟨fun n => (paths n).val, rfl, fun r => (paths r).property.1, ?_⟩
  intro r m t ht
  induction r generalizing t with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ r ih =>
    have hEq : (coordinates m ∘ (paths r).val) =ᶠ[𝓝 t] iteratedDeriv r (coordinates m ∘ g) := by
      filter_upwards [hOpen.mem_nhds ht] with s hs
      exact ih s hs
    rw [iteratedDeriv_succ]
    exact ((hDeriv (paths r) m t ht).congr_of_eventuallyEq hEq.symm).deriv.symm

end QG.Scalar.Measurements.Stations
