import QG.Scalar.Fields.Newton.Spin.NewtonSpinScale
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDrift
import QG.Scalar.Fields.Newton.Spin.NewtonSpinTranslate
import QG.Scalar.Fields.Newton.Spin.NewtonSpinMatrix

/-! Exact identity on the left energy cut. Evaluating the polynomial
before removing the right cut controls arbitrary degrees on low inputs. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)

local notation "J" => S.jointEnergy c.hbar 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- On each exponential column the polynomial is the exact image
of the translated, normalized pair through the left projection. -/
theorem newton_spin_evaluation {m n : ℕ} (B : NewtonSpin n →L[ℂ] NewtonSpin m)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {f : Amp} (hf : Amplitude f)
    (hw : ∀ i, Amplitude (weightAmp (labelWeight i) f))
    (P Z : Op H) (A : (l k : ℕ) → NewtonSpin k →L[ℂ] NewtonSpin l)
    (T : ℕ → ℕ → Module.End ℂ (movingEnergyCore J)) :
    let hu := div_pos hL hr
    let hy := line_valid (dilate_valid hu hf) (L/r)
    let X := fun (l : ℕ) {g : Amp} (hg : Amplitude g) =>
      newtonSpinProduct l (newton_indicator_amp hV (dilate_valid hu hg))
    let F := fun {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (l k : ℕ) =>
      ⟪X l hg,A l k (X k hh)⟫_ℂ
    let β := ((r:ℂ)⁻¹)^(m+n)
    let D := fun q => ∑ z ∈ newtonSpinDegree m n q, T z.1 z.2
    let V := (S.displacement (L • f)).trans (S.scaling L)
    (∀ {t : ℝ} (ht : 0 < t) (v : movingEnergyCore (S.jointEnergy t 1)),
      P (Z (S.scaling r v.val)) = P (S.scaling r (β • (newtonSpinSeries S c.hbar ht hV B v +
        newtonSpinSeries S c.hbar ht hV B.adjoint v)))) →
    (∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h),
      ⟪newtonSpinProduct m (newton_indicator_amp hV
          (amplitude_add hy (line_valid (dilate_valid hu hg) r⁻¹))),
        B (newtonSpinProduct n (newton_indicator_amp hV
          (amplitude_add hy (line_valid (dilate_valid hu hh) r⁻¹))))⟫_ℂ =
        ∑ l ∈ Finset.range (m+1), ∑ k ∈ Finset.range (n+1),
          ((r⁻¹:ℝ):ℂ)^(l+k) * F hg hh l k) →
    (∀ l k, ∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : movingEnergyCore J),
      v.val = S.expVec h → ⟪S.expVec g,(T l k v).val⟫_ℂ =
        ((L/r:ℝ):ℂ)^(l+k) * (F hg hh l k + conj (F hh hg l k)) * Complex.exp (pairAmp g h)) →
    ∀ {h : Amp}, Amplitude h → ∀ v : movingEnergyCore J, v.val = S.expVec h →
      P (Z (V v.val)) = P (V ((∑ q ∈ Finset.range (m+n+1), ((L⁻¹:ℝ):ℂ)^q • D q) v).val) := by
  intro hu hy X F β D V project expand entry h hh v hv
  let Q := (S.scaling (L/r)).trans (S.displacement (r • newtonShellLabel f L r))
  have frame (x : H.E) : V x = S.scaling r (Q x) := by
    rw [show Q x = (S.scaling r).symm (V x) from (newton_shell_dilation S hL hr hf x).symm]
    exact ((S.scaling r).apply_symm_apply _).symm
  let w := newtonSpinScale S (h := c.hbar) hu
    ⟨S.displacement (L • f) v.val, newton_spin_drift S c.quantum hf hw L v⟩
  have hwQ : w.val = Q v.val := by
    apply (S.scaling r).injective
    rw [← frame]
    change S.scaling r (S.scaling (L/r) (S.displacement (L • f) v.val)) = _
    rw [S.scaling_compose hr hu, mul_div_cancel₀ _ hr.ne']
    rfl
  have hwExp : w.val = Q (S.expVec h) := hwQ.trans (congrArg Q hv)
  let ht := mul_pos hu c.quantum
  let y := β • (newtonSpinSeries S c.hbar ht hV B w + newtonSpinSeries S c.hbar ht hV B.adjoint w)
  let U := ∑ q ∈ Finset.range (m+n+1), ((L⁻¹:ℝ):ℂ)^q • D q
  have identity : y = Q (U v).val := by
    apply Q.symm.injective
    rw [Q.symm_apply_apply]
    apply eqByTotal S.total
    rintro ⟨g,hg⟩
    change ⟪S.expVec g,Q.symm y⟫_ℂ = _
    rw [← Q.inner_map_eq_flip]
    refine (newton_spin_translate S c.hbar ht hV B hu hr hy hg hh w hwExp).trans ?_
    have full := newton_spin_matrix J m n T v (S.expVec g) (F hg hh) (F hh hg)
      (Complex.exp (pairAmp g h)) L r hL (fun l k => entry l k hg hh v hv)
    dsimp only
    rw [expand hg hh,expand hh hg]
    exact full.symm
  rw [frame, ← hwQ, project ht w, frame]
  exact congrArg (fun x => P (S.scaling r x)) identity

end QG.Scalar.Fields
