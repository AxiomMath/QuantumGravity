import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateAttainedSoftRow
import QG.Scalar.Laboratory.Controls.LabFrameInsertion

/-! The marked filling wave formed from the actual old scalar marker is
a generator of the copy-false canonical span at every eligible date. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators Classical

namespace QG.Scalar.Laboratory

open private appendShellEquiv appendShell_preserving from QG.Scalar.Laboratory.Controls.LabFrameInsertion

/-- Use the actual scalar marker condition and bare product on each of the
three legs. The function of their total momentum carries the normalization. -/
def oneDateMarkerSector (c : Constants) (a : ℝ) (φ : Space3 → ℂ) : Sector 3 := fun p σ =>
  if ∀ i, σ i = sc then
    (∏ i, (Body.marker a false (frequency c (p i)) : ℂ)) * φ (Body.momentum c p)
  else 0

/-- Once the total momentum is restricted, combining the marker and the
attained filling wave gives the literal `Body.sectionWave`. The calculation
tracks every permutation, including those with non-scalar marker spins. -/
theorem oneDate_attained_marker_section {radius : Radius} (p : Body.Calibration radius)
    {α : ℝ} (hα : α ≤ 1) : ∀ᶠ a : ℝ in atTop,
    ∀ {c : Constants} (x : Realized c) {n : ℕ} (f : Sector n)
      (φ : Space3 → ℂ) (ζ : ℂ),
      (∀ q, φ q ≠ 0 → ‖q‖ ≤ a ^ (-7 / 8 : ℝ)) →
      (∀ᵐ k ∂volume, ∀ σ, f k σ ≠ 0 →
        (∀ l, frequency c (k l) ∈ Body.filling a) ∧
        |Body.energy c k - oneDatePrefilterScale p a ^ 4 / a| < a ^ (-1 + α) ∧
        ‖Body.momentum c k‖ < a ^ (-1 + α)) →
      ζ • symmetrize (addSlot f (oneDateMarkerSector c a φ)) =ᵐ[volume]
        Body.sectionWave p x a false false (Icc (a-1) (a+1))
          (fun q k σ => (ζ / ((n+3).factorial : ℂ)) * f k σ * φ q) := by
  filter_upwards [oneDate_attained_soft_row p hα] with a hRow
  intro c x n f φ ζ hφ hF
  let e := appendShellEquiv n 3
  have hF' : ∀ᵐ k : Shell (n+3) ∂volume, ∀ σ,
      f (fun i => k (Fin.castAdd 3 i)) σ ≠ 0 →
        (∀ l, frequency c (k (Fin.castAdd 3 l)) ∈ Body.filling a) ∧
        |Body.energy c (fun i => k (Fin.castAdd 3 i)) - oneDatePrefilterScale p a ^ 4 / a| < a ^ (-1 + α) ∧
        ‖Body.momentum c (fun i => k (Fin.castAdd 3 i))‖ < a ^ (-1 + α) :=
    ((appendShell_preserving n 3).symm e).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell 3)))).ae hF)
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Fin (n+3)) =>
      (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae hF'] with k hk
  funext σ
  change ζ * symmetrize (addSlot f (oneDateMarkerSector c a φ)) k σ = _
  rw [symmetrize, Finset.sum_div, Finset.mul_sum]
  unfold Body.sectionWave
  apply Finset.sum_congr rfl
  intro π _
  simp only [Complex.ofReal_prod]
  let v : Shell n := fun i => k (π (Fin.castAdd 3 i))
  let w : Shell 3 := fun i => k (π (Fin.natAdd n i))
  let s : Spins n := fun i => σ (π (Fin.castAdd 3 i))
  let t : Spins 3 := fun i => σ (π (Fin.natAdd n i))
  let q := Body.momentum c w
  change ζ * (f v s * oneDateMarkerSector c a φ w t / ((n+3).factorial : ℂ)) =
    if (∀ i, t i = sc) ∧ Body.row p c a false false q v s ∧
      Body.price p c a false v ∈ Icc (a-1) (a+1) then
      (∏ i, (Body.marker a false (frequency c (w i)) : ℂ)) *
        ((ζ / ((n+3).factorial : ℂ)) * f v s * φ q) else 0
  by_cases hs : ∀ i, t i = sc
  · rw [oneDateMarkerSector, ite_eq_left hs]
    by_cases hf : f v s = 0
    · simp [hf]
    by_cases hp : φ q = 0
    · change φ (Body.momentum c w) = 0 at hp
      simp [hp, q]
    obtain ⟨hFill, hE, hP⟩ := hk π s hf
    have h := hRow q v s hFill hE hP (hφ q hp)
    rw [ite_eq_left ⟨hs, h.1, h.2⟩]
    change ζ * (f v s * ((∏ i, (Body.marker a false (frequency c (w i)) : ℂ)) * φ q) /
      ((n+3).factorial : ℂ)) = _
    ring
  · simp [oneDateMarkerSector, hs]

/-- The exact marked single-sector synthesis belongs to the registered
copy-false window at the same fourth-power date. -/
theorem oneDate_attained_marker_span {radius : Radius} (p : Body.Calibration radius)
    {α : ℝ} (hα : α ≤ 1) : ∀ᶠ a : ℝ in atTop,
    ∀ {c : Constants} (x : Realized c) {m first n : ℕ} (_ha : a = (m : ℝ)^4) (_hm : first ≤ m)
      (f : Sector n) (φ : Space3 → ℂ) (ζ : ℂ) (v : x.H.E),
      (∀ q, φ q ≠ 0 → ‖q‖ ≤ a ^ (-7 / 8 : ℝ)) →
      (∀ᵐ k ∂volume, ∀ σ, f k σ ≠ 0 →
        (∀ l, frequency c (k l) ∈ Body.filling a) ∧
        |Body.energy c k - oneDatePrefilterScale p a ^ 4 / a| < a ^ (-1 + α) ∧
        ‖Body.momentum c k‖ < a ^ (-1 + α)) →
      (∀ j, j ≠ n+3 → x.F.wave j v =ᵐ[volume] 0) →
      x.F.wave (n+3) v =ᵐ[volume] ζ • symmetrize (addSlot f (oneDateMarkerSector c a φ)) →
      v ∈ Body.spanAt p x first false (Icc (a-1) (a+1)) := by
  filter_upwards [oneDate_attained_marker_section p hα] with a hSection
  intro c x m first n ha hm f φ ζ v hφ hF hZero hWave
  exact subset_closure (Submodule.subset_span
    ⟨m, hm, n, (fun q k σ => (ζ / ((n+3).factorial : ℂ)) * f k σ * φ q), false, hZero,
      ha ▸ hWave.trans (hSection x f φ ζ hφ hF)⟩)

end QG.Scalar.Laboratory
