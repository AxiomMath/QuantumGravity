import QG.Scalar.Fields.Returns.Closing.RareReturnInstalledFactors

/-! Reading a local rotation remainder through the actual outer factor order. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

private theorem particleCut_fixed_of_wave {H : Hilbert} (S : Sectors H) {N : ℕ}
    {v : H.E} (hv : ∀ n, N < n → S.wave n v =ᵐ[volume] 0) : particleCut S N v = v := by
  apply S.ext
  intro n
  by_cases hn : n ≤ N
  · simpa only [ite_eq_left hn] using particleCut_wave S N n v
  · exact ((particleCut_wave S N n v).trans
      (EventuallyEq.of_eq (ite_eq_right hn))).trans (hv n (lt_of_not_ge hn)).symm

/-- The construction places the local rotation before the outer factor in `regular`. The
outer factor fixes the retained columns. Only the local rotation remainder traverses it
before the radial spectral identification. -/
theorem rareReturn_mapDefect_of_outer_rotation {c : Constants} {x : Realized c} {f : Factors x}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hLow : Canonical.NewSupports f) (Z₀ Qₒ : Unitary x.H x.H)
    (hRegular : f.regular = Z₀.trans Qₒ)
    (hOuter : ∀ u, Qₒ (particleCut S 4 u) = particleCut S 4 u)
    (L : ℝ) {v k e : x.H.E}
    (hv : ∀ n, 2 < n → S.wave n v =ᵐ[volume] 0)
    (hk : ∀ n, 4 < n → S.wave n k =ᵐ[volume] 0)
    (hPlace : f.placement v = v) (hRotation : Z₀ v = v + k + e) :
    rareReturn_mapDefect x L v - (x.F.scaling L).symm k =
      (x.F.scaling L).symm (f.radial (v + k) - (v + k)) +
        (x.F.scaling L).symm (f.radial (Qₒ e)) := by
  have hv₄ := particleCut_fixed_of_wave S (N := 4) (fun n hn => hv n (by omega))
  have hk₄ := particleCut_fixed_of_wave S hk
  have hv' := hOuter v
  have hk' := hOuter k
  rw [hv₄] at hv'
  rw [hk₄] at hk'
  rw [rareReturn_low_map_defect S hF hAssigned hLow L hv, hPlace, hRegular,
    LinearIsometryEquiv.trans_apply, hRotation]
  simp only [map_add, map_sub, hv', hk']
  abel

/-- On an opening single the radial factor fixes the retained single.
The lower comparison therefore acts only on the retained gap pair. -/
theorem rareReturn_singleDefect_of_outer_rotation {c : Constants} {x : Realized c} {f : Factors x}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hLow : Canonical.NewSupports f) (Z₀ Qₒ : Unitary x.H x.H)
    (hRegular : f.regular = Z₀.trans Qₒ)
    (hOuter : ∀ u, Qₒ (particleCut S 4 u) = particleCut S 4 u)
    (L : ℝ) {a g e : x.H.E}
    (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hg : ∀ n, n ≠ 2 → S.wave n g =ᵐ[volume] 0)
    (hPlace : f.placement a = a) (hRadial : f.radial a = a)
    (hRotation : Z₀ a = a + g + e) :
    rareReturn_mapDefect x L a - (x.F.scaling L).symm g =
      (x.F.scaling L).symm (f.radial g - g) + (x.F.scaling L).symm (f.radial (Qₒ e)) := by
  rw [rareReturn_mapDefect_of_outer_rotation S hF hAssigned hLow Z₀ Qₒ hRegular hOuter L
    (fun n hn => ha n (by omega)) (fun n hn => hg n (by omega)) hPlace hRotation,
    map_add, hRadial, add_sub_add_left_eq_sub]

/-- On the bare shear pair the lower comparison acts on that pair, and
the untouched first-order local rotation remainder traverses both factors. -/
theorem rareReturn_pairDefect_of_outer_rotation {c : Constants} {x : Realized c} {f : Factors x}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hLow : Canonical.NewSupports f) (Z₀ Qₒ : Unitary x.H x.H)
    (hRegular : f.regular = Z₀.trans Qₒ)
    (hOuter : ∀ u, Qₒ (particleCut S 4 u) = particleCut S 4 u)
    (L : ℝ) {b e : x.H.E} (hb : ∀ n, n ≠ 2 → S.wave n b =ᵐ[volume] 0)
    (hPlace : f.placement b = b) (hRotation : Z₀ b = b + e) :
    rareReturn_mapDefect x L b =
      (x.F.scaling L).symm (f.radial b - b) + (x.F.scaling L).symm (f.radial (Qₒ e)) := by
  have h := rareReturn_mapDefect_of_outer_rotation S hF hAssigned hLow Z₀ Qₒ hRegular hOuter L
    (v := b) (k := 0) (e := e) (fun n hn => hb n (by omega)) (fun n _ => wave_zero S n)
    hPlace (by simpa only [add_zero] using hRotation)
  simpa only [map_zero, sub_zero, add_zero] using h

end QG.Scalar.Fields
