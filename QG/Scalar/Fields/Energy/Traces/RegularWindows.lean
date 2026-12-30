import QG.Canonical.BlackHoles.RegularEnergy
import QG.Scalar.Fields.Operators.PlateauFit
import QG.Scalar.Fields.Energy.Traces.RegularClips
import QG.Scalar.Fields.Occupation.SelectorWeight

/-! Regular windows on the installed sectors with the supplied operator seeds. -/

noncomputable section
open Filter NormedSpace

namespace QG.Scalar.Fields
open ScalarModel BH Boson

private theorem sandwich_norm_le {H : Hilbert} {T : Op H} (hT : ‖T‖ ≤ 1) (D : Op H) :
    ‖T * D * T‖ ≤ ‖D‖ := by
  calc
    _ ≤ ‖T * D‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ (‖T‖ * ‖D‖) * ‖T‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖D‖) * 1 := by gcongr
    _ = _ := by simp

/-- Assemble the regular windows with the active-energy and number spectra of the installed
realization. The fit, correction and fraction use the two-sided sandwiches of their seeds. -/
theorem regularWindows {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (b : Guard.Cut x s J) (hw : b.w = selectorWeight) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (energy counts : Plateau) (K D Z : ℕ → Op x.H)
    (hK : ∀ j, IsSelfAdjoint (K j)) (hD : ∀ j, IsSelfAdjoint (D j)) (hZ : ∀ j, IsSelfAdjoint (Z j))
    (hsmall : subpower atTop r (fun j => ‖D j‖) 0) :
    ∃ W : Canonical.BH.Windows b,
      W.activeEnergy = (fun j => (activeObservable c (s.band j) (r j)).spectral S) ∧
      W.energy = energy ∧ W.counts = counts ∧
      W.clip = (fun j => regularClip (selectorWeight (r j))) ∧ W.ξ = regularWide ∧
      ∀ j,
        let T := W.energy.window (W.activeEnergy j) j 1
        let U := W.counts.window x.F.number j ((r j) ^ 2)
        (W.fit j).operator = everywhere (T * K j * T) ∧
          W.correction j = T * D j * T ∧ W.Z j = U * Z j * U ∧
          ∀ t : ℝ, ∀ v : x.H.E, (W.fit j).bounded (fun e => cis (t * e)) v =
            exp (((t : ℂ) * Complex.I) • (T * K j * T)) v := by
  let active := fun j => (activeObservable c (s.band j) (r j)).spectral S
  let T := fun j => energy.window (active j) j 1
  let U := fun j => counts.window x.F.number j ((r j) ^ 2)
  have hfit (j : ℕ) :
      ∃ F : Spectrum x.H, F.operator = everywhere (T j * K j * T j) ∧
        bothSides (T j) (T j * K j * T j) ∧
        ∀ t : ℝ, ∀ v : x.H.E, F.bounded (fun e => cis (t * e)) v =
          exp (((t : ℂ) * Complex.I) • (T j * K j * T j)) v :=
    plateauFit energy (active j) j 1 (K j) (hK j)
  choose fit hGraph hBoth hPhase using hfit
  let W : Canonical.BH.Windows b :=
    { activeEnergy := active
      low := active_diagonal S hF s
      energy := energy
      counts := counts
      fit := fit
      correction j := T j * D j * T j
      Z j := U j * Z j * U j
      main j _ := ⟨⟨_, hGraph j, hBoth j⟩, ⟨D j, hD j, rfl⟩⟩
      small := by
        intro ε hε
        filter_upwards [hsmall ε hε] with j hj
        rw [abs_of_nonneg (norm_nonneg _)] at hj ⊢
        have hT := (plateauWindow_spec energy (active j) j 1).2.2.1
        exact (sandwich_norm_le hT (D j)).trans hj
      fraction j := ⟨(hZ j).conjugate_self (plateauWindow_spec counts x.F.number j ((r j) ^ 2)).1,
        fun _ => ⟨Z j, hZ j, rfl⟩⟩
      clip j := regularClip (selectorWeight (r j))
      bounded := by
        intro j _
        rw [hw]
        exact regularClip_spec _ ((by norm_num : (2 : ℝ) ≤ 3).trans (selectorWeight_lower _))
      ξ := regularWide
      wide := regularWide_spec }
  exact ⟨W, rfl, rfl, rfl, rfl, rfl, fun j => ⟨hGraph j, rfl, rfl, hPhase j⟩⟩

end QG.Scalar.Fields
