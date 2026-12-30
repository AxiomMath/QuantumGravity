import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleProjection
import QG.Canonical.FactorBounds

/-! The initial-slab graph from its physical count core and the exact
outer-factor consumer for the reached radial registration. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c}

/-- The exact joint cut preserves the fixed laboratory energy ceiling;
strong count exhaustion closes the zero column on the whole window. -/
theorem rareReturn_outer_closed_kernel_of_count_core (G : Spectrum x.H) {d : ℝ}
    (hCore : ∀ n (u : x.H.E), boundedEnergy x d u → finiteCount x n u → Graph G.operator u 0)
    {v : x.H.E} (hv : boundedEnergy x d v) : Graph G.operator v 0 := by
  let P := x.F.energy.P (Iic d)
  let u (n : ℕ) : x.H.E := compressionInput x d n v
  have hLim : Tendsto u atTop (𝓝 v) :=
    (show P v = v from hv) ▸ ((P.continuous.tendsto v).comp (spectrum_Iic_tendsto x.F.number v))
  apply rareReturn_outer_generator_zero_of_limits (gCut := fun _ => 0) hLim
  · exact Eventually.of_forall (fun n => hCore n (u n) (compressionInput_energy d n v)
      (compressionInput_count d n v))
  · exact Eventually.of_forall (fun _ => rfl)

/-- A finite-core graph readback in the physical rows suffices. The
visible-energy floors kill common terms, and the two actual lower
cutoff floors kill both orientations of every subtracted row. -/
theorem rareReturn_outer_closed_kernel_of_rows (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (G : Spectrum x.H) {d a : ℝ} (hda : d < a)
    (common subtracted : ℕ → Finset ℕ)
    (cut visible : ℕ → ℕ → ℝ) (D K T : ℕ → ℕ → Op x.H)
    (χ χwide : ℕ → ℕ → ℝ → ℂ)
    (hVisible : ∀ n j, j ∈ common n → d < c.mass * visible n j)
    (hD : ∀ n j, j ∈ common n → (D n j).comp
      (((rareReturn_outerVisibleObservable c (cut n j)).spectral S).P (Ici (visible n j))) = D n j)
    (hχ : ∀ n j, j ∈ subtracted n → IsBoundedBorel (χ n j) ∧ IsBoundedBorel (χwide n j))
    (hFloor : ∀ n j, j ∈ subtracted n → ∀ u < a, χ n j u = 0 ∧ χwide n j u = 0)
    (hCore : ∀ n (u : x.H.E), boundedEnergy x d u → finiteCount x n u →
      let E := x.F.energy
      Graph G.operator u
        ((∑ j ∈ common n, D n j (K n j (D n j u))) +
          ∑ j ∈ subtracted n, (1/2 : ℂ) •
            (E.bounded (fun e => χ n j e * χ n j e) (T n j (E.bounded (χwide n j) u)) +
              E.bounded (χwide n j) (T n j (E.bounded (fun e => χ n j e * χ n j e) u))))) :
    ∀ v, boundedEnergy x d v → Graph G.operator v 0 := by
  intro v hv
  apply rareReturn_outer_closed_kernel_of_count_core G _ hv
  intro n u hu hn
  have hCommon : (∑ j ∈ common n, D n j (K n j (D n j u))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact rareReturn_outer_common_term_kernel S hF (hVisible n j hj) (hD n j hj) (K n j) hu
  have hSub : (∑ j ∈ subtracted n, (1/2 : ℂ) •
      (x.F.energy.bounded (fun e => χ n j e * χ n j e) (T n j (x.F.energy.bounded (χwide n j) u)) +
        x.F.energy.bounded (χwide n j) (T n j (x.F.energy.bounded (fun e => χ n j e * χ n j e) u)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hχj, hWide⟩ := hχ n j hj
    rw [rareReturn_outer_conversion_kernel x.F.energy hχj hWide (T n j) hda
      (fun e he => (hFloor n j hj e he).1) (fun e he => (hFloor n j hj e he).2) hu, smul_zero]
  simpa only [hCommon, hSub, zero_add] using hCore n u hu hn

/-- Assemble the installed five factors in the prescribed order. The
occupied inputs are their carrier sandwich laws, and the lab graph of
the carry follows directly from the factor energy-transfer laws. -/
theorem rareReturn_outer_registered_fixed_and_carry {f : Factors x}
    (Q U₀ Ug Sa Ss R : Unitary x.H x.H)
    (hQ : Q = (((U₀.symm.trans Ug).trans ((Sa.trans Ss).symm)).trans R.symm))
    {d ea es : ℝ}
    (h₀ : ∀ v, boundedEnergy x d v → U₀ v = v)
    (hg : ∀ v, boundedEnergy x d v → Ug v = v)
    (hr : ∀ v, boundedEnergy x d v → R v = v)
    {Pa Ps : Op x.H} (hPa : Body.project Pa) (hPs : Body.project Ps)
    (had : d < c.mass*ea) (hsd : d < c.mass*es)
    (hCa : ∀ u n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (Pa u) k σ ≠ 0 → ea ≤ Body.energy c k)
    (hCs : ∀ u n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (Ps u) k σ ≠ 0 → es ≤ Body.energy c k)
    (hSa : ∀ u, Sa u-u = Pa (Sa (Pa u)-Pa u))
    (hSs : ∀ u, Ss u-u = Ps (Ss (Ps u)-Ps u))
    (hE : x.F.energy.nonnegative)
    (hTransfer : ∀ U ∈ [U₀.symm, Ug, Ss.symm, Sa.symm, R.symm], ∃ r > (0 : ℝ),
      ∀ d' > (0 : ℝ), ∀ v, boundedEnergy x d' v → boundedEnergy x (r*d') (U v))
    (hRadial : GraphControl x.F.energy f.radial) :
    (∀ v, boundedEnergy x d v → Q v = v ∧ Q.symm v = v) ∧
      GraphControl x.F.energy (Q.trans f.radial) := by
  have ha (v : x.H.E) (hv : boundedEnergy x d v) : Sa v = v :=
    (rareReturn_outer_occupied_fixes_window hPa Sa had hCa hSa hv).1
  have hs (v : x.H.E) (hv : boundedEnergy x d v) : Ss v = v :=
    (rareReturn_outer_occupied_fixes_window hPs Ss hsd hCs hSs hv).1
  refine ⟨fun v hv => rareReturn_outer_installed_product_fixes_window x.F.energy U₀ Ug Sa Ss R Q
    hQ h₀ hg ha hs hr hv, ?_⟩
  have hG (U : Unitary x.H x.H) (hU : U ∈ [U₀.symm, Ug, Ss.symm, Sa.symm, R.symm]) :
      GraphControl x.F.energy U := by
    obtain ⟨r, hr', hTr⟩ := hTransfer U hU
    exact rareReturn_outer_graphControl_of_transfer x.F.energy hE U hr' hTr
  rw [hQ, LinearIsometryEquiv.symm_trans]
  have hColour := QG.Canonical.graphControl_trans (hG U₀.symm (by simp)) (hG Ug (by simp))
  have hOccupied := QG.Canonical.graphControl_trans (hG Ss.symm (by simp)) (hG Sa.symm (by simp))
  have hOuter := QG.Canonical.graphControl_trans
    (QG.Canonical.graphControl_trans hColour hOccupied) (hG R.symm (by simp))
  exact QG.Canonical.graphControl_trans hOuter hRadial

end QG.Scalar.Fields
