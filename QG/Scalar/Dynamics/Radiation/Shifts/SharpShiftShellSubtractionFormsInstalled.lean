import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsInterior
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsPlacements
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsGeometry
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsDistance

/-! The actual colour generators on every measurable incident interval,
once the active dyads are separated from the main band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest nearTest_position)
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Scalar.Integration.RegisteredConversionWindow
open QG.Canonical.RadialDelay (Bump Windows)

namespace QG.Scalar.Dynamics.Radiation

open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private active_total_cut_commute from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsAdditive
open private shellSubtractionWeight_borel from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private shell_multiplier_commutes_of_wave from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsRows
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
open private visibleProjection_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private wideSupport wideSupport_measurable narrowSquare_norm_le_projection
  window_norm_le_projection wide_norm_le_one wide_off_support from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

private theorem zero_of_incompatible_cuts {H : Hilbert} (E : Spectrum H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hDisjoint : Disjoint S T)
    (v : H.E) (hv : E.P S v = v) : E.P T v = 0 := by
  calc
    _ = (E.P T * E.P S) v := congrArg (E.P T) hv.symm
    _ = 0 := by
      rw [← E.inter _ _ hT hS, hDisjoint.symm.inter_eq]
      exact (lawZero E MeasurableSet.empty v).mp measure_empty

/-- The installed generator has a uniform form on every incident
interval above the stated floor. Annulus and position requirements are
needed only for dyads whose original windows can enter the form. -/
theorem shell_subtraction_newton_form_on_interval
    {c : Constants} {N j₀ visible first : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)
    {s : Schedule} {B : ℝ} {T₀ T₁ : Bool → ℕ → Op completedHilbert}
    {V₀ V₁ : Unitary completedHilbert completedHilbert}
    (g : Bump) (dist width : ℕ → ℝ)
    (h₀ : FromRows c s visible first (fun j => W₀.stage (r j)) Y.K (Y.A false)
      (nearTest c g dist) T₀ 1 B V₀)
    (h₁ : FromRows c s visible first (fun j => W₀.stage (r j)) Y.K (Y.A true)
      (nearTest c g dist) T₁ 1 B V₁)
    (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let z := middle c visible (fun k => W₀.stage (r k)) j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i (fun k => W₀.stage (r k)) z = z)
    (hRawRows : ∀ t i, Raw c visible first (fun j => W₀.stage (r j)) (Y.K i) (Y.A t i) 1)
    (hWidth : ∀ j, 0 < width j ∧ 24*width j ≤ 1)
    (hTransfer : ∀ j, NewtonPositionTransfer c j (nearTest c g dist j) (width j))
    (hPaid : ∀ (t i : Bool) j, first ≤ j → 24*width j *
      ‖difference c visible (fun k => W₀.stage (r k)) ((if t then T₁ else T₀) i) j‖ ≤ 1)
    (m : ℕ) :
    ∃ L ≥ (0 : ℝ), ∀ {J : Set Space3} (hJ : MeasurableSet J),
      (∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ J ↔ l ∈ J)) →
      ∀ {I : Set ℝ} (_hI : MeasurableSet I) {lo : ℝ}, 0 ≤ lo → I ⊆ Ici lo →
      ∀ b : ℝ, ∀ (hLate : ℕ),
      (∀ j ≥ hLate, ∀ (hidden sign : Bool) i,
        (if hidden then newtonHiddenKeep Z.window.d sign j i else newtonRawKeep Z.window.d sign j i) →
        let rₛ := r (Z.window.d+i)
        let ℓ := wickVertexDyadicStageLength (Z.window.J i)
        ℓ^122 * Real.sqrt ((Z.window.cap i : ℝ)+1)/rₛ ≤ 1 ∧ 8*(Z.window.C₁/rₛ) ≤ 1) →
      (∀ j, lo/64 ≤ c.mass*(10^5*r j) → hLate ≤ j ∧ ∀ sign i,
        newtonHiddenKeep Z.window.d sign j i →
        wickVertexDyadic_annulus (r (Z.window.d+i)) (wickVertexDyadicStageLength (Z.window.J i)) ⊆ J) →
      (∀ j, lo ≤ 4*(c.mass*r j) → hLate ≤ j ∧ nearBand c j ⊆ J ∧
        24*(m : ℝ)*width j*2^(m+1) ≤ 1 ∧ ∀ sign i, newtonRawKeep Z.window.d sign j i →
        wickVertexDyadic_annulus (r (Z.window.d+i)) (wickVertexDyadicStageLength (Z.window.J i)) ⊆ J) →
      ∀ (t sign : Bool) (G : Interval c s visible first (fun j => W₀.stage (r j)) (Y.K sign)
        (nearTest c g dist) ((if t then T₁ else T₀) sign) (2 * 1) I),
      ∀ v ∈ collisionCore (base c), ∀ y, Graph G.generator.operator v y →
        let W := (impulseActiveEnergy completedSectors c.hbar hJ).bounded (shellSubtractionWeight b m)
        |(⟪W v,W (Complex.I • y)⟫_ℂ).re| ≤ L*‖W v‖^2 := by
  obtain ⟨κ,hκ,hRows⟩ := shell_subtraction_newton_window_rows Y m
  let μ := 4*(2*κ) + 3*((m : ℝ)*2^(m+1))
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  refine ⟨κ+4*μ,by positivity,?_⟩
  intro J hJ hRad I hI lo hlo hIlo b late hLate hHidden hRaw t sign G v hv y hy W
  let E : Spectrum completedHilbert := (base c).F.energy
  let F := impulseActiveEnergy completedSectors c.hbar hJ
  let stage := fun j => W₀.stage (r j)
  let T := (if t then T₁ else T₀) sign
  let K := Y.K sign
  let A := Y.A t sign
  let near := nearTest c g dist
  have hF := shellSubtractionWeight_borel b m
  have hWI {Q : Set ℝ} (hQ : MeasurableSet Q) : Commute (E.P Q) W :=
    bounded_commutes_of_events F _ (fun _ hs =>
      (active_total_cut_commute completedSectors c.hbar hJ hs hQ).symm) hF
  have hDiag {f : ℝ → ℂ} (hf : IsBoundedBorel f) : Commute W (E.bounded f) := by
    have h := wickVertexDyadic_shellMultipliers_commute completedSectors (impulseActiveObservable c.hbar hJ)
      (ShellObservable.charge c.hbar) hF
      (⟨hf.1.comp measurable_fst, hf.2.choose, fun z => hf.2.choose_spec z.1⟩ :
        IsBoundedBorel (f ∘ Prod.fst : Four → ℂ))
    have he : E.bounded f = ((ShellObservable.charge c.hbar).spectral completedSectors).bounded
        (f ∘ Prod.fst) := marginalBounded (completedSectors.fock c.hbar).charge measurable_fst hf
    change W * E.bounded f = E.bounded f * W
    rw [he]
    exact h
  have hWN {n : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) n u) :
      finiteCount (base c) n (W u) := by
    have he : Commute ((base c).F.number.P (Iic (n : ℝ))) W :=
      bounded_commutes_of_events F _ (fun _ hs =>
        shell_commute completedSectors ShellObservable.number (impulseActiveObservable c.hbar hJ)
          measurableSet_Iic hs) hF
    exact (DFunLike.congr_fun he.eq u).trans (congrArg W hu)
  have hPos := nearTest_position c g dist first
  have hRead : ∀ j ≥ first, ∀ n (u : completedHilbert.E), finiteCount (base c) n u →
      let M := middle c visible stage j
      difference c visible stage T j u =
        M (A n j (M u) - ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M u) else 0) := by
    cases t
    · exact h₀.read sign
    · exact h₁.read sign
  obtain ⟨T', hDifference, hEq, _⟩ := newton_colour_extension c visible first stage K A T
    (Y.hidden sign) zero_le_one (hRawRows t sign) hFirst hSelect hRead
  have hKRow (j : ℕ) (hJ' : lo/64 ≤ c.mass*(10^5*r j)) (D : ℝ) (hD : 0 ≤ D)
      (n : ℕ) (x y : completedHilbert.E) (hx : E.P (Iic D) x = x) (hy : E.P (Iic D) y = y)
      (hyN : finiteCount (base c) n y) :
      ‖⟪x,W (K n j y) - K n j (W y)⟫_ℂ‖ ≤ κ*(‖x‖*‖W y‖) := by
    obtain ⟨hjl,hAnn⟩ := hHidden j hJ'
    have hPrices i (hi : newtonHiddenKeep Z.window.d sign j i) :=
      hLate j hjl true sign i hi
    simpa only [mul_one, ite_true] using hRows hJ hRad b hD zero_le_one true false sign j
      (hAnn sign) (fun i hi => (hPrices i hi).1) (fun i hi => (hPrices i hi).2) n x y hx hy hyN
  have hARow (j : ℕ) (hJ' : lo ≤ 4*(c.mass*r j)) (D : ℝ) (hD : 0 ≤ D)
      (n : ℕ) (x y : completedHilbert.E) (hx : E.P (Iic D) x = x) (hy : E.P (Iic D) y = y)
      (hyN : finiteCount (base c) n y) :
      ‖⟪x,W (A n j y) - A n j (W y)⟫_ℂ‖ ≤ κ*(‖x‖*‖W y‖) := by
    obtain ⟨hjl,_,_,hAnn⟩ := hRaw j hJ'
    have hPrices i (hi : newtonRawKeep Z.window.d sign j i) :=
      hLate j hjl false sign i hi
    simpa only [mul_one, Bool.false_eq_true, ite_false] using hRows hJ hRad b hD zero_le_one false t sign j
      (hAnn sign) (fun i hi => (hPrices i hi).1) (fun i hi => (hPrices i hi).2) n x y hx hy hyN
  apply shell_subtraction_form_from_overlap hI G W (hWI hI) hκ hμ _ _ v hv y hy
  · intro j hj n u hu huN
    let P := outerVisibleCarrierProjection completedSectors c visible j stage
    let D := c.mass*(10^5*r j)
    have hD : 0 ≤ D := by dsimp [D, r]; positivity [reached_prefix_mass_pos (c := c)]
    have hCap (z : completedHilbert.E) : E.P (Iic D) (P z) = P z :=
      visible_energy_cap c visible j stage z
    by_cases hAct : lo ≤ D
    · have hPW : Commute W P := by
        have he := shell_multiplier_commutes_of_wave (impulseActiveObservable c.hbar hJ)
          hF P (fun _ k => if outerVisibleCarrier c visible j stage k then 1 else 0)
          (fun n z => by
              filter_upwards [visible_wave c visible j stage n z] with k hk
              rw [hk]
              split <;> simp)
        exact he.symm
      refine shell_subtraction_common_row_form (Y.hidden sign) hj W u huN (hWN huN) ?_ hPW
      have hL : lo/64 ≤ D := (by linarith only [hlo] : lo/64 ≤ lo).trans hAct
      have h := hKRow j hL D hD n (P (W u)) (P u) (hCap _) (hCap _)
        (visibleProjection_finiteCount c visible j stage huN)
      have hEq : W (P u) = P (W u) := DFunLike.congr_fun hPW.eq u
      exact h.trans_eq (by rw [hEq, pow_two])
    · have hU : E.P I (P u) = P u :=
        (DFunLike.congr_fun (visible_energy_cut c visible j stage hI).eq.symm u).trans (congrArg P hu)
      have hDisjoint : Disjoint I (Iic D) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ => hAct ((hIlo h₁).trans h₂)
      have hz : P u = 0 := (hCap u).symm.trans (zero_of_incompatible_cuts E hI measurableSet_Iic
        hDisjoint _ hU)
      change |(⟪W u,W (Complex.I • P (K n j (P u)))⟫_ℂ).re| ≤ _
      simp only [hz, map_zero, smul_zero, inner_zero_right, Complex.zero_re, abs_zero]
      positivity
  · intro j hj n u hu huN
    by_cases hAct : lo ≤ 4*(c.mass*r j)
    · obtain ⟨_, hAnn, hSmall, _⟩ := hRaw j hAct
      have hInc : 4*width j ≤ 1 := by linarith only [(hWidth j).1, (hWidth j).2]
      have hPaid' : 24 * width j * ‖difference c visible stage T' j‖ ≤ 1 := by
        rw [hEq j hj]
        exact hPaid t sign j hj
      have hMid : ∀ n v, finiteCount (base c) n v →
          ‖W (difference c visible stage T' j v) - difference c visible stage T' j (W v)‖ ≤
            2*κ*‖W v‖ := by
        let D := c.mass*(16*r j)
        have hm : 0 < c.mass := reached_prefix_mass_pos
        have hr : 0 < r j := by unfold r; positivity
        have hD : 0 ≤ D := by dsimp [D]; positivity
        refine shell_subtraction_power_difference c visible first stage T' A K j hj hDifference
          hJ m b D le_rfl hκ (by rw [hEq j hj]; exact hRead j hj) (fun n x y _ hy hx hy' => ?_)
          (fun i _ hCap n x y _ hy hx hy' => ?_)
        · simpa only [mul_assoc] using hARow j hAct D hD n x y hx hy' hy
        · have hL : lo/64 ≤ c.mass*(10^5*r i) := by
            apply le_trans _ hCap
            linarith only [hAct, show (c.mass*(r j/16)) = (4*(c.mass*r j))/64 by ring]
          simpa only [mul_assoc] using hKRow i hL D hD n x y hx hy' hy
      have hForm := shell_subtraction_polarized_row_form (s := s) hPos hDifference hj W u huN hμ hDiag
        (fun x y hyN hxB hyB => shell_subtraction_power_interior g dist hj hJ hAnn
          (hWidth j).1 hInc (by positivity : 0 ≤ 2*κ) b m hSmall (hTransfer j) hPaid'
          hMid n x y hyN hxB hyB)
      have hSame : subtractedTerm c s visible stage near (middle c visible stage) T' j u =
          subtractedTerm c s visible stage near (middle c visible stage) T j u := by
        change polarized c s j (interior c visible stage near T' j) u =
          polarized c s j (interior c visible stage near T j) u
        rw [show interior c visible stage near T' j = interior c visible stage near T j by
          simp only [ColourSeries.interior, hEq j hj]]
      rwa [hSame] at hForm
    · let P := E.P (wideSupport c j)
      let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
      let U := E.bounded (wide c j)
      have hDisjoint : Disjoint I (wideSupport c j) :=
        Set.disjoint_left.mpr fun _ he hs => hAct ((hIlo he).trans hs.2.le)
      have hPZero : P u = 0 := zero_of_incompatible_cuts E hI (wideSupport_measurable c j) hDisjoint u hu
      have hN : ‖N u‖ ≤ ‖P u‖ := narrowSquare_norm_le_projection c s j u
      have hU : ‖U u‖ ≤ ‖P u‖ := window_norm_le_projection c j (wide_borel c j)
        (wide_norm_le_one c j) (fun _ he => wide_off_support he) u
      have hNZero : N u = 0 := norm_le_zero_iff.mp (hN.trans_eq (by rw [hPZero, norm_zero]))
      have hUZero : U u = 0 := norm_le_zero_iff.mp (hU.trans_eq (by rw [hPZero, norm_zero]))
      change |(⟪W u,W (Complex.I • ((1/2 : ℂ) •
        (N (interior c visible stage near T j (U u)) + U (interior c visible stage near T j (N u)))))⟫_ℂ).re| ≤ _
      simp only [hNZero, hUZero, map_zero, add_zero, smul_zero, inner_zero_right, Complex.zero_re, abs_zero]
      positivity

end QG.Scalar.Dynamics.Radiation
