import QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonBandScaling
import QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadAdditiveStone
import QG.Scalar.Dynamics.Radiation.Counting.SharpBroadAction

/-! Displaced additive moments and spectral bands with positive polynomial input weights. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

open private movingCorePower_zero bound_power graph_power from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale
open private movingEnergyCore_isGraphCore from QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph

set_option autoImplicit false

/-- The centered additive moment on the displaced energy core is bounded by
the undilated input with a positive polynomial label weight. -/
theorem broad_additive_power {c : Constants} {H : Hilbert} (S : Sectors H)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space3 → ℝ} (hw : Measurable w),
      (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l : ℕ, Amplitude (weightAmp (fun k => (1 + ‖k‖)^l) f)) →
      ∀ {v z : H.E}, v ∈ movingEnergyCore (S.fock c.hbar).energy →
      Graph ((S.fock c.hbar).energy.power n) v z →
      let a := (pairAmp f (weightAmp w f)).re
      let A := (sharpAdditiveObservable w hw).spectral S
      ∃ u, Graph (A.mult (fun t => ((t/L - L*a : ℝ) : ℂ)^n)) (S.displacement (L • f) v) u ∧
        ‖u‖ ≤ (κ + C * normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f))^n * ‖z‖ := by
  obtain ⟨C, hC, hStone⟩ := broad_additive_stone (c := c) S hκ n
  refine ⟨C, hC, ?_⟩
  intro w hw hW L hL f hf hfW v z hv hz a A
  let E := (S.fock c.hbar).energy
  let D := S.displacement (L • f)
  let d (t : ℝ) := ((t / L - L * a : ℝ) : ℂ)
  let V : movingEnergyCore E := ⟨v, hv⟩
  let M := normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have he : 0 < L⁻¹ := inv_pos.mpr hLpos
  have he₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hd : Measurable d := ((measurable_id.div_const L).sub_const _).complex_ofReal
  have hfω := broad_additive_free c hf (hfW 1)
  have hfw := (moving_amplitude_energy_domination hw hκ hW hf hfω).1
  have hfw₁ := (broad_additive_weight hw hκ hW hf (show 1+1 ≤ 2 by decide) (hfW 2)).1
  obtain ⟨G, hG, hGcost⟩ := movingCore_additive S c.quantum hw hκ hW
  obtain ⟨X, B, hX, hB, hBcost⟩ := hStone hw hW hf hfW
  let K := (L⁻¹ : ℝ) • G + B
  have hOne (x : movingEnergyCore E) : Graph (A.mult d) (D x.1) (D (K x).1) := by
    have hx : Graph (E.power 1) x.1 (movingCorePower E 1 x) := by
      simpa only [Nat.cast_one] using movingCorePower_graph E 1 x
    exact broad_additive_action S c hLpos hw hf hfω hfw hfw₁ hX hx (hG x) (hB x)
  have hStep (m : ℕ) (hm : m < n) : movingCoreBound K m (m+1) (κ + C * M) := by
    have h := movingCoreBound_add
      (movingCoreBound_smul ((L⁻¹ : ℝ) : ℂ) (hGcost m)) (hBcost m hm)
    rw [Complex.norm_real, Real.norm_of_nonneg he.le] at h
    exact movingCoreBound_mono (add_le_add (mul_le_of_le_one_left hκ he₁) le_rfl) h
  have hN := bound_power K (add_nonneg hκ (mul_nonneg hC (Real.sqrt_nonneg _))) hStep V
  rw [movingCorePower_zero, graphUnique (movingCorePower_graph E n V) hz] at hN
  refine ⟨D ((K^n) V).1, graph_power K D hd hOne n V, ?_⟩
  rw [D.norm_map]
  exact hN

/-- The displaced additive moment bounds the complementary projection of
the closed band of half-width `L^2 * b`. -/
theorem broad_band_tail {c : Constants} {H : Hilbert} (S : Sectors H)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space3 → ℝ} (hw : Measurable w),
      (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l : ℕ, Amplitude (weightAmp (fun k => (1 + ‖k‖)^l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
      ∀ (b : ℝ), 0 < b →
      let a := (pairAmp f (weightAmp w f)).re
      let A := (sharpAdditiveObservable w hw).spectral S
      let u := S.displacement (L • f) v
      ‖u - A.P (Icc (L^2 * (a-b)) (L^2 * (a+b))) u‖ ≤
        ((L*b)^n)⁻¹ * ((κ + C * normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f))^n * ‖z‖) := by
  obtain ⟨C, hC, hAdd⟩ := broad_additive_power (c := c) S hκ n
  refine ⟨C, hC, ?_⟩
  intro w hw hW L hL f hf hfW v z hz b hb a A u
  let g (t : ℝ) : ℂ := ((t / L - L * a : ℝ) : ℂ)^n
  let D := Icc (L^2 * (a-b)) (L^2 * (a+b))
  let M := (κ + C * normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f))^n
  have hg : Measurable g := by unfold g; fun_prop
  have hD : MeasurableSet D := measurableSet_Icc
  have hM : 0 ≤ M := pow_nonneg (add_nonneg hκ (mul_nonneg hC (Real.sqrt_nonneg _))) n
  obtain ⟨x, hx, hxN⟩ : ∃ x, Graph (A.mult g) u x ∧ ‖x‖ ≤ M * ‖z‖ := by
    apply extendGraphBound (movingEnergyCore_isGraphCore (S.fock c.hbar).energy n)
      (multClosed A hg) (unitaryOp (S.displacement (L • f))) hM ?_ hz
    intro q hq r hr
    exact hAdd hw hW hL hf hfW hq hr

  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hGap : 0 < (L*b)^n := pow_pos (mul_pos hLpos hb) _
  have hDominates (t : ℝ) : ‖ind Dᶜ t‖ ≤ ((L*b)^n)⁻¹ * ‖g t‖ := by
    by_cases ht : t ∈ D
    · simp only [show ind Dᶜ t = 0 by simp [ind, ht], norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hGap.le) (norm_nonneg _)
    · have hOutside : L*b ≤ |t / L - L*a| := by
        by_contra! hSmall
        apply ht
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hSmall
        have hl : -(L*b) + L*a < t / L := by linarith
        have hh : t / L < L*b + L*a := by linarith
        constructor
        · calc
            _ = (-(L*b) + L*a) * L := by ring
            _ ≤ _ := ((lt_div_iff₀ hLpos).mp hl).le
        · calc
            _ ≤ (L*b + L*a) * L := ((div_lt_iff₀ hLpos).mp hh).le
            _ = _ := by ring
      simp only [show ind Dᶜ t = 1 by simp [ind, ht], norm_one, g, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        _ = ((L*b)^n)⁻¹ * (L*b)^n := (inv_mul_cancel₀ hGap.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hLpos.le hb.le) hOutside n) (inv_nonneg.mpr hGap.le)
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (indBB hD.compl).1 hg hx (inv_nonneg.mpr hGap.le)
    (Eventually.of_forall hDominates)
  have hBandGraph : Graph (A.mult (ind Dᶜ)) u (A.P Dᶜ u) := by
    rw [← boundedInd A hD.compl]
    exact graphBounded A (indBB hD.compl) u
  have hInd : ind D + ind Dᶜ = (1 : ℝ → ℂ) := by
    funext t
    by_cases ht : t ∈ D <;> simp [ind, ht]
  have hSplit : A.P D u + A.P Dᶜ u = u := by
    have hInsideGraph : Graph (A.mult (ind D)) u (A.P D u) := by
      rw [← boundedInd A hD]
      exact graphBounded A (indBB hD) u
    have hTotal := graphAdd (indBB hD).1 (indBB hD.compl).1 hInsideGraph hBandGraph
    rw [hInd] at hTotal
    exact graphUnique hTotal (graphOne A u)
  have hDiff : u - A.P D u = y := by
    rw [graphUnique hy hBandGraph, sub_eq_iff_eq_add, add_comm]
    exact hSplit.symm
  change ‖u - A.P D u‖ ≤ ((L*b)^n)⁻¹ * (M * ‖z‖)
  rw [hDiff]
  exact hyN.trans (mul_le_mul_of_nonneg_left hxN (inv_nonneg.mpr hGap.le))

/-- Successive band projections preserve the support tests already imposed.
Each projection costs at most its single-band tail on the original vector. -/
theorem broad_band_intersection_finite {c : Constants} {H : Hilbert} (S : Sectors H)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (ι : Type) [Fintype ι], ∀ (w : ι → Space3 → ℝ),
      (∀ i, Measurable (w i)) →
      (∀ i k, |w i k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l : ℕ, Amplitude (weightAmp (fun k => (1 + ‖k‖)^l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
      ∀ (b : ℝ), 0 < b →
      let a i := (pairAmp f (weightAmp (w i) f)).re
      let u := S.scaling L (S.displacement (L • f) v)
      ∃ y : H.E,
        ‖u - y‖ ≤ (Fintype.card ι : ℝ) * (((L * b)^n)⁻¹ *
          ((κ + C * normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f))^n * ‖z‖)) ∧
        ∀ m, ∀ᵐ k ∂volume, S.wave m y k ≠ 0 → ∀ i,
          (∑ j, w i (L • k j)) ∈ Icc (L^2 * (a i - b)) (L^2 * (a i + b)) := by
  classical
  obtain ⟨C, hC, hTail⟩ := broad_band_tail (c := c) S hκ n
  refine ⟨C, hC, ?_⟩
  intro ι _ w hw hWeight L hL f hf hfW v z hz b hb a u
  let u₀ := S.displacement (L • f) v
  let M := ((L * b)^n)⁻¹ *
    ((κ + C * normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f))^n * ‖z‖)
  let D (i : ι) := Icc (L^2 * (a i - b)) (L^2 * (a i + b))
  have hD (i : ι) : MeasurableSet (D i) := measurableSet_Icc
  have hwL (i : ι) : Measurable (fun k : Space3 => w i (L • k)) :=
    (hw i).comp (by fun_prop)
  let W (i : ι) := sharpAdditiveObservable (fun k => w i (L • k)) (hwL i)
  let A (i : ι) := (W i).spectral S
  let P (i : ι) := (A i).P (D i)
  have hTailScaled (i : ι) : ‖u - P i u‖ ≤ M := by
    have he : P i u =
        S.scaling L (((sharpAdditiveObservable (w i) (hw i)).spectral S).P (D i) u₀) :=
      newton_band_scaling S (hw i) (zero_lt_one.trans_le hL) (hD i) u₀
    rw [he]
    change ‖S.scaling L u₀ -
      S.scaling L (((sharpAdditiveObservable (w i) (hw i)).spectral S).P (D i) u₀)‖ ≤ M
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hTail (hw i) (hWeight i) hL hf hfW hz b hb
  have hContract (i : ι) (q : H.E) : ‖P i q‖ ≤ ‖q‖ :=
    Events.contract ⟨(A i).P, (A i).unit, (A i).symm, (A i).inter⟩ (hD i) q
  have hCut (s : Finset ι) :
      ∃ y : H.E, ‖u - y‖ ≤ (s.card : ℝ) * M ∧
        ∀ m, ∀ᵐ k ∂volume, S.wave m y k ≠ 0 → ∀ i ∈ s, (W i).value m k ∈ D i := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨u, by simp, fun m => ae_of_all _ fun k _ i hi => ?_⟩
        exact (Finset.notMem_empty i hi).elim
    | insert i s hi ih =>
        obtain ⟨y, hy, hSupport⟩ := ih
        refine ⟨P i y, ?_, ?_⟩
        · calc
            ‖u - P i y‖ ≤ ‖u - P i u‖ + ‖P i u - P i y‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ M + (s.card : ℝ) * M := by
              rw [← map_sub]
              exact add_le_add (hTailScaled i) ((hContract i (u - y)).trans hy)
            _ = ((insert i s).card : ℝ) * M := by
              rw [Finset.card_insert_of_notMem hi, Nat.cast_succ]
              ring
        · intro m
          filter_upwards [(W i).spectral_event S (D i) (hD i) m y, hSupport m] with k hk hkOld
          intro hNonzero j hj
          by_cases hInside : (W i).value m k ∈ D i
          · have hOldNonzero : S.wave m y k ≠ 0 := by
              rwa [hk, ite_eq_left hInside] at hNonzero
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact hInside
            · exact hkOld hOldNonzero j hj
          · exact (hNonzero (hk.trans (ite_eq_right hInside))).elim
  obtain ⟨y, hy, hSupport⟩ := hCut Finset.univ
  refine ⟨y, by simpa only [Finset.card_univ, M] using hy, fun m => ?_⟩
  exact (hSupport m).mono fun k hk hNonzero i => hk hNonzero i (Finset.mem_univ i)

end QG.Scalar.Dynamics.Radiation
