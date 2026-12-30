import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMaskedRow
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadBareTail

/-! The unmasked opening row on a displaced and dilated joint column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private numberCut_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private broad_masked_row_budget from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMaskedRow

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- The unmasked raw generator is the limit of the number cuts, with an
inverse-cutoff error bounded by the third number graph norm. -/
private theorem opening_unmasked_number_cut {Y : NewtonRows Z visible Ec δ a} {b : Bool} {j : ℕ}
    (G : BroadRawGroup Y false b j) {v z : completedHilbert.E}
    (hv : Graph ((base c).F.number.power 3) v z) :
    ∃ x, Graph G.generator.operator v x ∧ ∀ m : ℕ, 3 ≤ m →
      ‖x - Y.A false b m j ((base c).F.number.P (Iic (m : ℝ)) v)‖ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ := by
  let E : Spectrum completedHilbert := (base c).F.number
  let M (n : ℕ) : Op completedHilbert := E.P (Iic (n : ℝ))
  let T (n : ℕ) : Op completedHilbert := Y.A false b n j * M n
  have hGraph (n : ℕ) (u : completedHilbert.E) :
      Graph G.generator.operator (M n u) (T n u) :=
    G.step n (M n u) (numberCut_finiteCount c n u)
  have hCount {k : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) k u) (n : ℕ) :
      finiteCount (base c) k (M n u) := by
    by_cases hn : n ≤ k
    · exact finiteCount_mono hn (numberCut_finiteCount c n u)
    · rw [show M n u = u from finiteCount_mono (le_of_not_ge hn) hu]
      exact hu
  have hRow {k : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) k u) (n : ℕ) :
      T n u = Y.A false b k j (M n u) :=
    graphUnique (hGraph n u) (G.step k (M n u) (hCount hu n))
  have hStable {k : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) k u) :
      Tendsto (fun n => T n u) atTop (𝓝 (Y.A false b k j u)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun n hn => ?_)
    change Y.A false b k j u = T n u
    rw [hRow hu n, show M n u = u from finiteCount_mono hn hu]
  have hWindow (A : ℝ) (hA : 3 ≤ A) (u : completedHilbert.E) (hu : E.P (Iic A) u = u) :
      (∀ n, ‖T n u‖ ≤ A^2 * ‖u‖) ∧ ∃ y, Tendsto (fun n => T n u) atTop (𝓝 y) := by
    let k := ⌈A⌉₊
    have hk : finiteCount (base c) k u := by
      change M k u = u
      calc
        _ = M k (E.P (Iic A) u) := congrArg (M k) hu.symm
        _ = E.P (Iic A) u :=
          DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (Nat.le_ceil A)).1 u
        _ = u := hu
    have hDegree : (k : ℝ) + 1 ≤ A^2 := by
      have hCeil : (k : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith only [hA])
      nlinarith only [hA, hCeil, sq_nonneg (A - 2)]
    refine ⟨fun n => ?_, _, hStable hk⟩
    rw [hRow hk n]
    have hCost := (Y.unmasked b j).step k (M n u) (hCount hk n)
    have hContract : ‖M n u‖ ≤ ‖u‖ := (fromSpectral E).toEvents.contract measurableSet_Iic u
    exact (by simpa only [one_mul] using hCost.2 : ‖Y.A false b k j (M n u)‖ ≤
      ((k : ℝ) + 1) * ‖M n u‖).trans
      (mul_le_mul hDegree hContract (norm_nonneg _) (sq_nonneg A))
  have hOrder : (2 : ℕ) < 3 := by decide
  obtain ⟨x, hx⟩ := broad_strong_of_energy E hOrder T
    ((eventually_ge_atTop (3 : ℝ)).mono fun A hA => hWindow A hA) hv
  refine ⟨x, graphLimit (G.generator.real id measurable_id).isClosed
    (spectrum_Iic_tendsto E v) hx (Eventually.of_forall fun n => hGraph n v), ?_⟩
  intro m hm
  have hm' : 3 ≤ (m : ℝ) := by exact_mod_cast hm
  have hw := hStable (numberCut_finiteCount c m v)
  apply le_of_tendsto' (hx.sub hw).norm
  intro n
  calc
    _ ≤ (2 : ℝ)^(2+1) * (m : ℝ)^2 * ((m : ℝ)^3)⁻¹ * ‖z‖ :=
      broad_energy_tail E hOrder (by linarith only [hm']) (T n)
        (fun A hA u hu => (hWindow A (hm'.trans hA) u hu).1 n) hv
    _ = _ := by
      have hm₀ : (m : ℝ) ≠ 0 := by linarith only [hm']
      field_simp
      ring

/-- Keep the shells through radius `l^32` at count cutoff `⌈l^4⌉₊`,
using an energy-bounded comparison vector for the unmasked row. -/
private theorem opening_unmasked_cut (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ l^32) ∧
      ∀ {E : ℝ}, 2 * Z.window.C₁ ≤ E → 0 ≤ E →
        ∀ (G : BroadRawGroup Y false b j) {u x z : completedHilbert.E},
          Graph G.generator.operator u x → Graph ((base c).F.number.power 3) u z →
          ∀ v : completedHilbert.E, boundedEnergy (base c) E v →
            let F := broadNewtonSum Y (2*E) j false I
            let m : ℕ := ⌈l^4⌉₊
            let M : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
            ‖x - F u‖ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ + ((m : ℝ)+1) * ‖u-v‖ +
              (l^8)⁻¹ * ‖v‖ + ‖F‖ * (‖v-u‖ + ‖M u-u‖) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), broad_bare_tail Y] with l hl hTail
  intro j b
  obtain ⟨I, hI, hTrim⟩ := hTail j b
  refine ⟨I, hI, ?_⟩
  intro E hE hE₀ G u x z hx hz v hv F m M
  let A := Y.A false b m j
  let P : Op completedHilbert := (base c).F.energy.P (Iic (2*E))
  have hDouble : 0 ≤ 2*E := mul_nonneg (by norm_num) hE₀
  have hm : 3 ≤ m := by
    have hCeil : l^4 ≤ (m : ℝ) := Nat.le_ceil _
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hl 4
    exact_mod_cast (show (3 : ℝ) ≤ (m : ℝ) by linarith only [hp, hCeil])
  have hContract (w : completedHilbert.E) : ‖M w‖ ≤ ‖w‖ :=
    (fromSpectral (base c).F.number).toEvents.contract measurableSet_Iic w
  have hIdem (w : completedHilbert.E) : M (M w) = M w := numberCut_finiteCount c m w
  obtain ⟨x', hx', hNumber⟩ := opening_unmasked_number_cut G hz
  have hCut : ‖x - A (M u)‖ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ := by
    rw [graphUnique hx hx']
    exact hNumber m hm
  have hCompare : ‖A (M u) - A (M v)‖ ≤ ((m : ℝ)+1) * ‖u-v‖ := by
    have hBound := (Y.unmasked b j).step m (M (u-v)) (numberCut_finiteCount c m (u-v))
    calc
      _ = ‖A (M (u-v))‖ := by simp only [map_sub]
      _ ≤ ((m : ℝ)+1) * ‖M (u-v)‖ := by simpa only [one_mul] using hBound.2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hContract _) (by positivity)
  have hTailBound : ‖P * A * P - F * M‖ ≤ (l^8)⁻¹ := by
    simpa only [F, broadNewtonSum, Bool.false_eq_true, ite_false, one_mul, mul_one] using
      (hTrim (D := 2*E) hDouble).2.2
  have hEnergy : boundedEnergy (base c) E (M v) :=
    (DFunLike.congr_fun (number_energy_commute (base c) m E).eq.symm v).trans (congrArg M hv)
  have hClip : (P * A * P) (M v) = A (M v) := by
    have h := broad_series_clip Z.window (fun _ => NewtonColourMask.one c) (Y.unmasked b j) m hEnergy
      (show E + 2 * Z.window.C₁ ≤ 2*E by linarith only [hE])
    change (P * A * P) (M (M v)) = A (M v) at h
    rwa [hIdem] at h
  have hOmitted : ‖A (M v) - F (M v)‖ ≤ (l^8)⁻¹ * ‖v‖ := by
    calc
      _ = ‖(P * A * P - F * M) (M v)‖ := by
        change ‖A (M v) - F (M v)‖ = ‖(P * A * P) (M v) - F (M (M v))‖
        rw [hIdem, hClip]
      _ ≤ ‖P * A * P - F * M‖ * ‖M v‖ := (P * A * P - F * M).le_opNorm _
      _ ≤ _ := mul_le_mul hTailBound (hContract v) (norm_nonneg _) (by positivity)
  have hOut : ‖F (M v) - F u‖ ≤ ‖F‖ * (‖v-u‖ + ‖M u-u‖) := by
    calc
      _ = ‖F (M v-u)‖ := by rw [map_sub]
      _ ≤ ‖F‖ * ‖M v-u‖ := F.le_opNorm _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg F)
        calc
          ‖M v-u‖ = ‖M (v-u) + (M u-u)‖ := by rw [map_sub, sub_add_sub_cancel]
          _ ≤ ‖M (v-u)‖ + ‖M u-u‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (hContract (v-u)) (le_refl ‖M u-u‖)
  have hLast : ‖A (M v) - F u‖ ≤ ‖A (M v) - F (M v)‖ + ‖F (M v) - F u‖ := by
    simpa only [dist_eq_norm] using dist_triangle (A (M v)) (F (M v)) (F u)
  calc
    _ ≤ ‖x - A (M u)‖ + ‖A (M u) - A (M v)‖ + ‖A (M v) - F u‖ := by
      simpa only [dist_eq_norm] using dist_triangle4 x (A (M u)) (A (M v)) (F u)
    _ ≤ _ := by
      simpa only [add_assoc] using
        add_le_add (add_le_add hCut hCompare) (hLast.trans (add_le_add hOmitted hOut))

/-- The retained unmasked row approximates the raw generator to inverse
power `k` on every joint column in the laboratory frame, including at dyad zero. -/
theorem opening_unmasked_row (Y : NewtonRows Z visible Ec δ a) {L : ℕ → ℝ} {y : ℕ → Amp}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {k : ℕ} (hk : 10 ≤ k) :
    ∀ᶠ n in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ (L n^k)^32) ∧
      ∀ (G : BroadRawGroup Y false b j) (x : completedHilbert.E),
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
        Graph G.generator.operator u x →
          ‖x - broadNewtonSum Y (2*(L n)^(201/200 : ℝ)) j false I u‖ ≤ (L n^k)⁻¹ := by
  let l (n : ℕ) := L n^k
  let p : ℝ := 120*(k : ℝ)+1
  have hp : 0 < p := by dsimp only [p]; positivity
  have hTop : Tendsto l atTop atTop := (tendsto_pow_atTop (by omega : k ≠ 0)).comp hL
  have hTen : ∀ᶠ n in atTop, L n^10 ≤ l n :=
    (hL.eventually_ge_atTop 1).mono fun n hn => pow_le_pow_right₀ hn hk
  have hCut := (broad_joint_inputs c hL hv).cut completedSectors rfl hL hy.centre p hp
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (2*Z.window.C₁),
    hTop.eventually_ge_atTop 16, hTen, hCut, broad_joint_frame_count c hL hv hy,
    broad_joint_frame_tail c hL hv hy hTen, hTop.eventually (opening_unmasked_cut Y),
    hTop.eventually (broad_newton_wide Y)]
    with n hLn hC hLarge hTen hCut hCount hTail hUnmasked hWide
  let E := (L n)^(201/200 : ℝ)
  have hLn₀ := zero_lt_one.trans_le hLn
  have hE₀ : 0 ≤ E := Real.rpow_nonneg hLn₀.le _
  have hE : L n ≤ E := by
    simpa only [E, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hLn (by norm_num : (1 : ℝ) ≤ 201/200)
  have hLl : L n ≤ l n := by
    simpa only [pow_one] using (pow_le_pow_right₀ hLn (show 1 ≤ k by omega))
  have hl₀ : 0 ≤ l n := hLn₀.le.trans hLl
  intro j b
  obtain ⟨I, hI, hRow⟩ := hUnmasked j b
  refine ⟨I, hI, ?_⟩
  intro G x u hx
  obtain ⟨z, hz, hzNorm⟩ := hCount
  obtain ⟨w, hw, hwNorm, _, hwEnergy⟩ := hCut
  change completedHilbert.E at z w
  let F := broadNewtonSum Y (2*E) j false I
  let m : ℕ := ⌈(l n)^4⌉₊
  let M : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
  have hF : ‖F‖ ≤ (l n)^101 := hWide (mul_nonneg (by norm_num) hE₀)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLn₀.le hLl (by norm_num)) (by norm_num))
    j false I (fun i hi => ((hI i).mp hi).2)
  have hRate : L n^(-p) * L n = ((l n)^120)⁻¹ := by
    calc
      _ = L n ^ (-p+1) := by rw [Real.rpow_add hLn₀, Real.rpow_one]
      _ = _ := by
        rw [show -p+1 = -(↑(k*120) : ℝ) by dsimp only [p]; push_cast; ring,
          Real.rpow_neg hLn₀.le, Real.rpow_natCast, pow_mul]
  have hDist : ‖u-w‖ ≤ ((l n)^120)⁻¹ := hw.trans_eq hRate
  have hZ : ‖z‖ ≤ (l n)^2 := calc
    _ ≤ L n^16 := hzNorm
    _ ≤ (L n^10)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hLn (by decide)
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hLn₀.le _) hTen _
  have hBudget := hRow (hC.trans hE) hE₀ G hx hz w hwEnergy
  have hTail' : ‖M u-u‖ ≤ ((l n)^120)⁻¹ := hTail
  change ‖x - F u‖ ≤ (l n)⁻¹
  calc
    _ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ + ((m : ℝ)+1) * ‖u-w‖ +
        ((l n)^8)⁻¹ * ‖w‖ + ‖F‖ * (‖w-u‖ + ‖M u-u‖) := hBudget
    _ ≤ 8 * (m : ℝ)⁻¹ * (l n)^2 + ((m : ℝ)+1) * ((l n)^120)⁻¹ +
        ((l n)^8)⁻¹ * l n + (l n)^101 * (((l n)^120)⁻¹ + ((l n)^120)⁻¹) := by
      have hDist' : ‖w-u‖ ≤ ((l n)^120)⁻¹ := by rwa [norm_sub_rev]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hZ (by positivity))
        (mul_le_mul_of_nonneg_left hDist (by positivity)))
        (mul_le_mul_of_nonneg_left (hwNorm.trans hLl) (inv_nonneg.mpr (pow_nonneg hl₀ _))))
        (mul_le_mul hF (add_le_add hDist' hTail') (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (pow_nonneg hl₀ _))
    _ ≤ _ := broad_masked_row_budget hLarge

end QG.Scalar.Dynamics.Einstein
