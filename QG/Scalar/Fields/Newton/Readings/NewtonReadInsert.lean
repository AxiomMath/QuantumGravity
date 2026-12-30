import QG.Scalar.Fields.Newton.Cubic.NewtonCubicInsertion
import QG.Scalar.Fields.Newton.Readings.NewtonReadColumns

/-! The exact Newton readout columns on the joint energy and occupation core. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private count_cut_mono count_cut_iff_tail_zero from QG.Scalar.Fields.Newton.Profiles.NewtonProfileCount
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
open private additive_linear_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower
open private joint_power_wave from QG.Boson.JointFlight

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

private theorem read_additive_count (S : Sectors H) (c : Constants)
    {w : Space3 → ℝ} (hw : Measurable w) {u y : H.E}
    (hy : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) u y)
    (a : ℝ) (hu : (S.fock c.hbar).number.P (Iic a) u = u) :
    (S.fock c.hbar).number.P (Iic a) y = y := by
  let F := S.fock c.hbar
  have hGraph := ((sharpAdditiveObservable w hw).spectral_graph S freqMeas u y).mp hy
  apply S.ext
  intro n
  have hInput := F.count (Iic a) measurableSet_Iic n u
  rw [hu] at hInput
  filter_upwards [F.count (Iic a) measurableSet_Iic n y, hInput, hGraph n]
    with k hCut hInput hGraph
  change S.wave n (F.number.P (Iic a) y) k =
    (if (n : ℝ) ∈ Iic a then S.wave n y k else 0) at hCut
  change S.wave n u k = (if (n : ℝ) ∈ Iic a then S.wave n u k else 0) at hInput
  rw [hCut]
  by_cases hn : (n : ℝ) ∈ Iic a
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn] at hInput ⊢
    rw [hGraph, hInput, smul_zero]

private theorem read_linear_count (S : Sectors H) (c : Constants)
    {g : Amp} (hg : Amplitude g) (hgW : Amplitude (weightAmp (labelWeight 1) g))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • g)))
    (a : ℝ) (v : movingEnergyCore (S.fock c.hbar).energy) {y : H.E}
    (hy : Graph X.operator v.val y)
    (hv : (S.fock c.hbar).number.P (Iic a) v.val = v.val) :
    (S.fock c.hbar).number.P (Iic (a+1)) y = y := by
  let F := S.fock c.hbar
  have hTail : F.number.P (Ioi (a+1-1)) v.val = 0 := by
    rw [add_sub_cancel_right]
    exact (count_cut_iff_tail_zero F.number a v.val).mp hv
  have hZero : Graph X.operator (F.number.P (Ioi (a+1-1)) v.val) 0 := by
    rw [hTail]
    exact ⟨X.operator.domain.zero_mem, X.operator.map_zero⟩
  have hEnergy : Graph (F.energy.power 1) v.val (movingCorePower F.energy 1 v) := by
    simpa only [Nat.cast_one] using movingCorePower_graph F.energy 1 v
  apply (count_cut_iff_tail_zero F.number (a+1) y).mpr
  simpa only [map_zero] using QG.Scalar.Integration.ordinaryStone_project_strictCountTail S c.quantum 0 hg hgW
    hX (a+1) hEnergy hy hZero

private theorem read_additive_joint_im (S : Sectors H) (c : Constants)
    {w : Space3 → ℝ} (hw : Measurable w) (p : ℝ) {v x y : H.E}
    (hx : Graph ((S.jointEnergy c.hbar 1).power p) v x)
    (hy : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y) :
    (⟪x,y⟫_ℂ).im = 0 := by
  let A := sharpAdditiveObservable w hw
  have hxWave := (joint_power_wave S c.hbar 1 p v x).mp hx
  have hyWave := (A.spectral_graph S freqMeas v y).mp hy
  apply (Complex.hasSum_im (S.inner x y)).unique
  apply hasSum_zero.congr_fun
  intro n
  let r (k : Shell n) : ℝ := (1 + (shellEnergy c.hbar 1).value n k)^p
  let s (k : Shell n) : ℝ := A.value n k
  have hReal : sectorInner (S.wave n x) (S.wave n y) =
      ((∫ k, ∑ i, r k * s k * ‖S.wave n v k i‖^2) : ℝ) := by
    rw [sectorInner, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hxWave n, hyWave n] with k hxk hyk
    rw [hxk, hyk, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change conj ((r k : ℂ) * S.wave n v k i) * ((s k : ℂ) * S.wave n v k i) =
      ((r k * s k * ‖S.wave n v k i‖^2 : ℝ) : ℂ)
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    ring
  rw [hReal, Complex.ofReal_im]

private theorem read_column_lift (c : Constants) :
    let S := completedSectors
    let E := (S.fock c.hbar).energy
    let J := S.jointEnergy c.hbar 1
    let N := (S.fock c.hbar).number
    let U := newtonJointToFree S c
    ∀ (P : Module.End ℂ (movingEnergyCore E)),
      (∀ a ≥ (0 : ℝ), ∀ u : movingEnergyCore E, N.P (Iic a) u.val = u.val →
        N.P (Iic (a+11)) (P u).val = (P u).val) →
      (∀ p : ℕ, ∃ C ≥ (0 : ℝ), movingCoreBound P 0 1 C ∧ movingCoreBound P p (p+1) C) →
      ∃ P' : Module.End ℂ (movingEnergyCore J), (∀ v, U (P' v) = P (U v)) ∧
        ∀ (p : ℕ) (C : ℝ), 0 ≤ C → movingCoreBound P 0 1 C → movingCoreBound P p (p+1) C →
          movingCoreBound P' p (p+4) ((newton_cubic_lift p 1).choose * C) := by
  intro S E J N U P hCount hFree
  let P₀ := (movingEnergyCore E).subtype.comp (P.comp U)
  have hPrice (p : ℕ) (v : movingEnergyCore J) {C : ℝ} (hC : 0 ≤ C)
      (hBase : movingCoreBound P 0 1 C) (hAt : movingCoreBound P p (p+1) C) :
      J.graphBound (p : ℝ) (P₀ v)
        ((newton_cubic_lift p 1).choose * C * ‖movingCorePower J (p+4) v‖) :=
    (newton_cubic_lift p 1).choose_spec.2 c P hC hBase hAt hCount (U v)
      (movingCorePower_graph J (p+4) v)
  have hRange (v : movingEnergyCore J) : P₀ v ∈ movingEnergyCore J := by
    apply (Submodule.mem_iInf _).mpr
    intro p
    obtain ⟨C, hC, hBase, hAt⟩ := hFree p
    obtain ⟨_, hy, _⟩ := hPrice p v hC hBase hAt
    exact hy.1
  let P' := P₀.codRestrict (movingEnergyCore J) hRange
  refine ⟨P', fun _ => rfl, ?_⟩
  intro p C hC hBase hAt v
  obtain ⟨y, hy, hNorm⟩ := hPrice p v hC hBase hAt
  rw [graphUnique (movingCorePower_graph J p (P' v)) hy]
  exact hNorm

/-- The additive and Stone readout columns lift to the joint core with their
original actions and four-order graph prices. The weighted diagonal entry
of the additive column is real at every order. -/
theorem newton_read_insert (c : Constants) {κ : ℝ} (hκ : 0 < κ)
    {w : Space3 → ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {f : Amp} (hf : Amplitude f) (hfW : ∀ j, Amplitude (weightAmp (labelWeight j) f)) :
    let S := completedSectors
    let E := (S.fock c.hbar).energy
    let J := S.jointEnergy c.hbar 1
    let U := newtonJointToFree S c
    ∀ (A : Module.End ℂ (movingEnergyCore E)) (X : Spectrum completedHilbert)
      (B : Module.End ℂ (movingEnergyCore E)),
      Stone X (fun t => S.displacement (t • (Complex.I • weightAmp w f))) →
      (∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v.val (A v).val) →
      (∀ v, Graph X.operator v.val (B v).val) →
      ∃ A' B' : Module.End ℂ (movingEnergyCore J),
        (∀ v, U (A' v) = A (U v)) ∧ (∀ v, U (B' v) = B (U v)) ∧
        (∀ (p : ℕ) v, (⟪movingCorePower J (p+p) v,(A' v).val⟫_ℂ).im = 0) ∧
        ∀ (p : ℕ) (C : ℝ), 0 ≤ C →
          (movingCoreBound A 0 1 C → movingCoreBound A p (p+1) C →
            movingCoreBound A' p (p+4) ((newton_cubic_lift p 1).choose * C)) ∧
          (movingCoreBound B 0 1 C → movingCoreBound B p (p+1) C →
            movingCoreBound B' p (p+4) ((newton_cubic_lift p 1).choose * C)) := by
  intro S E J U A X B hX hA hB
  let N := (S.fock c.hbar).number
  let g : Amp := Complex.I • weightAmp w f
  have hg : Amplitude g := amplitude_smul _
    (moving_amplitude_energy_domination hw hκ.le hW hf (selectedReceiver_freeLabel hf (hfW 1))).1
  have hgW : Amplitude (weightAmp (labelWeight 1) g) :=
    (additive_linear_budget hw hκ.le hW hf (by decide : 1 + 1 ≤ 2) (hfW 2)).1
  have hAdd (a : ℝ) (_ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) (A u).val = (A u).val :=
    count_cut_mono N (by linarith) (read_additive_count S c hw (hA u) a hu)
  have hLin (a : ℝ) (_ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) (B u).val = (B u).val :=
    count_cut_mono N (by linarith) (read_linear_count S c hg hgW hX a u (hB u) hu)
  have hFree (p : ℕ) : ∃ C ≥ (0 : ℝ), ∀ m ≤ p,
      movingCoreBound A m (m+1) C ∧ movingCoreBound B m (m+1) C := by
    obtain ⟨D, hD, columns⟩ := newton_read_columns S c (p+1)
    obtain ⟨A₀, X₀, B₀, hX₀, hA₀, hB₀, hCost⟩ := columns hκ hw hW hf hfW
    have hSameA : A₀ = A := by
      apply LinearMap.ext
      intro v
      exact Subtype.ext (graphUnique (hA₀ v) (hA v))
    have hSameB : B₀ = B := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      apply smul_right_injective completedHilbert.E Complex.I_ne_zero
      exact ((hX₀.2 _ _).mpr (hB₀ v)).unique ((hX.2 _ _).mpr (hB v))
    let C := D * κ * normAmp (weightAmp (labelWeight (p+1+1)) f)
    refine ⟨max κ C, hκ.le.trans (le_max_left _ _), ?_⟩
    intro m hm
    rw [← hSameA, ← hSameB]
    exact ⟨movingCoreBound_mono (le_max_left _ _) (hCost m (Nat.lt_succ_of_le hm)).1,
      movingCoreBound_mono (le_max_right _ _) (hCost m (Nat.lt_succ_of_le hm)).2⟩
  obtain ⟨A', hA', hAPrice⟩ := read_column_lift c A hAdd fun p => by
    obtain ⟨C, hC, hPrice⟩ := hFree p
    exact ⟨C, hC, (hPrice 0 (Nat.zero_le p)).1, (hPrice p le_rfl).1⟩
  obtain ⟨B', hB', hBPrice⟩ := read_column_lift c B hLin fun p => by
    obtain ⟨C, hC, hPrice⟩ := hFree p
    exact ⟨C, hC, (hPrice 0 (Nat.zero_le p)).2, (hPrice p le_rfl).2⟩
  refine ⟨A', B', hA', hB', ?_, fun p C hC => ⟨hAPrice p C hC, hBPrice p C hC⟩⟩
  intro p v
  have hGraph := hA (U v)
  rw [← hA' v] at hGraph
  exact read_additive_joint_im S c hw _ (movingCorePower_graph J (p+p) v) hGraph

end QG.Scalar.Fields
