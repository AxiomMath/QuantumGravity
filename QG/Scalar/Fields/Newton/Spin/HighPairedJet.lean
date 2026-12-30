import QG.Scalar.Fields.Newton.Spin.HighWickJet
import QG.Scalar.Fields.Newton.Spin.HighSpinMovingSandwich
import QG.Scalar.Fields.Newton.Spin.HighSpinFirst
import QG.Scalar.Fields.Newton.Spin.HighSpinQuadratic
import QG.Scalar.Fields.Newton.Spin.HighSpinSmooth
import QG.Scalar.Fields.Newton.Spin.HighLinePair
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDiagonal
import QG.Scalar.Fields.Newton.Spin.NewtonSpinEvaluation
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProject

/-! The moving polynomial of a physical Cartesian kernel and its
reverse on the fixed common domain. Both count windows are present. -/

noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation
open private jet_line_broad from QG.Scalar.Fields.Newton.Spin.HighLinePair
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3100000

private theorem high_shell_continuous {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hc : Continuous (fun s => ampLp (f s))) {L r : ℝ} (hu : 0 < L/r) :
    Continuous (fun s => ampLp (newtonShellLabel (f s) L r)) := by
  let y := fun s => newtonShellLabel (f s) L r
  have hy (s : ℝ) : Amplitude (y s) := line_valid (dilate_valid hu (hf s)) _
  refine continuous_iff_continuousAt.mpr fun s => ?_
  apply (ampLp_tendsto hy (hy s)).mpr
  have hd (t : ℝ) : normAmp (y t - y s) = |L/r| * normAmp (f t - f s) := by
    have hSub : dilate (L/r) (f t - f s) = dilate (L/r) (f t) - dilate (L/r) (f s) := by
      funext k i
      simp only [dilate,Pi.sub_apply,mul_sub]
    dsimp only [y,newtonShellLabel]
    rw [← smul_sub,← hSub,normAmp_real_smul _ (dilate_valid hu (amplitude_sub (hf t) (hf s)))]
    simp only [normAmp,dilate_pair hu]
  simp_rw [hd]
  simpa only [mul_zero] using
    ((ampLp_tendsto hf (hf s)).mp (hc.continuousAt (x := s)).tendsto).const_mul |L/r|

variable (c : Constants) (j : ℕ) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "x" => RadialRegistration.base c
local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- All orders of the paired row in the moving shell frame. The same
coefficient curve realizes the scalar, the ordinary first variation,
the symmetric Hamiltonian and the projected polynomial identity. -/
theorem high_paired_wick_jet (hCont : ∀ d e, Continuous (K d e))
    (hAnn : ∀ d e {z}, K d e z ≠ 0 →
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j 1) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j 1))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0) :
    HighWickJet c j a
      (fun _ hr => trialPairedWindowedFockRow x hV hR hmK hC hK hr hB (trialAnnularEnergyWindow j a))
      (newtonPairedValue c hR hmK hC hK) := by
  let U := newtonSpinRow c hR hmK hC hK
  let N := (m+2)+(n+2)
  have hm : 1 ≤ m+2 := by omega
  have hn : 1 ≤ n+2 := by omega
  let M := ((j:ℝ)+1)^7
  have hN : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hM : 1 ≤ M := one_le_pow₀ hN
  obtain ⟨F,hF,first⟩ := high_spin_first_supported S c j hM
  obtain ⟨W,_,_,value⟩ := newton_paired_wick_column c j hR hmK hC hK hCont hAnn ha hB hSupport
  obtain ⟨H,hH,sandwich⟩ := high_spin_moving_sandwich c j (m+2) (n+2) ha
  choose d hd G hG get using fun l k => high_spin_coefficient S c j l k hM
  let price := fun l k => G l k * (H*‖U‖)
  have hH₀ := zero_le_one.trans hH
  have hp (l k) : 0 ≤ price l k := mul_nonneg (hG l k) (mul_nonneg hH₀ (norm_nonneg _))
  obtain ⟨b,hb,Y,hY,collect⟩ := high_spin_degree S c (m+2) (n+2) d price hd hp
  let op := 2 * trialAnnularRowPrice B (m+2) (n+2) (trialCartesianSpinPrice m n R C)
  let D := fun p => max (max Y (max W op)) (F p * (H*‖U‖ + H*‖U‖))
  have hYD (p) : Y ≤ D p := (le_max_left _ _).trans (le_max_left _ _)
  have hD (p) := hY.trans (hYD p)
  have hWD : max W op ≤ D 0 := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨b,hb,D,hD,N,?_⟩
  intro L r hL hr hLo hHi P
  have hL₀ := zero_lt_one.trans_le hL
  have hr₀ := zero_lt_one.trans_le hr
  have hu := div_pos hL₀ hr₀
  have hu₁ : L/r ≤ M := (div_le_iff₀ hr₀).mpr hLo
  have hu₂ : (L/r)⁻¹ ≤ M := by
    rw [inv_div]
    exact ((div_le_iff₀ hL₀).mpr hHi).trans (le_self_pow₀ hN (by decide : 7 ≠ 0))
  have hu₃ : 1 ≤ L/r*M := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hu).mp hu₂
  obtain ⟨hZ,hP,project⟩ := newton_spin_project x S rfl hR hmK hC hK j a hr hB hSupport
  let raw := trialCartesianFockSeries (x).F hV c hR hmK hC hK hr hB 0
  let Z := carry ((x).F.scaling r) (raw + raw.adjoint)
  refine ⟨Z,hZ.trans ((le_max_right _ _).trans hWD),hP,?_⟩
  intro f hf hw hc he hUpper
  let y := fun s => newtonShellLabel (f s) L r
  have hShell (s) := newton_shell_label_spec hL₀ hr₀ (hf s) (he s)
  have hy (s) : Amplitude (y s) := (hShell s).1
  have hE (s) : Amplitude (toEnergy c (y s)) := (hShell s).2.1
  have hBudget (s) : normAmp (toEnergy c (y s))^2 ≤ 4*c.mass*a := by
    rw [(hShell s).2.2, div_mul_eq_mul_div, div_le_iff₀ hr₀]
    have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    linarith only [hUpper s, mul_pos (mul_pos hMass ha) hr₀]
  obtain ⟨A,hAc,hA,expand⟩ := sandwich hy (high_shell_continuous hf hc hu) hE hBudget U
  let T := fun l k => (get l k hu hu₁ hu₃ (A l k) (hAc l k)).choose
  have spec (l k : ℕ) := (get l k hu hu₁ hu₃ (A l k) (hAc l k)).choose_spec
  let Dq := fun q s => ∑ z ∈ newtonSpinDegree (m+2) (n+2) q, T z.1 z.2 s
  have hT (l k) : HighSpinBand S c (l+k) (d l k) (price l k) (T l k) := by
    refine ⟨(spec l k).1,fun s => ((spec l k).2 s).1,?_⟩
    intro s E hEq u hu₀ v hv
    obtain ⟨hCap,hNorm⟩ := ((spec l k).2 s).2.1 E hEq u hu₀ v hv
    have pay : G l k * ‖A l k s‖ ≤ price l k :=
      mul_le_mul_of_nonneg_left (hA l k s) (hG l k)
    exact ⟨hCap,hNorm.trans (by gcongr)⟩
  have hBand (q) : HighSpinBand S c q b (D 0) (Dq q) := by
    have hh := collect T hT q
    refine ⟨hh.continuous,hh.symmetric,?_⟩
    intro s E hEq u hu₀ v hv
    obtain ⟨hCap,hNorm⟩ := hh.cap s E hEq u hu₀ v hv
    exact ⟨hCap,hNorm.trans (by gcongr; exact hYD 0)⟩
  have hFirst (s : ℝ) :
      let t := newtonShellValue (newtonPairedValue c hR hmK hC hK) L r
      ∃ g, NewtonJetLine S (f s) t g (Dq 1 s) (D 321) ∧
        (∀ p, normAmp (weightAmp (labelWeight p) g) ≤ D p) ∧
        ∀ q, g q ≠ 0 → (L/r)⁻¹ • q ∈ trialPhysicalAnnulus c j 1 := by
    intro t
    let B := fun l k => A l k s
    obtain ⟨g,hLine,hLabels,hSupport⟩ := first hm hn hu hu₁ hu₂ B (f s) t (Dq 1 s)
      ((hBand 1).symmetric s) (by
        intro g z hg hz v hv
        simp only [Dq,newtonSpinDegree_one hm hn,Finset.sum_insert
          (by decide : (1,0) ∉ ({(0,1)} : Finset (ℕ × ℕ))), Finset.sum_singleton,
          LinearMap.add_apply, Submodule.coe_add, inner_add_right]
        exact ((congrArg₂ (· + ·) (((spec 1 0).2 s).2.2.1 hg hz v hv)
          (((spec 0 1).2 s).2.2.1 hg hz v hv))).trans (by simp only [Nat.add_zero, Nat.zero_add,
            pow_one, ← add_mul, ← mul_add, B])) (by
        intro g hg u
        exact (newton_spin_diagonal c j hR hmK hC hK hAnn hu (hf s) hg u).trans
          (congrArg (fun z : ℂ => 2 * z.re) ((expand s (dilate_valid hu hg)
            (dilate_valid hu hg)).2 (u*(L/r)))))
    have hPrice (p) : F p * (‖B 1 0‖ + ‖B 0 1‖) ≤ D p :=
      (mul_le_mul_of_nonneg_left (add_le_add (hA 1 0 s) (hA 0 1 s)) (hF p)).trans (le_max_right _ _)
    exact ⟨g,hLine.mono (hPrice 321),(fun p => (hLabels p).trans (hPrice p)),hSupport⟩
  choose g hg hPrice hSupport using hFirst
  have hLine (s : ℝ) : BroadLine c (g s) (Dq 1 s) := jet_line_broad (hg s)
  have hQ := high_spin_pair_hessian c j m n hu A hAc T (hBand 2).symmetric
    (fun l k s u v => ((spec l k).2 s).2.2.1 u.2 v.2)
  refine ⟨Dq,hBand,?_,?_,?_,?_⟩
  · intro I
    refine ⟨⟨g,high_spin_smooth c j hu (hBand 1).continuous hLine hSupport I,
      fun s _ => hLine s⟩,?_⟩
    exact (hQ I).1
  · intro s
    refine (hQ Set.univ).2 s (Set.mem_univ s) _ _ ?_
    intro v u
    exact (newton_spin_diagonal c j hR hmK hC hK hAnn hu (hf s) v.2 u).trans
      (congrArg (fun z : ℂ => 2 * z.re) ((expand s (dilate_valid hu v.2)
        (dilate_valid hu v.2)).2 (u*(L/r))))
  · intro q hq s
    have hEmpty : newtonSpinDegree (m+2) (n+2) q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hl,hk,hql⟩ := (newtonSpinDegree_mem _ _ _ _).mp hz
      unfold N at hq
      omega
    simp only [Dq,hEmpty,Finset.sum_empty]
  intro s t V
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [t,newtonShellValue]
    rw [dite_eq_left (hy s)]
    exact (Complex.abs_re_le_norm _).trans (((value ⟨_,hy s⟩ (hE s) (hBudget s)).1).trans
      ((le_max_left _ _).trans hWD))
  · simp only [Dq,newtonSpinDegree_zero,Finset.sum_singleton]
    rw [show T 0 0 s = _ from ((spec 0 0).2 s).2.2.2 rfl (hf s)]
    dsimp only
    rw [(expand s (dilate_valid hu (hf s)) (dilate_valid hu (hf s))).1]
    exact congrArg (fun b : ℝ => (b:ℂ) • (1 : Module.End ℂ (movingEnergyCore J)))
      (newton_spin_centre c j hR hmK hC hK hAnn hu (hf s)).symm
  · exact ⟨g s,hg s,hPrice s⟩
  · apply high_spin_project_core S c (c.mass*(4*a*r)) V Z _
      (high_spin_polynomial S c N hb (hD 0) Dq hBand s _)
    exact newton_spin_evaluation S c j U hL₀ hr₀ (hf s) (hw s) P Z
      (fun l k => A l k s) (fun l k => T l k s) project
      (fun hf₁ hf₂ => (expand s (dilate_valid hu hf₁) (dilate_valid hu hf₂)).2 r⁻¹)
      (fun l k => ((spec l k).2 s).2.2.1)

end QG.Scalar.Fields
