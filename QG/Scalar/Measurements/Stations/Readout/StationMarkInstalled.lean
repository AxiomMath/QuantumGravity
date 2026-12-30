import QG.Scalar.Measurements.Stations.Readout.StationMarkAlignment
import QG.Scalar.Measurements.Stations.Readout.StationSharpLists
import QG.Scalar.Measurements.Stations.Readout.StationSharpRate

/-! Uniform marked number transport for the installed writer. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

open private readerSynthesis_add readerSynthesis_of_axisBounds
  from QG.Scalar.Measurements.Stations.Readout.StationReaderAlignment
open private sharpChart_symplectic from QG.Scalar.Measurements.Stations.Readout.StationSharpChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

/-- A uniform correction of the installed writer aligns every number column
with the ideal selected field ladders. -/
theorem stationMarkInstalled {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    {b γ G : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hG : 0 ≤ G)
    {n : ℕ} (hn : 14 ≤ n) :
    ∃ K ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {χ : Test} {H : Harmonics}
      {P : Prior e χ b H} {k : Scale N} (A : Slots P k),
    k.level = n → (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    ∀ {w : Field x} {L C : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    (W β).approximationError ≤ pilotDecay N 6 →
    ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
    x.θ.boundary = sh.boundary sectors basis →
    let f := fun i s => (P.right β.val β.property).f (A.sample β i s)
    stationBoundedAxesOn N b G f →
    ∀ Z : Columns x.H (k.Ports → ℕ),
    (∀ i s p (v : Z.rem.E), Graph (w.freeΦ (Real.sqrt 2 • f i s)).operator (Z.V p v)
      (stationMomentStep s (p i) true • Z.V (changeNumber p i (p i+1)) v +
       stationMomentStep s (p i) false • Z.V (changeNumber p i (p i-1)) v)) →
    ∃ V : Unitary Y Y, (∀ y ∈ B.inputs, ‖V y - B.written y‖ ≤ K*pilotDecay N (3/2)) ∧
      ∀ (i : k.Ports) p m r y, B.R.left.pull (stationMarkMove Z i p m) (V (B.number r y)) =
        if r i = p then V (B.number (changeNumber r i m) y) else 0 := by
  let M := Real.sqrt 2 * (G+1)
  have hM : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num))
      (le_add_of_nonneg_left hG)
  obtain ⟨K₀,hK₀,transport⟩ := stationPrior_transport hF
  obtain ⟨H₀,hH₀,align⟩ := stationMarkAlignment hn hM
  obtain ⟨K,hK,rate⟩ := stationSharpRate (R := 0) hb hγ hK₀ le_rfl hM hH₀
  refine ⟨K,hK,?_⟩
  filter_upwards [rate] with N bound
  intro χ H P k A hLevel hRows hCols w L C C₅ E T D W β Y B hW sh sectors basis hx f hf Z hZ
  have hDecay (p : ℝ) : 0 ≤ pilotDecay N p := by unfold pilotDecay; positivity
  obtain ⟨δ,hδ,hWriter,_,hCount,_,hSmall,hTri,hCost,hPrice⟩ :=
    bound A.layout hRows hCols hW (hDecay 6) le_rfl (hDecay (31/8))
  let u := stationRowWriterAxes (W β)
  let a := fun j : AxisIndex k.Ports => f j.1 j.2
  have hu : Shift (fun i => u (i,false)) (fun i => u (i,true)) := by
    have h := stationReturnedGroup_shift S (P.z β.val) B.scale (2*(W β).σ) (W β).T Finset.univ
    refine ⟨fun i => h.1 ⟨i, Finset.mem_univ i⟩, fun i j => ?_⟩
    by_cases he : i = j <;>
      simpa only [u, stationRowWriterAxes, returnedGroup, Subtype.ext_iff, he, ite_true, ite_false] using
        h.2 ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩
  have haValid : ∀ j, Amplitude (a j) := stationAxis_valid hf.1
  have huValid : ∀ j, Amplitude (u j) := stationAxis_valid hu
  have hAxis (j : AxisIndex k.Ports) : normAmp (u j - a j) ≤ K₀*(W β).approximationError := by
    let U := S [(P.z β.val,2*(W β).σ)]
    have hInv (p : Amp) (hp : Amplitude p) : normAmp (U.inverse p) ≤ K₀*normAmp p :=
      ((((transport (P := P) β).1 _ (Set.Ioo_subset_Icc_self (stationWriter_inside (W β)))).1.2 p hp).2)
    have h := ((W β).installed.2.1 j).2.2.2
    rw [(W β).central j.1 j.2] at h
    simpa only [u, a, f, stationRowWriterAxes, add_zero, U] using
      stationReturnedAxis_error U B.scale (zero_le_one.trans hK₀) hInv
        (stationAxis_valid (W β).T.skew j) (haValid j) h
  have hError := fun j => amplitude_sub (huValid j) (haValid j)
  have hGap : stationSynthesisBound (u-a) δ :=
    (readerSynthesis_of_axisBounds hError hAxis).enlarge hWriter
  have haSize : stationSynthesisBound a G := hf.synthesisBound
  have huSize : stationSynthesisBound u (G+δ) := by
    rw [show u = a+(u-a) by abel]
    exact readerSynthesis_add haValid hError haSize hGap
  obtain ⟨d,g,J,hg,hI,hRep,_,hNorm⟩ :=
    stationMomentFrame (Sum.elim u a) (Sum.rec huValid haValid)
  let U : Matrix (AxisIndex (Fin d)) (AxisIndex k.Ports) ℝ := fun p j => J p (.inl j)
  let V₀ : Matrix (AxisIndex (Fin d)) (AxisIndex k.Ports) ℝ := fun p j => J p (.inr j)
  have hU (j : AxisIndex k.Ports) : u j =ᵐ[volume] ∑ p, U p j • g p := hRep (.inl j)
  have hV₀ (j : AxisIndex k.Ports) : a j =ᵐ[volume] ∑ p, V₀ p j • g p := hRep (.inr j)
  have hDiffRep (j : AxisIndex k.Ports) : (u-a) j =ᵐ[volume] ∑ p, (U-V₀) p j • g p := by
    simpa only [Pi.sub_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib] using (hU j).sub (hV₀ j)
  have hSize : Real.sqrt 2*(G+δ) ≤ M :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ.2) (Real.sqrt_nonneg _)
  have hUNorm := (stationMomentCoordinates g hNorm u U hU (add_nonneg hG hδ.1) huSize).2.trans hSize
  have hVNorm := (stationMomentCoordinates g hNorm a V₀ hV₀ hG haSize).2.trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.1) (Real.sqrt_nonneg _)).trans hSize)
  have hDiff := (stationMomentCoordinates g hNorm (u-a) (U-V₀) hDiffRep hδ.1 hGap).2
  have hWidth : H₀ * (Real.sqrt (Fintype.card (AxisIndex k.Ports) : ℝ) * (Real.sqrt 2*δ)) ≤
      H₀ * (Real.sqrt (Fintype.card (AxisIndex k.Ports) : ℝ) * (Real.sqrt 2*δ) +
        Real.sqrt (Fintype.card (AxisIndex A.layout.Ports) : ℝ) * (Real.sqrt 2*δ)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity [hδ.1])) (zero_le_one.trans hH₀)
  obtain ⟨V,hClose,hMove⟩ := align B hLevel sh sectors basis hx g hg hI a haValid Z hZ U V₀
    hU hV₀ (sharpChart_symplectic hg hu U hU) (sharpChart_symplectic hg hf.1 V₀ hV₀)
    hUNorm hVNorm hDiff N hCount hSmall hTri (hWidth.trans hCost)
  refine ⟨V,fun y hy => (hClose y hy).trans (hWidth.trans ?_),hMove⟩
  simpa only [mul_zero,add_zero] using hPrice

end QG.Scalar.Measurements.Stations
