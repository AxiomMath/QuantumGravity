import QG.Scalar.Measurements.Stations.Writing.StationWriterBand
import QG.Scalar.Measurements.Stations.Recovery.StationSwitchBudget

/-! A single comparison at all times of the stationary writer pulse. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

open Filter Set
open QG.ScalarModel.Stations (groupAt)
open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open scoped Classical InnerProductSpace Interval
variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open StationSharpRows

/-- The given ordinary evolution is compared to isolated pulses for every
stop. Both central and moving insertion costs use the same polynomial. -/
theorem stationWriterPrefixes (P : Prior e χ b H) (w : Field x)
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) {ρ M M₀ : ℝ}
    (hb : 0 < b) (hC : 0 < C) (hρ : 0 < ρ) (hM : 0 < M) (hM₀ : 1 ≤ M₀)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ K > (0:ℝ), ∃ δ ζ : ℕ → ℝ,
    (∀ N, 0 < δ N ∧ 0 < ζ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    rapid atTop (fun N : ℕ => (N:ℝ)) ζ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {k : Scale N} (A : Slots P k),
    (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
    ∀ {L : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
      {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
      (copies : StationCopies x Z) (row : Fin k.s → ι), Function.Injective row →
    StationPulseBounds (W β).h (W β).σ M₀ →
    (∀ i, ∀ s ∈ Icc (-(W β).σ) (W β).σ, StationBandFrame (Z (row i)) N M (η N)
      (returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k i none) s)) →
    ∀ V : ℝ → Unitary Y Y, StationSolution (fun t => ∑ i, B.writeDrive sh sectors basis hx i t) 0 V →
    let G := B.writeDrive sh sectors basis hx
    let R := K*(N:ℝ)^16
    let ε := 4*ζ N*(2+R)
    let close := fun i (Q : Op Y) => ‖Q‖ ≤ 1 ∧ StationWeylCost (originalSectors x) B.R Q R ∧
      StationColumnChange x B.R ((copies.common.install B.R).left.pull Q)
        (((copies.own (row i)).install B.R).left.pull Q) ε
    (∀ i t, (G i t).adjoint = -G i t) ∧ (∀ i t, ‖G i t‖ ≤ M₀/(W β).σ*2) ∧
    (∀ i, close i (B.writeCut i)) ∧
    (∀ s ∈ Icc (-(W β).σ) (W β).σ, ∀ i, close i (B.movingCut sh sectors basis hx i s)) ∧
    ∃ U : Fin k.s → ℝ → Unitary Y Y, (∀ i, StationSolution (G i) 0 (U i)) ∧
    ∀ t ∈ Icc 0 (3*(W β).σ),
      StationWeylCost (originalSectors x) B.R (unitaryOp (V t)) R ∧
      StationColumnChange x B.R ((copies.common.install B.R).left.pull (unitaryOp (V t)))
        (Finset.univ.toList.map (fun i => ((copies.own (row i)).install B.R).left.pull
          (unitaryOp (U i t)))).prod (δ N) := by
  have h₀ := zero_lt_one.trans_le hM₀
  obtain ⟨J,hJ,hCosts⟩ := stationSwitchBudget hb hC hρ hM h₀
  let H₀ := max J P.time
  have hJH : J ≤ H₀ := le_max_left _ _
  have hTH : P.time ≤ H₀ := le_max_right _ _
  have hH := hJ.trans_le hJH
  obtain ⟨δ,hδ,hd,hBand⟩ := stationBandProduct hM hH 16 hη hr
  obtain ⟨ζ,hζ,hz,hMove⟩ := stationCopyChanges hM hη hr
  refine ⟨H₀^2,by positivity,δ,ζ,fun n => ⟨hδ n,hζ n⟩,hd,hz,?_⟩
  filter_upwards [hBand,hMove,eventually_gt_atTop 0] with N hN hMoveN hn
  intro k A hrows hcols L C₅ E T D W β Y B ι Z _ copies row hinj hp hf V hv G R ε close
  let σ := (W β).σ
  have hσ : 0 < σ := (W β).length.2.2.1.1
  have hEnd : 3*σ ≤ H₀ := (W β).length.2.2.2.le.trans hTH
  let cost := writerCost (k := k) (C := C) M
  let a := M₀/σ
  have ha : 0 < a := div_pos h₀ hσ
  have hCosts₀ (i) : 0 ≤ cost i := by
    unfold cost writerCost stationSwitchCost
    positivity
  have hSum : (∑ i, (a*2 + a*cost i)) ≤ H₀*(N:ℝ)^16 :=
    ((hCosts hn k A.layout hrows hcols).1 σ hσ (W β).length.1).trans
      (mul_le_mul_of_nonneg_right hJH (by positivity))
  have hR (i) : cost i ≤ R := by
    have hi : a*cost i ≤ H₀*(N:ℝ)^16 :=
      (le_add_of_nonneg_left (mul_nonneg ha.le zero_le_two)).trans
        ((Finset.single_le_sum (f := fun j => a*2+a*cost j)
          (fun j _ => add_nonneg (by positivity) (mul_nonneg ha.le (hCosts₀ j)))
          (Finset.mem_univ i)).trans hSum)
    have hOne : 1 ≤ H₀*a := by
      rw [show a = M₀/σ from rfl, ← mul_div_assoc,le_div_iff₀ hσ,one_mul]
      exact (show σ ≤ H₀ by linarith only [hσ,hEnd]).trans (le_mul_of_one_le_right hH.le hM₀)
    exact (le_mul_of_one_le_left (hCosts₀ i) hOne).trans
      (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hi hH.le).trans_eq (by dsimp [R]; ring))
  have hF : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  have hG (i) := B.writeDrive_band sh sectors basis hx hΦ i hM.le hp (hf i)
  have hCut (i) {g : ℝ → AxisIndex ↥(groupAt k i none) → Amp}
      (D₀ : Return B.writeLab (W β).T (groupAt k i none) g) (t : ℝ)
      (hg : StationBandFrame (Z (row i)) N M (η N) (g 0)) :
      close i (stationWaitedCut B.J₀ D₀ (B.writeExchange i).cut L 0 t) := by
    obtain ⟨h₁,h₂,h₃⟩ := B.waitedCut_band sectors hF i D₀ t hM.le hg
    have hCost := h₃.mono (hR i)
    refine ⟨h₁,hCost,(hMoveN copies (row i) hg h₂ hCost).mono ?_⟩
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right zero_le_two h₁) le_rfl)
      (mul_nonneg (by norm_num) (hζ N).le)
  refine ⟨fun i => (hG i).skew,fun i => (hG i).bound,?_,?_,?_⟩
  · exact fun i => hCut i (B.writerReturn i) (2*σ) (hf i 0 ⟨neg_nonpos.mpr hσ.le,hσ.le⟩)
  · intro s hs i
    apply hCut i (B.writeReturn sh sectors basis hx i (2*σ+s)) (2*σ+s)
    change StationBandFrame _ _ _ _ (returnedGroup w S _ _ (2*σ) _ _ (2*σ+s-2*σ))
    rw [show 2*σ+s-2*σ = s by ring]
    exact hf i s hs
  let G' := fun i : Fin k.s × Unit => G i.1
  have hprod : StationBandProduct B.R copies row (fun t => ∑ i, G i t) G 0 (3*σ) R (δ N) := by
    have hA := hN B.R copies row hinj G' (fun _ => a*2) (fun i => a*cost i.1)
      (fun i => hG i.1) (by simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using hSum)
      (fun i j hij _ _ s => (B.writerApart sh sectors basis hx i j hij s).1)
      0 (3*σ) (by rwa [sub_zero])
    simpa only [G',Fintype.sum_prod_type,Fintype.sum_unique] using hA
  obtain ⟨V',U,hv',hu,hV',hU,h⟩ := hprod
  have hSkew (t : ℝ) : (∑ i, G i t).adjoint = -∑ i, G i t := by
    simp only [map_sum,show ∀ i, (G i t).adjoint = -G i t from fun i => (hG i).skew t,
      Finset.sum_neg_distrib]
  have he : V' = V := by
    funext t
    ext v
    exact congrFun (skewODE_unique hSkew (fun s => hV' s v) (fun s => hv.2 s v)
      ((hv' v).trans (hv.1 v).symm)) t
  subst V'
  refine ⟨U,fun i => ⟨hu i,hU i⟩,?_⟩
  intro t ht
  obtain ⟨h₁,h₂,_⟩ := h t ht
  exact ⟨h₁,h₂.mono (by linarith only [hδ N])⟩

end QG.Scalar.Measurements.Stations
