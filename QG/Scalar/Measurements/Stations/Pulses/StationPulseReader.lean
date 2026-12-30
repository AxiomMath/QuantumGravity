import QG.Scalar.Measurements.Stations.Readout.StationSharpRowsStock
import QG.Scalar.Measurements.Stations.Readout.StationRowSynthesis

/-! The moving programmed pulse after the full chronological sharp prefix. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3600000

/-- The expansion is simultaneous over the bare space after every enabled
earlier row. The calibration error enters through the true and predicted
covariances, with one logarithmic loss in the number of rows. -/
theorem stationPulseReader {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m)
    (hM : 1 ≤ Real.sqrt 2*m) (hN : 2*(n:ℝ)+1 ≤ Real.sqrt 2*m) :
    let M := Real.sqrt 2*m
    ∃ U ≥ M, ∃ L₀ ≥ M, ∃ K ≥ (1:ℝ),
    ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
      {N : ℕ} {k : Scale N} {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    k.level = n → ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
      x.θ.boundary = sh.boundary sectors basis →
    ∀ (mask : Mask) (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows),
    let g := returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i)
    ∀ (S' : ∀ s, Return B.readLab (D.frame r i) (A.layout.group i) (fun _ => g s))
      {d ω ε δ ν : ℝ}, 1 ≤ d → 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      D.σ*ω*d ≤ M → L₀*(ω*D.σ) ≤ 1 → 8*L₀^3*(L₀*(ω*D.σ)) ≤ 1/2 →
      ((A.layout.group i).card:ℝ) ≤ M*d → L₀*d ≤ (⌊C*k.cols⌋₊:ℝ) →
      0 ≤ δ → Real.sqrt 2*δ ≤ ν → 0 ≤ ν → ν ≤ 1/2 → ν ≤ ε →
    ∀ j : ℕ, (stationEarlier D mask r hr i).length + 1 ≤ 2^j →
      (j:ℝ)*(2*U*(Real.sqrt 2*δ)) ≤ ν →
    ∀ (a a' : AxisIndex A.layout.Ports → Amp), StationPulseTaylor g D.σ ω m →
    StationRowSynthesis (stationRowWriterAxes (W β)) (stationRowWriterAxes (W (T.estimate r)))
      a (stationRowReaderAxes D β r) a' (stationRowReaderAxes D (T.estimate r) r)
      g (stationPredictionReaderAxes D r i) (stationVelocity (D.quadratic r i)) m ω δ ν →
    let F := B.read mask r i
    let cut := fun s => stationWaitedCut B.J₁ (S' s) (B.readCut mask r i) L T.finish (D.date r i+s)
    let inputs := B.before mask r hr i '' B.inputs
    (∀ y, F (F y) = y) ∧
    ∀ dates : Finset ℝ, (↑dates : Set ℝ) ⊆ Icc (-D.σ) D.σ →
      ∃ μ : ℝ, D.σ^2 * |μ| ≤ K*ε^2 ∧ ∀ v ∈ inputs, ∃ x y z : Y.E,
        D.σ*‖x‖ ≤ K*ε ∧ D.σ^2*‖y‖ ≤ K*ε^2 ∧ D.σ^2*‖z‖ ≤ K*ε^2 ∧
        D.σ^2*‖y - (μ:ℂ) • v‖ ≤ K*ε^3 ∧ (∀ u ∈ (∅ : Set Y.E), ⟪u,x⟫_ℂ = 0) ∧
        ∀ s ∈ dates, StationPulseVariation F (cut s) v x y z D.σ s (K*ε^3) := by
  intro M
  obtain ⟨U,hU,G,hG,hProgram⟩ := stationRowReaderProgram hM
  have hG₁ : 1 ≤ G := hM.trans hG
  let M' := G*M
  have hMM' : M ≤ M' := le_mul_of_one_le_left (zero_le_one.trans hM) hG₁
  have hGM' : G ≤ M' := le_mul_of_one_le_right (zero_le_one.trans hG₁) hM
  obtain ⟨L₀,hL₀,K,hK,hBare⟩ := stationPulseBare hn (hM.trans hMM')
  refine ⟨U,hU,L₀,hMM'.trans hL₀,K,hK,?_⟩
  intro c x w e b χ H P S N k C₅ L C A E T D W β Y B hLevel sh sectors basis hx
    mask r hr i g S' d ω ε δ ν hd hω hε hSmall hSize hScale hρ hClose hCard hCap
    hδ hδν hν hHalf hνε j hLength hLog a a' hTaylor hSyn F cut inputs
  subst n
  have hσ : 0 < D.σ := D.pulseLaw.1
  have hWait := stationPulseWait (ι := A.layout.Ports) x B.reader (stationReaderFlagKey A.layout) B.scale
  have hRow := B.readRow mask r i
  refine ⟨(hRow.cut (B.readerReturn r i) B.J₁ hWait T.finish (D.date r i)).1,?_⟩
  intro dates hdates
  let dates' := insert (0:ℝ) dates
  have ht : (↑dates' : Set ℝ) ⊆ Icc (-D.σ) D.σ := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨neg_nonpos.mpr hσ.le,hσ.le⟩
    · exact hdates hs
  obtain ⟨Z,E₂,U₀,V₀,A₀,B₀,A₁,B₁,Y₀,Y₁,hI,hu,hv,hb,hb',hy,hy',hU₀,hV₀,hA₀,hA₁,
    nu,nv,na,nb,na',nb',huv,hba,hba',haa',nR,ny,hRy,nD,ny',hDy,hJet₁,hJet₂,nE,hDates⟩ :=
    hSyn.chart w B.readLab hm hω hδ hν hTaylor dates' ht
  obtain ⟨hbCode,T₀,H₁,J,e₀,e₁,hJ,ho,hAxes,he,hLevels,hInput⟩ :=
    B.coordinates sh sectors basis hx mask r hr i Z.ambient Z.symplectic hI U₀ B₀ hu hb
  have hReader (l : StationRows.Group k A.layout.rows) (p : AxisIndex ↥(A.layout.group l)) :
      stationPredictionReaderAxes D r l p =ᵐ[volume] ∑ z, B₁ z (p.1.val,p.2) • Z.ambient z := by
    unfold stationPredictionReaderAxes
    rw [← stationRowReaderAxes_group]
    exact hb' (p.1.val,p.2)
  have hOne {κ : Type} {R : Matrix κ κ ℝ} {d₁ d₂ : DecidableEq κ}
      (h : R = @One.one _ (@Matrix.one κ ℝ d₁ _ _)) :
      R = @One.one _ (@Matrix.one κ ℝ d₂ _ _) :=
    h.trans (congrArg (fun dec => @One.one _ (@Matrix.one κ ℝ dec _ _))
      (Subsingleton.elim d₁ d₂))
  obtain ⟨hP,_,_,hGap⟩ := hProgram hN D W B.scale mask r hr i Z hI U₀ V₀ A₀ B₀ A₁ B₁ Y₀ Y₁
    (fun _ p => hv (p.1.val,p.2)) hReader hy hy' j hLength
    (hOne hU₀) (hOne hV₀) (hOne hA₀) (hOne hA₁)
    nu nv na nb na' nb' huv hba hba' haa' hδν hLog hHalf hω nR ny hRy nD ny' hDy 0
  have hd₀ := zero_le_one.trans hd
  have hG₀ := zero_le_one.trans hG₁
  have hWiden {z : ℝ} (hz : 0 ≤ z) : M*z ≤ M'*z := mul_le_mul_of_nonneg_right hMM' hz
  have hp := hCard.trans (hWiden hd₀)
  rw [Fintype.card_coe, ← he] at hGap
  have hPay : G*((A.layout.group i).card:ℝ)*ω*ν ≤ M'*d*ω*ε := by
    have hCount : G*((A.layout.group i).card:ℝ) ≤ M'*d :=
      (mul_le_mul_of_nonneg_left hCard hG₀).trans_eq (mul_assoc G M d).symm
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCount hω) hνε hν
      (mul_nonneg (mul_nonneg (zero_le_one.trans (hM.trans hMM')) hd₀) hω)
  let α := k.Ports ⊕ (Fin Z.modes ⊕ A.layout.Ports)
  let bits := fun z : k.Codewords => (Sum.elim (fun l => some (z l)) (fun _ => none) : α → Option Bit)
  let port := fun p : ↥(A.layout.group i) => (Sum.inr (.inr p.val) : α)
  have hPort : Function.Injective port := fun _ _ h => Subtype.ext (Sum.inr.inj (Sum.inr.inj h))
  have hq : ∀ j l, (bits 0 l).isSome = (bits j l).isSome := by
    intro j l
    cases l <;> rfl
  have hCalc := hBare sh sectors basis hx hRow hWait B.J₁ B.R J B.field₁ hJ T.finish (D.date r i)
    (B.readerReturn r i) S' dates' (Finset.mem_insert_self ..) hd hσ hω hε hSmall hSize
    (hScale.trans hMM') hρ hClose hp hCap Z E₂ hI hTaylor.1 hJet₁ hJet₂ (nR.trans hMM')
    (nD.trans (hWiden hω)) (nE.trans (hWiden (sq_nonneg _))) (by
      intro s hs
      obtain ⟨X,hX,nX,h₁,h₂,h₃⟩ := hDates s hs
      exact ⟨abs_le.mpr (ht hs),X,hX,nX.trans hMM',
        h₁.trans (hWiden (mul_nonneg hω (abs_nonneg _))),h₂.trans (hWiden (sq_nonneg _)),
        h₃.trans (hWiden (by positivity))⟩)
    T₀ (bits 0) bits ho hbCode hq (B.before mask r hr i) _ (stationStockAxes port)
    e₀ e₁ inputs ∅ (hP.trans hGM') ((stationStockAxes_norm port hPort).trans (hM.trans hMM'))
    hAxes hLevels (hGap.trans hPay) hInput (fun _ hu => (Set.notMem_empty _ hu).elim)
  obtain ⟨μ,hμ,hVar⟩ := hCalc
  refine ⟨μ,hμ,?_⟩
  intro v hv
  obtain ⟨x,y,z,hx,hy,hz,hm,hOrth,hv⟩ := hVar v hv
  exact ⟨x,y,z,hx,hy,hz,hm,hOrth,fun s hs => hv s (Finset.mem_insert_of_mem hs)⟩

end QG.Scalar.Measurements.Stations
