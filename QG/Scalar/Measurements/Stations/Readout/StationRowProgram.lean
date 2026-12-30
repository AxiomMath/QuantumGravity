import QG.Scalar.Measurements.Stations.Readout.StationRowList
import QG.Scalar.Measurements.Stations.Readout.StationRowDrop

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

/-- The written and read prefixes control both present-row calibration drops. -/
theorem stationRowProgram {M : ℝ} (hM : 1 ≤ M) :
    ∃ U ≥ M, ∃ C ≥ M, ∀ {α β γ τ ι Row Row' : Type}
      [Fintype α] [Fintype β] [Fintype γ] [Fintype τ] [Fintype ι]
      (W : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)
      (f : α → γ) (z : β → γ) (z' : τ → γ),
    Function.Injective f → Function.Injective z → Function.Injective z' →
    ‖W‖ ≤ M → ∀ (w v : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      (A G B H : Matrix (AxisIndex α) (AxisIndex τ) ℝ)
      (ports : Row → Finset β) (l : List Row)
      (ports' : Row' → Finset τ) (l' : List Row') (k : ℕ),
    l.Pairwise (fun i j => Disjoint (ports i) (ports j)) →
    l'.Pairwise (fun i j => Disjoint (ports' i) (ports' j)) → l'.length+1 ≤ 2^k →
    symplecticAdjoint w * w = 1 → symplecticAdjoint v * v = 1 →
    symplecticAdjoint A * A = 1 → symplecticAdjoint B * B = 1 →
    ‖w‖ ≤ M → ‖v‖ ≤ M → ‖A‖ ≤ M → ‖G‖ ≤ M → ‖B‖ ≤ M → ‖H‖ ≤ M →
    ∀ {δ ν : ℝ}, ‖w-v‖ ≤ M*ν → ‖G-A‖ ≤ δ → ‖H-B‖ ≤ δ → ‖A-B‖ ≤ M*ν →
    δ ≤ ν → (k:ℝ)*(2*U*δ) ≤ ν → ν ≤ 1/2 →
    let Z := fun i => stationStockAxes (fun j : ↥(ports i) => z j.val)
    let Z' := fun i => stationStockAxes (fun j : ↥(ports' i) => z' j.val)
    let write := fun (X : Matrix (AxisIndex α) (AxisIndex β) ℝ) =>
      l.foldl (fun R i =>
        let D := stationRowRestrict X (fun j : ↥(ports i) => j.val)
        R + (Z i-R*D)*symplecticAdjoint D) (stationStockAxes f)
    let read := fun (X : Matrix (AxisIndex α) (AxisIndex τ) ℝ)
        (Y : Matrix (AxisIndex γ) (AxisIndex α) ℝ) =>
      l'.foldl (fun R i =>
        let D := stationRowRestrict X (fun j : ↥(ports' i) => j.val)
        R + (Z' i-R*D)*symplecticAdjoint D) Y
    let P := read G (write w)
    let Q := read H (write v)
    ‖P‖ ≤ C ∧ ‖Q‖ ≤ C ∧ ‖P-Q‖ ≤ C*ν ∧
    ∀ (Z₀ : Matrix (AxisIndex γ) (AxisIndex ι) ℝ)
      (S T D E : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
      {ω : ℝ}, 0 ≤ ω → ‖Z₀‖ ≤ M → ‖S‖ ≤ M → ‖T‖ ≤ M → ‖S-T‖ ≤ M*ν →
    ‖D‖ ≤ M*ω → ‖E‖ ≤ M*ω → ‖D-E‖ ≤ M*ω*ν →
    let X := stationPulseCoefficient (stationPulseJet S D)
    let Y := stationPulseCoefficient (stationPulseJet T E)
    let P' := P + (Z₀-P*S)*symplecticAdjoint S
    let Q' := Q + (Z₀-Q*T)*symplecticAdjoint T
    let g := (P*X*Pᵀ*W).trace - (P'*X*(P')ᵀ*W).trace
    let h := (Q*Y*Qᵀ*W).trace - (Q'*Y*(Q')ᵀ*W).trace
    let d : ℝ := Fintype.card ι
    |g| ≤ C*d*ω ∧ |h| ≤ C*d*ω ∧ |g-h| ≤ C*d*ω*ν := by
  obtain ⟨U₀, _, hWriter⟩ := stationRowList hM
  let U := max M U₀
  have hMU : M ≤ U := le_max_left _ _
  have hU₀ : U₀ ≤ U := le_max_right _ _
  obtain ⟨C₀, _, hReader⟩ := stationRowList (hM.trans hMU)
  let R := max U C₀
  have hMR : M ≤ R := hMU.trans (le_max_left _ _)
  have hCR : C₀ ≤ R := le_max_right _ _
  obtain ⟨C₁, _, hDrop⟩ := stationRowDrop (hM.trans hMR)
  let C := max R C₁
  have hRC : R ≤ C := le_max_left _ _
  have hC₁ : C₁ ≤ C := le_max_right _ _
  refine ⟨U, hMU, C, hMR.trans hRC, ?_⟩
  intro α β γ τ ι Row Row' _ _ _ _ _ W f z z' hf hz hz' hw w v A G B H ports l ports' l' k
    hDisjoint hDisjoint' hLength hww hvv hAA hBB hW hV hA hG hB hH δ ν hwv hGA hHB hAB hδ hk
    hν Z Z' write read P Q
  have hν₀ : 0 ≤ ν := ((norm_nonneg _).trans hGA).trans hδ
  have hStock : ‖stationStockAxes f‖ ≤ M := (stationStockAxes_norm f hf).trans hM
  have hWriterLength : l.length + 1 ≤ 2^l.length := Nat.lt_two_pow_self
  obtain ⟨hWritten, hWritten', hWrittenDiff⟩ :=
    hWriter w w v v z hz hww hvv hW hW hV hV ports l l.length hDisjoint hWriterLength
      (δ := 0) (ν := ν) (by simp) (by simp) hwv hν₀ (by simpa using hν₀) hν
      (stationStockAxes f) (stationStockAxes f) hStock hStock
      (by simpa using mul_nonneg (zero_le_one.trans hM) hν₀)
  have hMUν := mul_le_mul_of_nonneg_right hMU hν₀
  obtain ⟨hP, hQ, hPQ⟩ :=
    hReader A G B H z' hz' hAA hBB (hA.trans hMU) (hG.trans hMU) (hB.trans hMU) (hH.trans hMU)
      ports' l' k hDisjoint' hLength hGA hHB (hAB.trans hMUν) hδ hk hν
      (write w) (write v) (hWritten.trans hU₀) (hWritten'.trans hU₀)
      (hWrittenDiff.trans (mul_le_mul_of_nonneg_right hU₀ hν₀))
  have hPC : ‖P‖ ≤ R := hP.trans hCR
  have hQC : ‖Q‖ ≤ R := hQ.trans hCR
  have hPQC : ‖P-Q‖ ≤ R*ν := hPQ.trans (mul_le_mul_of_nonneg_right hCR hν₀)
  refine ⟨hPC.trans hRC, hQC.trans hRC, hPQC.trans (mul_le_mul_of_nonneg_right hRC hν₀), ?_⟩
  intro Z₀ S T D E ω hω hZ₀ hS hT hST hD hE hDE X Y P' Q' g h d
  have hMRω := mul_le_mul_of_nonneg_right hMR hω
  obtain ⟨hg, hh, hgh⟩ :=
    hDrop W Z₀ P Q S T D E hν₀ hω (hw.trans hMR) (hZ₀.trans hMR) hPC hQC hPQC
      (hS.trans hMR) (hT.trans hMR) (hST.trans (mul_le_mul_of_nonneg_right hMR hν₀))
      (hD.trans hMRω) (hE.trans hMRω) (hDE.trans (mul_le_mul_of_nonneg_right hMRω hν₀))
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  have hBound : C₁*d*ω ≤ C*d*ω :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hd₀) hω
  exact ⟨hg.trans hBound, hh.trans hBound, hgh.trans (mul_le_mul_of_nonneg_right hBound hν₀)⟩

end QG.Scalar.Measurements.Stations
