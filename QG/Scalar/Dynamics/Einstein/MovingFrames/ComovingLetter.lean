import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingProbe
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingTaylor
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion

/-! Uniform Taylor bounds for the actual laboratory letters in comoving coordinates. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private midProbeLabels midKickLabels mid_letter_cases
  from QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

/-- One input order and one eventual price control each actual laboratory
letter on the comoving free-energy graphs. -/
theorem response_comoving_letter (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hw : ComovingWaits x) (s : TestsAtMarks) (m : ℕ) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ i ∈ s.flatMap (responseActualMarkLetters w L),
      ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → ∀ {u : x.H.E}, ComovingGraph x L R k M u →
      let T := fun b => responseLetterUnitary w b i u
      let N := L * Real.sqrt R
      ∃ d : x.H.E, ComovingGraph x L R m (C * M) (T 0) ∧
        ComovingGraph x L R m (C * N * M) d ∧ ∀ b : ℝ, |b| * L ≤ 1 →
          ComovingGraph x L R m (C * M) (T b) ∧
          ComovingGraph x L R m (C * |b| * N * M) (T b - T 0) ∧
          ComovingGraph x L R m (C * b^2 * N^2 * M) (T b - T 0 - b • d) := by
  classical
  obtain ⟨j, hj, H, hH, hWait⟩ := hw m
  choose P hP hProbe using fun z => response_comoving_probe_difference w hx hF z m
  choose A hA hAction using fun z => response_comoving_action w hx hF z m
  choose D hD hTaylor using fun z => response_comoving_taylor w hx hF z m
  let k := max j (m+2)
  have hmk : m ≤ k := hj.trans (le_max_left _ _)
  have hk₁ : m+1 ≤ k := (Nat.le_succ (m+1)).trans (le_max_right _ _)
  have hk₂ : m+2 ≤ k := le_max_right _ _
  let probes := (midProbeLabels s).toFinset
  let kicks := (midKickLabels s).toFinset
  let p := ∑ z ∈ probes, P z
  let q := ∑ z ∈ kicks, (A z + D z)
  let C := max H (max (1+p) q)
  have hHC : H ≤ C := le_max_left _ _
  have hPC : 1+p ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hQC : q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hH.trans hHC
  have hC₀ := zero_le_one.trans hC
  refine ⟨k, hmk, C, hC, ?_⟩
  filter_upwards [(eventually_all_finset probes).mpr (fun z _ => hProbe z),
    (eventually_all_finset kicks).mpr (fun z _ => hAction z),
    (eventually_all_finset kicks).mpr (fun z _ => hTaylor z)] with L hProbeL hActionL hTaylorL
  intro i hi R M hR hRL u hu T N
  have hL := hR.trans hRL
  have hLp := zero_lt_one.trans_le hL
  have hM := hu.1
  have hN : 0 ≤ N := mul_nonneg hLp.le (Real.sqrt_nonneg R)
  have hFixed (U : Unitary x.H x.H) (hU : ComovingGraph x L R m (C * M) (U u)) :
      ∃ d : x.H.E, ComovingGraph x L R m (C * M) (U u) ∧
        ComovingGraph x L R m (C * N * M) d ∧ ∀ b : ℝ, |b| * L ≤ 1 →
          ComovingGraph x L R m (C * M) (U u) ∧
          ComovingGraph x L R m (C * |b| * N * M) (U u - U u) ∧
          ComovingGraph x L R m (C * b^2 * N^2 * M) (U u - U u - b • d) := by
    refine ⟨0, hU, ComovingGraph.zero hR (by positivity), fun b _ => ⟨hU, ?_, ?_⟩⟩
    · rw [sub_self]
      exact ComovingGraph.zero hR (by positivity)
    · rw [sub_self, smul_zero, sub_zero]
      exact ComovingGraph.zero hR (by positivity)
  rcases mid_letter_cases w L s i hi with ⟨t, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, t, ht, rfl⟩
  · exact hFixed _ ((hWait hR hRL t (hu.lower (le_max_left _ _))).enlarge hR (by gcongr))
  · have hz' : z ∈ probes := List.mem_toFinset.mpr hz
    have hP₀ := zero_le_one.trans (hP z)
    have hPp : P z ≤ p := Finset.single_le_sum (fun y _ => zero_le_one.trans (hP y)) hz'
    have hDiff := hProbeL z hz' hR hRL (hu.lower hk₁)
    have hSum := hDiff.add (hu.lower hmk)
    rw [sub_add_cancel] at hSum
    refine hFixed _ (hSum.enlarge hR ?_)
    have hSqrt : Real.sqrt R / L ≤ 1 :=
      (div_le_one hLp).mpr ((Real.sqrt_le_self_iff.mpr (Or.inr hR)).trans hRL)
    calc
      _ ≤ P z * 1 * M + M := by gcongr
      _ = (1 + P z) * M := by ring
      _ ≤ C * M := by
        exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl hPp).trans hPC) hM
  · have hz' : z ∈ kicks := List.mem_toFinset.mpr hz
    have hzq : A z + D z ≤ q :=
      Finset.single_le_sum (fun y _ => add_nonneg (zero_le_one.trans (hA y)) (hD y)) hz'
    have hAC : A z ≤ C := ((le_add_of_nonneg_right (hD z)).trans hzq).trans hQC
    have hDC : D z ≤ C :=
      ((le_add_of_nonneg_left (zero_le_one.trans (hA z))).trans hzq).trans hQC
    have htL := ht.trans (abs_of_pos hLp)
    let g := t • dilate L (amplitude c.hbar z)
    have hg : Amplitude g := line_valid (dilate_valid hLp (amplitude_valid c.quantum z)) t
    have hT₀ : T 0 = u := fieldLine_zero w hg u
    obtain ⟨d, _, hd, hRest⟩ := hTaylorL z hz' t htL hR hRL (hu.lower hk₂)
    have hId : ComovingGraph x L R m (D z * N * M) (Complex.I • d) := by
      simpa only [Complex.norm_I, one_mul] using hd.smul Complex.I
    refine ⟨Complex.I • d, ?_, hId.enlarge hR (by gcongr), fun b hb => ?_⟩
    · rw [hT₀]
      exact (hu.lower hmk).enlarge hR (le_mul_of_one_le_left hM hC)
    · have hbt : |b*t| ≤ 1 := by rwa [abs_mul, htL]
      have hTb : ComovingGraph x L R m (A z * M) (T b) := by
        simpa only [T, responseLetterUnitary, smul_smul] using
          hActionL z hz' (b*t) hbt hR hRL (hu.lower hmk)
      obtain ⟨hInc, hRem⟩ := hRest b hb
      rw [hT₀]
      exact ⟨hTb.enlarge hR (by gcongr), hInc.enlarge hR (by gcongr),
        hRem.enlarge hR (by gcongr)⟩

end QG.Scalar.Fields
