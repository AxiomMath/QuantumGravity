import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
import QG.Scalar.Dynamics.Einstein.Fluctuations.HighTaylor
import QG.Scalar.Fields.Probes.Moments.ResponseGraphCore

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private midKickLabels mid_letter_cases mid_suffix_price
  from QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
open private responseActualMarkLetters responseHistoryLetters_length
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private responseWordInsertionBound_of_suffixes from QG.Scalar.Fields.Probes.Moments.ResponseGraphCore

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

private theorem ordinary_kick_graph (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (s : TestsAtMarks) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      ∀ g : Amp, Sum.inr g ∈ s.flatMap (responseActualMarkLetters w L) →
      ∀ {u y : x.H.E}, Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm u) y →
      ∃ d, Graph (w.Φ g).operator u d ∧
        x.F.energy.graphBound m (x.J.symm d) (C * L^(3/2 : ℝ) * ‖y‖) := by
  let P (z : Label) (C : ℝ) : Prop := ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L →
    ∀ {u y : x.H.E}, Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm u) y →
    ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator u d ∧
      x.F.energy.graphBound m (x.J.symm d) (C * L^(3/2 : ℝ) * ‖y‖)
  have hMono (z : Label) : Monotone (P z) := by
    intro C D hCD hC L hL t ht u y hy
    obtain ⟨d, hd, v, hv, hvN⟩ := hC hL t ht hy
    exact ⟨d, hd, v, hv, hvN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hL) _)) (norm_nonneg _))⟩
  obtain ⟨C, hC, hKick⟩ := response_list_uniform (midKickLabels s) P 0 hMono
    (fun z _ => mid_kick_generator w a S B hx hF z m)
  refine ⟨C, hC, fun {L} hL g hg {u y} hy => ?_⟩
  rcases mid_letter_cases w L s _ hg with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨z, hz, t, ht, he⟩
  · cases he
  · cases he
  · cases he
    exact hKick z hz hL t (ht.trans (abs_of_nonneg (zero_le_one.trans hL))) hy

/-- Two signed generators on the marked word cost `L^3` from a fixed
ordinary-energy order on the laboratory input. -/
theorem response_ordinary_pairs (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (h : Assigned x f) (hFactors : FactorBounds f) (s : TestsAtMarks) (_hs : FixedList s) :
    ∃ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L → ∀ v y : x.H.E,
      Graph (x.F.energy.power m) v y →
      ResponsePairPrice w v (C * L^(3 : ℝ) * ‖y‖) (s.flatMap (responseActualMarkLetters w L)) := by
  let n := (s.map fun a => 4 * a.1.length + 1).sum
  obtain ⟨k, _, D, hD, hSecondSuffix⟩ := mid_suffix_price w a S B hx hF h s n 1
  obtain ⟨j, _, E, hE, hFirstSuffix⟩ := mid_suffix_price w a S B hx hF h s n (k+1)
  obtain ⟨A, hA, hFirst⟩ := ordinary_kick_graph w a S B hx hF s k
  obtain ⟨Q, hQ, hSecond⟩ := ordinary_kick_graph w a S B hx hF s 0
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [h.1]
    exact graphControl_trans (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  have hInv : GraphControl x.F.energy x.J.symm := by
    have hComp := graphControl_trans hMap h.2.2.2.2
    have he : x.energyMap.trans (x.J.trans x.energyMap).symm = x.J.symm := by
      ext v
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
        LinearIsometryEquiv.symm_apply_apply]
    rwa [he] at hComp
  obtain ⟨p, G, _, hG, hInit⟩ := hInv j (Nat.cast_nonneg j)
  let C := Q * D * A * E * G
  have hD₀ := zero_le_one.trans hD
  have hE₀ := zero_le_one.trans hE
  refine ⟨⌈p⌉₊, C, by dsimp only [C]; positivity, fun L hL v y hy => ?_⟩
  let letters := s.flatMap (responseActualMarkLetters w L)
  have hLen : letters.length = n := by
    have hMark (a : History × Label) : (responseActualMarkLetters w L a).length = 4*a.1.length+1 := by
      simp only [responseActualMarkLetters, List.length_append, List.length_map, List.length_reverse,
        List.length_cons, responseHistoryLetters_length]
      omega
    simp only [letters, n, List.length_flatMap, hMark]
  obtain ⟨y₀, hy₀, hy₀N⟩ := powerMono (freeOrbit x.F c.quantum).positive (Nat.le_ceil p) hy
  obtain ⟨yJ, hyJ, hyJN⟩ := hInit ⟨v, hy₀.1⟩
  rw [hy₀.2] at hyJN
  have hInitNorm : ‖yJ‖ ≤ G * ‖y‖ := hyJN.trans (mul_le_mul_of_nonneg_left hy₀N hG.le)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hPow₀ : 0 ≤ L^(3/2 : ℝ) := Real.rpow_nonneg hL₀ _
  have hPow : L^(3/2 : ℝ) * L^(3/2 : ℝ) = L^(3 : ℝ) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hL)]
    norm_num
  change ResponsePairPrice w v (C * L^(3 : ℝ) * ‖y‖) letters
  intro front rear g hSplit
  have hg : Sum.inr g ∈ letters := by
    rw [hSplit]
    exact List.mem_append_right _ List.mem_cons_self
  have hRearMem (i : ResponseLetter x) (hi : i ∈ rear) : i ∈ letters := by
    rw [hSplit]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)
  have hFrontMem (i : ResponseLetter x) (hi : i ∈ front) : i ∈ letters := by
    rw [hSplit]
    exact List.mem_append_left _ hi
  have hLengths : front.length + (rear.length+1) = n := by
    simpa only [hSplit, List.length_append, List.length_cons] using hLen
  obtain ⟨yR, hyR, hyRN⟩ := hFirstSuffix hL rear (by omega) hRearMem hyJ
  obtain ⟨z, hz, yz, hyz, hyzN⟩ := hFirst hL g hg hyR
  have hzN : ‖yz‖ ≤ (A * L^(3/2 : ℝ)) * (E * (G * ‖y‖)) :=
    hyzN.trans (mul_le_mul_of_nonneg_left
      (hyRN.trans (mul_le_mul_of_nonneg_left hInitNorm hE₀)) (mul_nonneg hA hPow₀))
  have hInsert (suffix : List (ResponseLetter x)) (hSize : suffix.length ≤ n)
      (hMem : ∀ i ∈ suffix, i ∈ letters) (b : Amp) (hb : Sum.inr b ∈ letters) :
      ∃ d, Graph (w.Φ b).operator (responseWordUnitary w 0 suffix z) d ∧
        ‖d‖ ≤ C * L^(3 : ℝ) * ‖y‖ := by
    obtain ⟨yS, hyS, hySN⟩ := hSecondSuffix hL suffix hSize hMem hyz
    obtain ⟨d, hd, yd, hyd, hydN⟩ := hSecond hL b hb hyS
    rw [Nat.cast_zero, powerZero] at hyd
    rw [← hyd, LinearIsometryEquiv.norm_map] at hydN
    refine ⟨d, hd, hydN.trans ?_⟩
    calc
      _ ≤ (Q * L^(3/2 : ℝ)) * (D * ((A * L^(3/2 : ℝ)) * (E * (G * ‖y‖)))) :=
        mul_le_mul_of_nonneg_left (hySN.trans (mul_le_mul_of_nonneg_left hzN hD₀))
          (mul_nonneg hQ hPow₀)
      _ = _ := by dsimp only [C]; rw [← hPow]; ring
  obtain ⟨d, hd, hdN⟩ := hInsert [] (Nat.zero_le n) (by simp) g hg
  refine ⟨z, d, hz, hd, hdN, responseWordInsertionBound_of_suffixes w z front ?_⟩
  intro pre suffix b hFront
  have hSize : suffix.length ≤ n := by
    rw [hFront, List.length_append, List.length_cons] at hLengths
    omega
  have hMem (i : ResponseLetter x) (hi : i ∈ suffix) : i ∈ letters := hFrontMem i (by
    rw [hFront]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  have hb : Sum.inr b ∈ letters := hFrontMem _ (by
    rw [hFront]
    exact List.mem_append_right _ List.mem_cons_self)
  exact hInsert suffix hSize hMem b hb

end QG.Scalar.Fields
