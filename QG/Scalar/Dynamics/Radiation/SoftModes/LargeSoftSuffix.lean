import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftInsertion

/-! Time insertion on every reached physical suffix of the lower RMS word. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private graphBound_add_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}
    {e : Canonical.Background x} {d : History} {L b : ℕ → ℝ}
    {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

set_option maxHeartbeats 1200000 in
/-- The stage criterion gives the raw time estimate on every reached
physical suffix at any fixed output graph order. -/
theorem softSuffix_clockReachedTime_of_stage (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hEnd : FittedEndpoint e d L b y grad F) (hsmall : SmallSignal L b)
    (hr : Canonical.ReturnWave e d r) (hs : Tendsto (countScale L b) atTop atTop)
    (v : ℕ → x.H.E) {l : Filter ℕ} (hl : l ≤ atTop)
    (hStage : ∀ ε > (0 : ℝ), ∀ᶠ n in l,
      xNorm 1 (y n)^2 * (1+(R₀.d.windows.stage (L n^5) : ℝ)) ≤ ε) :
    let E := (S.fock c.hbar).energy
    (∀ᶠ n in l, grad n = y n ∧ F (L n) (y n) = (normAmp (y n))^2) →
    (∀ k : ℕ, ∀ᶠ n in l,
      E.graphBound k ((fittedFrame f S (L n) (b n) (y n)).symm (v n) - S.vac)
        1) →
    ∀ k : ℕ, ∀ᶠ n in l,
      ClockReachedTime f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) (v n) k
        (L n ^ (-(2:ℝ))) := by
  intro E hFit hInitial
  let Jf (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let C (n : ℕ) : Four := L n • (F (L n) (y n), flux (y n))
  let A (n : ℕ) := chargeCoordinateSpectrum x.C.charge
    (T := fun p : Four => (b n ^ 2)⁻¹ • (p - C n)) (by fun_prop)
  have hL := (hsmall.1.eventually_ge_atTop 1).filter_mono hl
  have hb := (hsmall.2.eventually self_mem_nhdsWithin).filter_mono hl
  have hCount := (hs.eventually_ge_atTop 1).filter_mono hl
  have hE : x.F.energy = E := by rw [hF]
  obtain ⟨ε,hε,hInsertion⟩ := softEnergy_reached_radial_graph R₀ S hF hControl hLower hUpper
    hd₀ hRadial hRadialInv hOrders
  obtain ⟨M,hM,hYM⟩ := softSuffix_label_bounds hEnd hsmall hr
  have hStage := hStage ε hε
  have hAmp := ((hEnd.1.limits hr hsmall.2).1.2.1).filter_mono hl
  have hRaw : ∀ m : ℕ, ∃ k : ℕ, ∀ H ≥ (0 : ℝ), ∀ᶠ n in l,
      ∀ u : x.H.E, E.graphBound k u H →
        ClockRawTimeComparison f S (L n) (b n) (y n) (grad n) (F (L n) (y n))
          u m (L n ^ (-(2:ℝ))) := by
    intro m
    obtain ⟨k,_,hApply⟩ := hInsertion M hM m (ξ := 1/2) (by norm_num) (by norm_num)
    refine ⟨k, fun H hH => ?_⟩
    have hAbsorb := ((tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      hsmall.1).eventually_ge_atTop H
    filter_upwards [(hsmall.1.eventually hApply).filter_mono hl, hStage, hAmp, hb, hFit, hL,
      hAbsorb.filter_mono hl] with n hApply hStage hAmp hbₙ hFit hL hAbsorb
    intro u hu
    have hb₀ : b n ≠ 0 := hbₙ
    have hL₀ := zero_lt_one.trans_le hL
    have hAmp' : Amplitude (toAmp c (y n)) := by
      have h := line_valid hAmp (b n ^ 2)
      have heq : b n ^ 2 • ((b n ^ 2)⁻¹ • toAmp c (y n)) = toAmp c (y n) := by
        rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hb₀), one_smul]
      rw [toAmp_smul_eq,heq] at h
      exact h
    right
    refine ⟨hFit.1,hFit.2, ?_⟩
    intro a ha
    rw [fittedDisplacement_eq_soft S hb₀] at ha ⊢
    have hu' : x.F.energy.graphBound k u H := by rw [hE]; exact hu
    obtain ⟨err,herr,hP⟩ := hApply (hEnd.1.1 n) (fun j => hYM j n) hAmp' hStage hu' ha
    refine ⟨err,herr,graphBound_mono_carry E (hE ▸ hP) ?_⟩
    calc
      _ ≤ L n ^ (-3+1/2:ℝ) * L n ^ (1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hAbsorb (Real.rpow_nonneg hL₀.le _)
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  choose D hD hVert using fittedClock_vertical_price (c := c) S
  choose B hB hWeights using fun m => hEnd.weights hr hsmall.2 m
  have hFull : ∀ length m : ℕ, ∃ H ≥ (0 : ℝ), ∀ᶠ n in l,
      ∀ (ys : List Index) {u : x.H.E}, ys.length ≤ length →
        fieldGraphs (A n) (v n) ys (Jf n u) → E.graphBound m u H := by
    intro length
    induction length with
    | zero =>
      intro m
      have hVac : E.graphBound m S.vac 1 := by
        have hZ := vacuum_power x m
        have hN := vacuum_norm x
        rw [show x.o = x.F.o from x.Q.vacuum,hF] at hZ hN
        exact ⟨S.vac,hZ,hN.le⟩
      refine ⟨2, by norm_num, ?_⟩
      filter_upwards [hInitial m] with n hInitial
      intro ys u hLen hG
      cases ys with
      | nil =>
        have hEq : Jf n u = v n := hG
        have hu : u = (Jf n).symm (v n) := by rw [← hEq, LinearIsometryEquiv.symm_apply_apply]
        have hSum := graphBound_add_rare hInitial hVac
        rw [sub_add_cancel, ← hu] at hSum
        simpa only [one_add_one_eq_two] using hSum
      | cons i ys => simp at hLen
    | succ length ih =>
      intro m
      obtain ⟨k,hGetRaw⟩ := hRaw m
      obtain ⟨H₀,hH₀,hP₀⟩ := ih k
      obtain ⟨H₁,hH₁,hP₁⟩ := ih (m+1)
      refine ⟨max H₁ (D m * B m * H₁ + (H₁+1)),
        hH₁.trans (le_max_left _ _), ?_⟩
      filter_upwards [hP₀,hP₁,hGetRaw H₀ hH₀,hL,hb,hCount,
        (hWeights m).filter_mono hl,(hWeights 0).filter_mono hl]
        with n hP₀ hP₁ hGetRaw hL hbₙ hCount hW hW₁
      intro ys u hLen hG
      cases ys with
      | nil =>
        obtain ⟨z,hz,hN⟩ := hP₁ [] (by simp) hG
        obtain ⟨w,hw,hwN⟩ := powerMono (S.energyScale c.quantum).nonnegative
          (show (m:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ m) hz
        exact ⟨w,hw,hwN.trans (hN.trans (le_max_left _ _))⟩
      | cons i ys =>
        have hLen' : ys.length ≤ length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hLen
        obtain ⟨u',hTail,hLast⟩ := hG
        let a := (Jf n).symm u'
        have ha : Jf n a = u' := (Jf n).apply_symm_apply u'
        have hTail' : fieldGraphs (A n) (v n) ys (Jf n a) := by rwa [ha]
        obtain ⟨z,hz,hzN⟩ := hP₁ ys hLen' hTail'
        have hCompare := hGetRaw a (hP₀ ys hLen' hTail')
        have hL₀ := zero_lt_one.trans_le hL
        have hb₀ : b n ≠ 0 := hbₙ
        have hR₀ : 0 ≤ L n ^ (-(2:ℝ)) := Real.rpow_nonneg hL₀.le _
        obtain ⟨q,g,hq,hg,hError⟩ := fittedClock_pointwise_step f S hF m hL₀ hb₀
          (y n) (grad n) (F (L n) (y n)) (hEnd.1.1 n) hW.1 hW.2.1
          (fun j => (hW₁.2.2.2 j).1) (fun j => (hW.2.2.2 j).1) hR₀ hz hCompare i
        obtain ⟨g',w,hg',hw,hwN⟩ := hVert m (b n) (y n) (grad n) hW.2.1 hW.2.2.1
          (fun j => (hW₁.2.2.2 j).1) hW.2.2.2 i hz
        have hG' : g' = g := graphUnique hg' hg
        rw [hG'] at hw
        have hVertical : E.graphBound m g (D m * B m * H₁) :=
          ⟨w,hw,hwN.trans (mul_le_mul_of_nonneg_left hzN (mul_nonneg (hD m).le (hB m)))⟩
        have hu : q = u := by
          apply (Jf n).injective
          have hLast' : Graph (A n i).operator (Jf n a) (Jf n u) := by rwa [ha]
          exact graphUnique hq hLast'
        have hInv : (L n * b n^2)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hCount
        have hbI : (b n^2)⁻¹ ≤ L n := (inv_le_iff_one_le_mul₀ (sq_pos_of_ne_zero hb₀)).mpr hCount
        have hRawPrice : (b n^2)⁻¹ * L n ^ (-(2:ℝ)) ≤ 1 := by
          calc
            _ ≤ L n * L n ^ (-(2:ℝ)) := mul_le_mul_of_nonneg_right hbI hR₀
            _ = L n ^ (-1:ℝ) := by
              nth_rw 1 [← Real.rpow_one (L n)]
              rw [← Real.rpow_add hL₀]; norm_num
            _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
        have hError' : E.graphBound m (q-g) (H₁+1) := graphBound_mono_carry E hError
          (add_le_add ((mul_le_mul hInv hzN (norm_nonneg z) (by norm_num)).trans_eq (one_mul _)) hRawPrice)
        have hAdd := graphBound_add_rare hError' hVertical
        rw [sub_add_cancel,hu] at hAdd
        exact graphBound_mono_carry E hAdd (by
          rw [add_comm (H₁+1)]
          exact le_max_right _ _)
  intro k
  have hOne : ∀ m < k, ∀ᶠ n in l, ∀ (ys : List Index) {u : x.H.E}, m + ys.length < k →
      fieldGraphs (A n) (v n) ys (Jf n u) →
      ClockRawTimeComparison f S (L n) (b n) (y n) (grad n) (F (L n) (y n))
        u m (L n ^ (-(2:ℝ))) := by
    intro m _
    obtain ⟨k',hGetRaw⟩ := hRaw m
    obtain ⟨H,hH,hBound⟩ := hFull k k'
    filter_upwards [hBound,hGetRaw H hH] with n hBound hGetRaw
    intro ys u hLen hG
    exact hGetRaw u (hBound ys (by omega) hG)
  have hAll := (Finset.range k).eventually_all.mpr (fun m hm => hOne m (Finset.mem_range.mp hm))
  filter_upwards [hAll] with n hAll
  intro m ys u hLen hG
  exact hAll m (Finset.mem_range.mpr (by omega)) ys hLen hG

set_option maxHeartbeats 1200000 in
/-- The lower RMS assumptions give a uniform raw time estimate on every
physical suffix needed at any fixed output graph order. -/
theorem softSuffix_clockReachedTime (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hEnd : FittedEndpoint e d L b y grad F) (hsmall : SmallSignal L b)
    (hr : Canonical.ReturnWave e d r) (hs : Tendsto (countScale L b) atTop atTop)
    (v : ℕ → x.H.E) :
    let E := (S.fock c.hbar).energy
    let l : Filter ℕ := atTop ⊓ 𝓟 {n | |b n| ≤ L n ^ (-(1/8:ℝ))}
    (∀ᶠ n in l, grad n = y n ∧ F (L n) (y n) = (normAmp (y n))^2) →
    (∀ k : ℕ, ∀ᶠ n in l,
      E.graphBound k ((fittedFrame f S (L n) (b n) (y n)).symm (v n) - S.vac)
        (L n ^ (-(1/16:ℝ)))) →
    ∀ k : ℕ, ∀ᶠ n in l,
      ClockReachedTime f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) (v n) k
        (L n ^ (-(2:ℝ))) := by
  intro E l hFit hInitial
  apply softSuffix_clockReachedTime_of_stage R₀ S hF hControl hLower hUpper hd₀ hRadial
    hRadialInv hOrders hEnd hsmall hr hs v (l := l) inf_le_left
    (fun ε hε => softSuffix_stage R₀.d.windows hε hEnd hsmall hr) hFit
  intro k
  filter_upwards [hInitial k,(hsmall.1.eventually_ge_atTop 1).filter_mono (inf_le_left : l ≤ atTop)]
    with n hInitial hL
  exact graphBound_mono_carry E hInitial
    (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))

end QG.Scalar.Dynamics.Radiation
