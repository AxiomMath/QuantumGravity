import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardRaising

/-! The two signed corrections in the physical formation field of Theorem 5. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

attribute [local instance] pairSpectralMeasureFiniteMeasure

variable {c : Constants} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {u : Sector 2}

theorem softTreeKernel_integrable (hUV : Hard U V) (hF : SmoothPackets c F U)
    (hu : u ∈ F) {q : Shell 2} (hq : q ∈ V) (j : Spins 2) :
    Integrable (softTreeKernel c u q j) phaseTwo := by
  have hp : Measurable (fun n : Angle => (q,n)) := measurable_const.prodMk measurable_id
  have hm : Measurable (softTreeKernel c u q j) := by
    have h := (softTreeKernel_measurable c (u := u)
      (fun i => ((hF.1 u hu).2.2 i 0).continuous.measurable) j).comp hp
    simpa only [Function.comp_def] using h
  obtain ⟨K,_,hK⟩ := softTreeKernel_bound hUV hF
  exact (integrable_const K).mono' hm.aestronglyMeasurable (ae_of_all _ (hK u hu q hq j))

private theorem softTrace_zero_time (c : Constants) (a : ℝ) (q : Shell 2)
    (l : Space3) (i : Component) : softTrace c a (some 0) q l i = 0 := by
  cases i <;> simp [softTrace, formation, shiftChar_zero, cis]

set_option maxHeartbeats 700000 in
/-- At zero time the two complementary shifts give the entire stationary
field. For two finite dates one adds the incoming shift and subtracts
the outgoing one. This identity keeps the original hard total. -/
theorem soft_formed_split (hUV : Hard U V) (hF : SmoothPackets c F U) (hu : u ∈ F)
    (a : ℝ) (k : Shell 3) (hq : firstTwo k ∈ V) (hl : k 2 ≠ 0) (j : Spins 3) :
    let w := softHardOutput c V u
    formed c a none u k j = softShiftProfile c a 0 w k j - softIncidentShift c a 0 u k j ∧
    ∀ t : Dates, formed c a (some t) u k j = formed c a none u k j +
      softIncidentShift c a t.incoming u k j - softShiftProfile c a t.outgoing w k j := by
  intro w
  let q := firstTwo k
  let K := softTreeKernel c u q (firstTwo j)
  let T (s : Option ℝ) (n : Angle) :=
    softTrace c a s (boostedRestPair (total q) n) (k 2) (j 2)
  let O (s : Option ℝ) := softTrace c a s q (k 2) (j 2)
  let b : ℂ := ↑(c.vertex / (2 * ‖k 2‖) : ℝ)
  let H := ∫ n, K n ∂phaseTwo
  let I (s : Option ℝ) := ∫ n, K n * T s n ∂phaseTwo
  have hK : Integrable K phaseTwo := softTreeKernel_integrable hUV hF hu hq (firstTwo j)
  have hp : total q ∈ futureCone := ((softBand_data hUV (norm_pos_iff.mpr hl)
    (R := ‖k 2‖)).2.2.1 k ⟨hq,le_rfl,le_rfl⟩).1
  have hI (s : Option ℝ) : Integrable (fun n => K n * T s n) phaseTwo := by
    apply hK.mul_bdd (c := 4 * (total q).1)
      (softTrace_angle_measurable c a s (total q) (k 2) (j 2)).aestronglyMeasurable
    exact ae_of_all _ fun n => by
      simpa only [T,total_boostedRestPair _ hp n] using
        norm_softTrace_le c a s (boostedRestPair (total q) n) hl (j 2)
  have hF' (d : Option Dates) :
      formed c a d u k j = b * (I (d.map Dates.incoming) - H * O (d.map Dates.outgoing)) := by
    let i := d.map Dates.incoming
    let o := d.map Dates.outgoing
    change _ = b * ((∫ n, K n * T i n ∂phaseTwo) -
      (∫ n, K n ∂phaseTwo) * O o)
    rw [← integral_mul_const, ← integral_sub (hI i) (hK.mul_const (O o))]
    apply congrArg (b * ·)
    apply integral_congr_ae
    refine ae_of_all _ fun n => ?_
    change _ = K n * T i n - K n * O o
    rw [← mul_sub]
    dsimp only [K,softTreeKernel]
    rw [Finset.sum_mul]
    rfl
  have hIn (s : ℝ) :
      softIncidentShift c a s u k j = -b * (I none - I (some s)) := by
    have hb : ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ) = -b := by
      rw [neg_div,Complex.ofReal_neg]
    rw [softIncidentShift, hb]
    unfold I
    rw [← integral_sub (hI none) (hI (some s))]
    exact congrArg (-b * ·) (integral_congr_ae (ae_of_all _ fun n => mul_sub _ _ _))
  have hOut (s : ℝ) : softShiftProfile c a s w k j = -b * (O none - O (some s)) * H := by
    dsimp only [w]
    rw [softShiftProfile, softHardOutput_eq c u hq, neg_div, Complex.ofReal_neg]
    rfl
  constructor
  · have hz : I (some 0) = 0 := by simp only [I,T,softTrace_zero_time,mul_zero,integral_zero]
    have hz' : O (some 0) = 0 := softTrace_zero_time _ _ _ _ _
    rw [hF',hOut,hIn,hz,hz']
    simp only [Option.map_none]
    ring
  · intro t
    rw [hF',hF',hOut,hIn]
    simp only [Option.map_none,Option.map_some]
    ring

end QG.Scalar.Scattering
