import QG.Scalar.Fields.Flight.Instruments.FlightHighLocality
import QG.Scalar.Fields.Flight.Instruments.FlightLowWeyl
import QG.Scalar.Fields.Flight.Instruments.FlightVacantCut
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
import QG.Scalar.Geometry.Flow.Composition

/-! Uniform cut comparison along convergent incident labels on the moving
joint columns of the signed flight. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Dynamics.Einstein
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private amp_indicator_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private exterior_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {H : Hilbert} {L : ℕ → ℝ}

private theorem flight_label_tail (hL : Tendsto L atTop atTop)
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (ht : Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp ({p : Space3 | ‖p‖ ≤ L n ^ (1/16 : ℝ)}ᶜ.indicator (f n)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha,hga⟩ := annular_approx_amp hg (half_pos hε)
  obtain ⟨r,R,_,_,hs⟩ := ha.2.2
  have hR := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp hL).eventually_ge_atTop R
  filter_upwards [hR,ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hfn
  let V := {p : Space3 | ‖p‖ ≤ L n ^ (1/16 : ℝ)}
  have he : Vᶜ.indicator (f n) = Vᶜ.indicator (f n-a) := by
    funext p
    by_cases hp : p ∈ V
    · simp [hp]
    have hp' : R < ‖p‖ := hn.trans_lt (lt_of_not_ge hp)
    simp [hp,hs p (fun h => hp'.not_ge h.2)]
  have hNonneg : 0 ≤ normAmp (Vᶜ.indicator (f n)) := Real.sqrt_nonneg _
  rw [dist_zero_right,Real.norm_of_nonneg hNonneg,he]
  apply (amp_indicator_norm_le (amplitude_sub (hf n) ha.1)
    (measurableSet_le measurable_norm measurable_const).compl).trans_lt
  rw [show f n - a = (f n - g) + (g - a) by abel]
  exact (norm_add_le_amp (amplitude_sub (hf n) hg) (amplitude_sub hg ha.1)).trans_lt
    (by linarith only [hfn,hga])

private theorem flight_vacuum_high (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    (hp : ∀ n, 0 < L n) {f : ℕ → Amp} (hf : ∀ n, Amplitude (f n))
    (ht : Tendsto (fun n => normAmp (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(S.scaling (L n)).symm
      (A.W S B (dilate (L n) (f n)) (S.scaling (L n) S.vac)) - S.vac‖) atTop (𝓝 0) := by
  have hd (n : ℕ) := dilate_valid (hp n) (hf n)
  have h := A.W_tendsto S B hd zero_amplitude ((ampLp_tendsto hd zero_amplitude).mpr
    (ht.congr fun n => by rw [sub_zero,normAmp_dilate (hp n)])) S.vac
  rw [A.W_zero,tendsto_iff_dist_tendsto_zero] at h
  exact h.congr fun n => by rw [← (S.scaling (L n)).norm_map, map_sub,
    LinearIsometryEquiv.apply_symm_apply,S.scaling_vac (hp n),dist_eq_norm]

private theorem flight_split_error (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    {l : ℝ} (hl : 0 < l) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfg : pairAmp f g = 0) (v : H.E) :
    let W := fun a => ((S.scaling l).trans (A.W S B (dilate l a))).trans (S.scaling l).symm
    ‖W (f+g) v - S.displacement (f+g) v‖ ≤
      ‖W g v - v‖ + ‖W f v - S.displacement f v‖ + ‖S.displacement g v - v‖ := by
  intro W
  have he : W (f+g) v = W f (W g v) := by
    simp only [W,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
    rw [A.W_mul S B (dilate_valid hl hf) (dilate_valid hl hg),dilate_add_amp]
    simp only [ordinaryPhase,dilate_pair hl,hfg,Complex.zero_im,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,one_smul]
  have hd : S.displacement (f+g) v = S.displacement f (S.displacement g v) := by
    rw [S.displacement_mul hf hg]
    simp [ordinaryPhase,hfg]
  rw [he,hd]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.displacement f v) _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (W f v) _).trans
      (add_le_add ?_ le_rfl)) ?_)
  · rw [← map_sub,LinearIsometryEquiv.norm_map]
  · rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]

/-- Strong cut comparison on bounded joint columns for every convergent
sequence of comoving labels. The two parts are split before acting and
the exact cocycle vanishes across their disjoint supports. -/
theorem flight_moving_weyl (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    {v : ℕ → H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    {M : ℝ} (hb : ∀ n, ‖v n‖ ≤ M)
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (ht : Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(S.scaling (L n)).symm
      (A.W S B (dilate (L n) (f n)) (S.scaling (L n) (v n))) - S.displacement (f n) (v n)‖)
      atTop (𝓝 0) := by
  let V (n : ℕ) := {p : Space3 | ‖p‖ ≤ L n ^ (1/16 : ℝ)}
  let a (n : ℕ) := (V n).indicator (f n)
  let b (n : ℕ) := (V n)ᶜ.indicator (f n)
  let W (n : ℕ) := ((S.scaling (L n)).trans (A.W S B (dilate (L n) (b n)))).trans
    (S.scaling (L n)).symm
  have hV (n : ℕ) : MeasurableSet (V n) := measurableSet_le measurable_norm measurable_const
  have ha (n : ℕ) := amplitude_indicator (hf n) (hV n)
  have hB (n : ℕ) : Amplitude (b n) := amplitude_indicator (hf n) (hV n).compl
  have hB₀ (n : ℕ) : ∀ᵐ k ∂volume, k ∈ V n → b n k = 0 :=
    ae_of_all _ fun k hk => indicator_of_notMem (notMem_compl_iff.mpr hk) _
  have hTail : Tendsto (fun n => normAmp (b n)) atTop (𝓝 0) := flight_label_tail hL hf hg ht
  have hHigh := flight_vacant_limit S c.quantum hL hv hb W
    (by filter_upwards [hL.eventually (flight_high_commutes A S B)] with n hn using hn (hB n) (hB₀ n))
    (flight_vacuum_high A S B hp hB hTail)
  have hD₀ : Tendsto (fun n => ‖S.displacement (b n) S.vac - S.vac‖) atTop (𝓝 0) := by
    have h := S.displacement_tendsto hB zero_amplitude ((ampLp_tendsto hB zero_amplitude).mpr
      (by simpa only [sub_zero] using hTail)) S.vac
    rw [S.displacement_zero,tendsto_iff_dist_tendsto_zero] at h
    simpa only [dist_eq_norm] using h
  have hD := flight_vacant_limit S c.quantum hL hv hb (fun n => S.displacement (b n)) (by
    filter_upwards [hL.eventually (eventually_ge_atTop 1)] with n hn
    intro u hu hu₀ y
    have hz : pairAmp (b n) u = 0 := by
      apply exterior_pair_zero (V := (V n)ᶜ)
      · exact (hB₀ n).mono fun k hk hk' => hk (notMem_compl_iff.mp hk')
      · filter_upwards [hu₀] with k hk he
        exact hk ((Real.rpow_le_rpow_of_exponent_le hn
          (by norm_num : (1/32 : ℝ) ≤ 1/16)).trans_lt (lt_of_not_ge he))
    rw [S.displacement_swap (hB n) hu,hz]
    simp) hD₀
  have hNorm : Tendsto (fun n => normAmp (f n)) atTop (𝓝 (normAmp g)) := by
    simpa only [ampLp_norm hg,fun n => ampLp_norm (hf n)] using
      ((ampLp_tendsto hf hg).mpr ht).norm
  have hg₀ : 0 ≤ normAmp g := Real.sqrt_nonneg _
  have hLow := flight_low_weyl A S B hL hv hf (by positivity : 0 ≤ normAmp g + 1)
    (hNorm.eventually_le_const (by linarith))
  have hLim := (hHigh.add hLow).add hD
  rw [zero_add,zero_add] at hLim
  apply squeeze_zero (fun _ => norm_nonneg _) _ hLim
  intro n
  have hz : pairAmp (a n) (b n) = 0 := exterior_pair_zero
    (V := V n) (ae_of_all _ fun _ hk => indicator_of_notMem hk _) (hB₀ n)
  have h := flight_split_error A S B (hp n) (ha n) (hB n) hz (v n)
  have he : a n + b n = f n := by
    funext k
    by_cases hk : k ∈ V n <;> simp [a,b,hk]
  change ‖(S.scaling (L n)).symm (A.W S B (dilate (L n) (f n)) _) - _‖ ≤ _
  rw [← he]
  exact h

end QG.Scalar.Fields
