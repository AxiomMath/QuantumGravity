import QG.Scalar.Fields.Flight.Instruments.FlightCutPull
import QG.Scalar.Fields.Flight.Instruments.FlightFittedPull
import QG.Scalar.Fields.Flight.Instruments.FlightMovingWeyl
import QG.Scalar.Fields.Flight.Instruments.FlightReturnedColumn

/-! Strong comparison on the actual signed return at a moving cut.
The fitted centre precedes the incident labels and the input vectors. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Witness Recognition QG.Scalar.Dynamics.Einstein QG.Scalar.Laboratory QG.Approximation
open _root_.QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : Sectors x.H} {A : Shear c} {B : WhiteBasis}
  {e : Canonical.Background x} {T : History → Tangent}
  {factors : Factors x} {U : Set History} {L t : ℕ → ℝ} {z : ℕ → Label}

private theorem flight_compare_cut (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    {P V : ℕ → Unitary x.H x.H} (hPV : JointTransport (S.jointEnergy c.hbar 1) L P V)
    {R Q : ℕ → Tangent}
    (hImp : ∀ n f, Amplitude f → ∀ v, S.displacement f (V n v) =
      V n (S.displacement ((R n).inverse f) v))
    {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ n f, Amplitude f → normAmp ((Q n).inverse f) ≤ K * normAmp f)
    (hInv : ∀ (f : ℕ → Amp) (g : Amp), (∀ n, Amplitude (f n)) → Amplitude g →
      Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0) →
      Tendsto (fun n => normAmp ((R n).inverse (f n) - (Q n).inverse (f n))) atTop (𝓝 0))
    (A : Shear c) (B : WhiteBasis)
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (ht : Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0)) (v : x.H.E) :
    Tendsto (fun n => ‖(S.scaling (L n)).symm
      (A.W S B (dilate (L n) (f n)) (S.scaling (L n) (P n v))) -
        P n (S.displacement ((Q n).inverse (f n)) v)‖) atTop (𝓝 0) := by
  let W (n : ℕ) := ((S.scaling (L n)).trans (A.W S B (dilate (L n) (f n)))).trans
    (S.scaling (L n)).symm
  let D (n : ℕ) := S.displacement (f n)
  let E (n : ℕ) := S.displacement ((Q n).inverse (f n))
  have hIn := flight_joint_compare S c.quantum hL P V
    (fun _ hv => hPV.close _ hv) v
  have hMid : Tendsto (fun n => ‖W n (V n v) - D n (V n v)‖) atTop (𝓝 0) := by
    refine flight_joint_compare S c.quantum hL (fun n => (V n).trans (W n))
      (fun n => (V n).trans (D n)) ?_ v
    intro u hu
    exact flight_moving_weyl A S B hL hp (hPV.leading _ hu)
      (M := ‖u‖) (fun n => (V n).norm_map u |>.le) hf hg ht
  have hOut : Tendsto (fun n => ‖P n (E n v) - V n (E n v)‖) atTop (𝓝 0) :=
    flight_joint_compare S c.quantum hL (fun n => (E n).trans (P n))
      (fun n => (E n).trans (V n))
      (flight_returned_column S hPV hImp hK hb hInv hf hg ht) v
  obtain ⟨M,hM⟩ := ((ampLp_tendsto hf hg).mpr ht).norm.bddAbove_range
  have hB (n : ℕ) : normAmp ((Q n).inverse (f n)) ≤ K * M := by
    refine (hb n _ (hf n)).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK))
    rw [← ampLp_norm (hf n)]
    exact hM (mem_range_self n)
  have hLabel := flight_displacement_window S v
    (fun n => mapValid (R n).continuous.2 (hf n))
    (fun n => mapValid (Q n).continuous.2 (hf n)) hB (hInv f g hf hg ht)
  have hLim := (hIn.add hMid).add (hLabel.add hOut)
  simp only [zero_add] at hLim
  apply squeeze_zero (fun _ => norm_nonneg _) _ hLim
  intro n
  change ‖W n (P n v) - P n (E n v)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D n (V n v)) _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (W n (V n v)) _).trans ?_)
      ((norm_sub_le_norm_sub_add_norm_sub _ (V n (E n v)) _).trans ?_))
  · rw [← map_sub,LinearIsometryEquiv.norm_map]
  · dsimp only [D]
    rw [hImp n _ (hf n),← map_sub,LinearIsometryEquiv.norm_map,
      norm_sub_rev (V n (E n v))]

/-- `sp:III:first-return` along every fitted signed sequence. The inverse target is the
prescribed history tangent even when the history moves. The same character works
simultaneously on every converging sequence of comoving amplitudes and every fixed input.
-/
theorem flight_returned (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hAssigned : Assigned x factors)
    {J₀ : ℝ} (hProtect : Canonical.BH.protectedCentres w e J₀) (hLow : NewtonLowSquare factors S J₀)
    (hT : Canonical.Linearizes e T) (hU : Canonical.GoodFamily e U)
    {d : ℕ → History}
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hd : ∀ n, d n ∈ U)
    (hm : ∀ n, Mark (d n) [(z n,t n)])
    {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ n f, Amplitude f → normAmp ((T [(z n,t n)]).inverse f) ≤ K * normAmp f)
    (h : FittedTrack w e T factors S 1 L (fun n => [(z n,t n)])
      (TerminalFrame w e factors S L (fun n => [(z n,t n)]))) :
    ∃ y : ℕ → Amp, FittedCentre c L y ∧
      Tendsto (fun n => xNorm 6 (y n - Canonical.follow e [(z n,t n)])) atTop (𝓝 0) ∧
      ∀ (f : ℕ → Amp) (g : Amp), (∀ n, Amplitude (f n)) → Amplitude g →
        Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0) → ∀ v,
        Tendsto (fun n => ‖(cis (-2*L n*(pairAmp (toAmp c (y n)) (f n)).im) •
          (faceFlight w (z n) (L n) (t n)).pull (unitaryOp (w.W (dilate (L n) (f n))))) v -
            x.F.D ((T [(z n,t n)]).inverse (f n)) v‖) atTop (𝓝 0) := by
  obtain ⟨y,V,R,hy,hClose,hUV,hImp,hInv⟩ := flight_fitted_pull hx hF orders hAssigned
    hProtect hLow hT hU hL hp hd hm (fun _ => rfl) hK hb h
  refine ⟨y,hy,hClose,?_⟩
  intro f g hf hg ht v
  refine (flight_compare_cut hL hp hUV hImp hK hb hInv A B hf hg ht v).congr fun n => ?_
  rw [flight_cut_pull_norm w hx hF (hp n) _ _ (hy.valid n) (hf n),hF]
  rfl

end QG.Scalar.Fields
