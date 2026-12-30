import QG.Scalar.Fields.Flight.Time.FlightFrameTimeModes
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMirror

/-! Opposite covectors and real-linear actions preserve the all-orders
approximation by finite sums of polynomial Gaussian carriers. -/

noncomputable section

open Set
open scoped ContDiff ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

local notation "Poly" => MvPolynomial Axis ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

local notation "Mode" => E → ℝ → Space3 → Space3 → FourierLp
variable {X Y : E → ℝ → Space3 → Space3 → FourierLp}

theorem FlightFrameTimeFit.reverse (h : FlightFrameTimeFit K X) :
    FlightFrameTimeFit K (fun t l y p => X t l y (-p)) := by
  have reverseModes {Z : Mode} (hZ : FlightFrameTimeModes K Z) :
      FlightFrameTimeModes K (fun t l y p => Z t l y (-p)) := by
    induction hZ with
    | zero => exact .zero
    | forward P => exact .backward P
    | backward P =>
        simpa only [neg_neg] using FlightFrameTimeModes.forward (K := K) P
    | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | width _ a ha ih => exact ih.width a ha
    | smooth _ a ha ih =>
        let R : E × Space3 × Space3 → E × Space3 × Space3 := fun q => (q.1,q.2.1,-q.2.2)
        have hR : ContDiff ℝ ∞ R :=
          contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.neg)
        refine ih.smooth (a ∘ R) fun q hq => ?_
        exact (ha (R q) ⟨hq.1,mem_univ _⟩).comp q hR.contDiffAt
  intro n
  obtain ⟨Z,hZ,C,hC,estimate⟩ := h n
  refine ⟨_,reverseModes hZ,C,hC,?_⟩
  intro t ht l hl y hy p hp hq
  exact estimate t ht l hl y hy (-p) (by simpa only [norm_neg] using hp)
    (by simpa only [norm_neg] using hq)

theorem FlightFrameTimeFit.operate (h : FlightFrameTimeFit K X) (hK : IsCompact K)
    (A : E → ℝ → FourierLp → FourierLp)
    (ha : ∀ t ∈ K, ∀ l, 2 ≤ l → ∀ u v, A t l (u+v) = A t l u + A t l v)
    (hs : ∀ t ∈ K, ∀ l, 2 ≤ l → ∀ (r : ℝ) u, A t l (r • u) = r • A t l u)
    (hb : ∃ n : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ l, 2 ≤ l →
      ∀ u v, ‖A t l u - A t l v‖ ≤ C*l^(2*n)*‖u-v‖)
    (hc : ∀ (z : ℂ) (P : Poly), FlightFrameTimeFit K
      (fun t l y p => A t l (z • flightFrameTimeCarrier l y p P))) :
    FlightFrameTimeFit K (fun t l y p => A t l (X t l y p)) := by
  have split (t : E) (ht : t ∈ K) (l : ℝ) (hl : 2 ≤ l)
      (a z : ℂ) (u : FourierLp) :
      A t l (z • (a • u)) =
        (a.re : ℂ) • A t l (z • u) + (a.im : ℂ) • A t l ((Complex.I*z) • u) := by
    have hReal (r : ℝ) (v : FourierLp) :
        A t l ((r : ℂ) • v) = (r : ℂ) • A t l v := by
      have hCast (w : FourierLp) : r • w = (r : ℂ) • w :=
        RCLike.real_smul_eq_coe_smul (K := ℂ) r w
      rw [← hCast,hs t ht l hl,hCast]
    have he : z • (a • u) = (a.re : ℂ) • (z • u) + (a.im : ℂ) • ((Complex.I*z) • u) := by
      calc
        _ = (a*z) • u := by rw [smul_smul,mul_comm]
        _ = (((a.re : ℂ)*z) + (a.im : ℂ)*(Complex.I*z)) • u := by
          rw [← mul_assoc,← add_mul,Complex.re_add_im]
        _ = _ := by simp only [add_smul,mul_smul]
    rw [he,ha t ht l hl,hReal,hReal]
  have onModes {Z : Mode} (hZ : FlightFrameTimeModes K Z) (z : ℂ) :
      FlightFrameTimeFit K (fun t l y p => A t l (z • Z t l y p)) := by
    induction hZ generalizing z with
    | zero =>
        refine (FlightFrameTimeModes.zero (K := K)).fit.congr fun t ht l hl _ _ => ?_
        simpa only [Pi.zero_apply,smul_zero,zero_smul] using
          hs t ht l hl (0 : ℝ) (0 : FourierLp)
    | forward P => exact hc z P
    | backward P => exact (hc z P).reverse
    | add _ _ ih₁ ih₂ =>
        refine ((ih₁ z).add (ih₂ z)).congr fun t ht l hl _ _ => ?_
        rw [smul_add,ha t ht l hl]
    | @width Z _ a D hD ih =>
        have hre : ∀ l, 2 ≤ l → ‖((a l).re : ℂ)‖ ≤ D := fun l hl => by
          simpa only [Complex.norm_real,Real.norm_eq_abs] using
            (Complex.abs_re_le_norm (a l)).trans (hD l hl)
        have him : ∀ l, 2 ≤ l → ‖((a l).im : ℂ)‖ ≤ D := fun l hl => by
          simpa only [Complex.norm_real,Real.norm_eq_abs] using
            (Complex.abs_im_le_norm (a l)).trans (hD l hl)
        refine (((ih z).width (fun l => ((a l).re : ℂ)) hre).add
          ((ih (Complex.I*z)).width (fun l => ((a l).im : ℂ)) him)).congr
          fun t ht l hl y p => ?_
        exact split t ht l hl (a l) z (Z t l y p)
    | @smooth Z _ a hSmooth ih =>
        have hre (q : E × Space3 × Space3) (hq : q ∈ K ×ˢ univ) :
            ContDiffAt ℝ ∞ (fun q => ((a q).re : ℂ)) q :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp q
            (Complex.reCLM.contDiff.contDiffAt.comp q (hSmooth q hq))
        have him (q : E × Space3 × Space3) (hq : q ∈ K ×ˢ univ) :
            ContDiffAt ℝ ∞ (fun q => ((a q).im : ℂ)) q :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp q
            (Complex.imCLM.contDiff.contDiffAt.comp q (hSmooth q hq))
        refine (((ih z).smooth hK _ hre).add ((ih (Complex.I*z)).smooth hK _ him)).congr
          fun t ht l hl y p => ?_
        exact split t ht l hl (a (t,y,p)) z (Z t l y p)
  obtain ⟨n,C,hC,bound⟩ := hb
  apply FlightFrameTimeFit.of_estimate
  intro r
  obtain ⟨Z,hZ,D,hD,estimate⟩ := h (r+2*n)
  refine ⟨fun t l y p => A t l (Z t l y p),?_,C*D,mul_nonneg hC hD,?_⟩
  · simpa only [one_smul] using onModes hZ (1 : ℂ)
  intro t ht l hl y hy p hp hq
  have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hCancel : l^(2*n) * (l⁻¹)^(2*n) = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ hl₀.ne',one_pow]
  calc
    _ ≤ C*l^(2*n)*‖X t l y p - Z t l y p‖ := bound t ht l hl _ _
    _ ≤ C*l^(2*n)*(D*(l⁻¹)^(r+2*n)) :=
      mul_le_mul_of_nonneg_left (estimate t ht l hl y hy p hp hq)
        (mul_nonneg hC (pow_nonneg hl₀.le _))
    _ = (C*D)*(l⁻¹)^r := by
      rw [pow_add]
      calc
        _ = (C*D)*(l⁻¹)^r * (l^(2*n) * (l⁻¹)^(2*n)) := by ring
        _ = _ := by rw [hCancel,mul_one]

theorem FlightFrameTimeFit.mirror (h : FlightFrameTimeFit K X) (hK : IsCompact K) :
    FlightFrameTimeFit K (fun t l y p => flightFrameJ (X t l y p)) := by
  refine h.operate hK (fun _ _ => flightFrameJ)
    (fun _ _ _ _ u v => map_add flightFrameJ u v)
    (fun _ _ _ _ r u => map_smul flightFrameJ r u) ?_ ?_
  · refine ⟨0,1,zero_le_one,?_⟩
    intro t ht l hl u v
    rw [← map_sub,flight_frame_J.1.2.2.2]
    simp only [mul_zero,pow_zero,one_mul,le_refl]
  · intro z P
    obtain ⟨Q,hQ⟩ := flight_frame_time_mirror P
    refine ((FlightFrameTimeModes.backward (K := K) Q).fit.width (fun _ => conj z)
      (D := ‖conj z‖) (fun _ _ => le_rfl)).congr fun t ht l hl y p => ?_
    rw [flight_frame_J.2,hQ (le_trans (by norm_num) hl)]

end QG.Scalar.Fields
