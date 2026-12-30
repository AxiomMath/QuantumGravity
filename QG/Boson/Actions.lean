import QG.Boson.Coherent
import QG.Boson.LegActions
import QG.Boson.Boost

/-! Volume I · Ordinary displacements, boosts, dilations and the two reflections. The
unitary extensions use equal Gram matrices on total coherent families. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {f g : Amp}

abbrev ValidAmp := {f : Amp // Amplitude f}

theorem coherent_range (e : Amp → H.E) :
    Set.range (fun f : ValidAmp => e f) = e '' {f | Amplitude f} := by
  ext v
  exact ⟨fun ⟨f, he⟩ => ⟨f, f.property, he⟩, fun ⟨f, hf, he⟩ => ⟨⟨f, hf⟩, he⟩⟩

def shiftCoeff (f g : Amp) := Complex.exp (-pairAmp f f / 2 - pairAmp f g)

namespace Sectors
variable (S : Sectors H)

theorem total : Total (fun f : ValidAmp => S.expVec f) := by
  rw [totalSpan, coherent_range]
  exact S.expVec_total

theorem expVec_congr (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) :
    S.expVec f = S.expVec g := by
  apply S.ext
  intro n
  apply (S.exponential hf n).trans
  apply EventuallyEq.trans _ (S.exponential hg n).symm
  have ha : ∀ᵐ k : Shell n ∂volume, ∀ j, f (k j) = g (k j) :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) j).ae he
  filter_upwards [ha] with k hk
  funext i
  simp only [exponentialSector, hk]

private theorem lift_exists (T : Amp → Amp)
    (hv : ∀ {f}, Amplitude f → Amplitude (T f))
    (hp : ∀ {f g}, Amplitude f → Amplitude g → pairAmp (T f) (T g) = pairAmp f g)
    (ho : ∀ {g}, Amplitude g → ∃ f, Amplitude f ∧ T f =ᵐ[volume] g) :
    ∃ U : Unitary H H, ∀ f, Amplitude f → U (S.expVec f) = S.expVec (T f) := by
  let y := fun f : ValidAmp => S.expVec (T f)
  have hy : Total y := by
    rw [totalSpan]
    apply S.expVec_total.mono
    apply Submodule.span_mono
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨f, hf, he⟩ := ho hg
    exact ⟨⟨f, hf⟩, S.expVec_congr (hv hf) hg he⟩
  have hgram : Matrix.gram ℂ (fun f : ValidAmp => S.expVec f) = Matrix.gram ℂ y := by
    ext ⟨f, hf⟩ ⟨g, hg⟩
    simp only [Matrix.gram_apply, y, S.coherent_pair hf hg,
      S.coherent_pair (hv hf) (hv hg), hp hf hg]
  obtain ⟨U, hU⟩ := totalEquiv S.total hy hgram
  exact ⟨U, fun f hf => hU ⟨f, hf⟩⟩

def boost (A : Lorentz) : Unitary H H :=
  (S.lift_exists (transformAmp A) (transform_valid A) (transform_pair A) (transform_onto A)).choose

theorem helicity (A : Lorentz) (f : Amp) (hf : Amplitude f) :
    S.boost A (S.expVec f) = S.expVec (transformAmp A f) :=
  (S.lift_exists (transformAmp A) (transform_valid A) (transform_pair A)
    (transform_onto A)).choose_spec f hf

private theorem dilation_exists (L : ℝ) (hL : 0 < L) :
    ∃ U : Unitary H H, ∀ f, Amplitude f → U (S.expVec f) = S.expVec (dilate L f) := by
  refine S.lift_exists (dilate L) (dilate_valid hL) (fun {_ _} _ _ => dilate_pair hL _ _) ?_
  intro g hg
  exact ⟨_, dilate_valid (inv_pos.mpr hL) hg, EventuallyEq.of_eq (dilate_inverse hL _)⟩

def scaling (L : ℝ) : Unitary H H :=
  if hL : 0 < L then (S.dilation_exists L hL).choose else LinearIsometryEquiv.refl ℂ H.E

theorem scalingLaw (L : ℝ) (hL : 0 < L) (f : Amp) (hf : Amplitude f) :
    S.scaling L (S.expVec f) = S.expVec (dilate L f) := by
  rw [scaling, dite_eq_left hL]
  exact (S.dilation_exists L hL).choose_spec f hf

private theorem sign_exists :
    ∃ U : Unitary H H, ∀ f, Amplitude f → U (S.expVec f) = S.expVec (signAmp f) := by
  refine S.lift_exists signAmp sign_valid (fun {_ _} _ _ => sign_pair _ _) ?_
  exact fun {_} hg => ⟨_, sign_valid hg, EventuallyEq.of_eq (sign_involutive _)⟩

def sign : Unitary H H := S.sign_exists.choose

theorem onSign (hf : Amplitude f) : S.sign (S.expVec f) = S.expVec (signAmp f) :=
  S.sign_exists.choose_spec f hf

theorem shift_inner {u : Amp} (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) :
    ⟪shiftCoeff f g • S.expVec (f + g), shiftCoeff f u • S.expVec (f + u)⟫_ℂ =
      ⟪S.expVec g, S.expVec u⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, S.coherent_pair (amplitude_add hf hg)
      (amplitude_add hf hu), S.coherent_pair hg hu, shiftCoeff, shiftCoeff, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_add, map_sub, map_div₀, map_neg, pair_conj, pair_conj,
    pair_add_left hf hg (amplitude_add hf hu), pair_add_right hf hu hf, pair_add_right hf hu hg]
  rw [map_ofNat]
  congr 1
  ring

private theorem displacement_exists (f : Amp) (hf : Amplitude f) :
    ∃ U : Unitary H H, ∀ g, Amplitude g →
      U (S.expVec g) = shiftCoeff f g • S.expVec (f + g) := by
  let y := fun g : ValidAmp => shiftCoeff f g • S.expVec (f + g)
  have hy : Total y := by
    rw [totalSpan]
    apply S.expVec_total.mono
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    let a : ValidAmp := ⟨-f + g, amplitude_add (amplitude_neg hf) hg⟩
    have ha : y a ∈ Submodule.span ℂ (Set.range y) :=
      Submodule.subset_span (Set.mem_range_self a)
    have hb := Submodule.smul_mem _ (shiftCoeff f a)⁻¹ ha
    rw [show y a = shiftCoeff f a • S.expVec (f + a.val) from rfl,
      inv_smul_smul₀ (show shiftCoeff f a ≠ 0 from Complex.exp_ne_zero _),
      show f + a.val = g from add_neg_cancel_left f g] at hb
    exact hb
  have hgram : Matrix.gram ℂ (fun g : ValidAmp => S.expVec g) = Matrix.gram ℂ y := by
    ext ⟨g, hg⟩ ⟨u, hu⟩
    exact (S.shift_inner hf hg hu).symm
  obtain ⟨U, hU⟩ := totalEquiv S.total hy hgram
  exact ⟨U, fun g hg => hU ⟨g, hg⟩⟩

def displacement (f : Amp) : Unitary H H := by
  classical
  exact if hf : Amplitude f then (S.displacement_exists f hf).choose else
    LinearIsometryEquiv.refl ℂ H.E

theorem ordinary (hf : Amplitude f) (hg : Amplitude g) :
    S.displacement f (S.expVec g) = shiftCoeff f g • S.expVec (f + g) := by
  rw [displacement, dite_eq_left hf]
  exact (S.displacement_exists f hf).choose_spec g hg

end Sectors
end QG.Boson
