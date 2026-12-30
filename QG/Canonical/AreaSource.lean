import QG.ScalarModel.Optics

/-! Volume III · A matched signed cone, finite-setting subtraction and the independent
measurement of the sourced area variation at the Cauchy mark. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal Classical

namespace QG.Canonical.AreaSource
open ScalarModel ScalarModel.Null

/-- Identify the same observer time line and the same initial angle at
every amplitude. The screen is parallel along each of those affine rays. -/
def MatchedSky (g : ℝ → Metric4) (tip : Four) (U : ℝ → Rays) : Prop :=
  ∃ E : ℝ → Four →L[ℝ] Four, E 0 = ContinuousLinearMap.id ℝ Four ∧
    ∃ screen : ℝ → Space3 → ℝ → Space3 → Four,
      ∀ b > (0:ℝ), ∃ ε > (0:ℝ),
        let J := Set.Ioo (-ε) ε
        let D := J ×ˢ ({n : Space3 | 0 < ‖n‖} ×ˢ Set.Icc 0 b)
        (∀ m : ℕ, ContDiffOn ℝ m E J ∧
          ContDiffOn ℝ m (fun p : ℝ × Space3 × ℝ => U p.1 p.2.1 p.2.2) D ∧
          ContDiffOn ℝ m (fun p : (ℝ × Space3 × ℝ) × Space3 =>
            screen p.1.1 p.1.2.1 p.1.2.2 p.2) (D ×ˢ Set.univ)) ∧
        ∀ a ∈ J,
          (∃ ν > (0:ℝ), E a (1,0) = ν • ((1:ℝ), (0:Space3))) ∧
          (∀ v w, metricPair (g a tip) (E a v) (E a w) = minkowski v w) ∧
          ∀ n : Space3, ‖n‖ = 1 →
            U a n 0 = tip ∧ HasDerivWithinAt (U a n) (E a (-1,n)) (Set.Icc 0 b) 0 ∧
            let R := fun t => Real.sqrt (radiusSq (g a) (U a) t n)
            R 0 = 0 ∧ HasDerivWithinAt R 1 (Set.Icc 0 b) 0 ∧
            ∀ v : Space3, ⟪n,v⟫_ℝ = 0 → screen a n 0 v = E a (0,v) ∧
              ∀ t ∈ Set.Ioo 0 b, ∀ i,
                at4 (deriv (fun s => screen a n s v) t) i +
                  ∑ j, ∑ k, connection (g a) (U a n t) i j k *
                    at4 (deriv (U a n) t) j * at4 (screen a n t v) k = 0

def Remainder (loss : ℝ → ℝ) (quadratic C : ℝ) : Prop :=
  ∀ᶠ a in 𝓝 (0:ℝ), |loss a - quadratic*a^2| ≤ C*|a|^3

def menuWeight {n : ℕ} (p : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1 - ∑ i, p i
  | some i => p i

/-- All the relative entropies refer to restrictions on the very same
frames. Only entries of positive probability contribute to the last sum. -/
def MenuFrames {H : Hilbert} {M : Algebra H} {n : ℕ} (F : Corners H M)
    (entry : Option (Fin n) → State H) (ρ : State H) (p : Fin n → ℝ) (s k : ℝ) : Prop :=
  let ω := entry none
  ∃ d : Option (Fin n) → ℝ≥0∞, d none = 0 ∧
    (∀ i, FrameSubtraction F (entry i) ω 0 (d i).toReal (d i)) ∧
    (∃ D, FrameSubtraction F ρ ω s k D) ∧
    k = ∑ i, menuWeight p i * (d i).toReal ∧
    ∃ r : ∀ j, State (F.space j), Restriction F ρ r ∧
      ∃ a : Option (Fin n) → ℝ≥0∞,
        (∀ i, 0 < menuWeight p i → a i < ⊤ ∧
          ∃ z : ∀ j, State (F.space j), Restriction F (entry i) z ∧
            Tendsto (fun j => relative (z j) (r j)) atTop (𝓝 (a i))) ∧
        s = ∑ i, if 0 < menuWeight p i then menuWeight p i * (a i).toReal else 0

open scoped ContDiff in
structure Window (I : Band) (Y : Profile) where
  lo : ℝ
  hi : ℝ
  inside : I.A < lo ∧ lo < hi ∧ hi < I.B
  margin : ℝ
  marginPositive : 0 < margin
  signal : ∀ j, tsupport (Y j) ⊆ Set.Icc (lo+margin) (hi-margin)
  anchor : ℝ → ℝ
  anchorSmooth : ContDiff ℝ ∞ anchor
  anchorSupport : tsupport anchor ⊆ Set.Ioo I.A lo
  anchorMass : ∫ u, anchor u = 1
  mollifier : ℝ → ℝ
  mollifierSmooth : ContDiff ℝ ∞ mollifier
  symmetric : Function.Even mollifier
  positive : ∀ u, 0 ≤ mollifier u
  mollifierSupport : tsupport mollifier ⊆ Set.Icc (-1:ℝ) 1
  mollifierMass : ∫ u, mollifier u = 1

variable {I : Band} {Y : Profile}

def Window.bump (A : Window I Y) (δ u : ℝ) := δ⁻¹ * A.mollifier (u/δ)

def Window.primitive (A : Window I Y) (δ t v : ℝ) :=
  - (∫ u in Set.Iic v, A.bump δ (t-u) - A.anchor u) / 2

def Window.probe (A : Window I Y) (δ t : ℝ) (j : ModeIndex) : Profile :=
  fun k v => if k = j then deriv (fun r => A.primitive δ r v / r) t else 0

def Window.slope (A : Window I Y) (δ : ℝ) (j : ModeIndex) (t : ℝ) : ℝ :=
  deriv (fun r => (∫ u, A.bump δ (r-u) * Y j u)/r) t

def weight (I : Band) (t : ℝ) := I.B*(I.B-t)*t
def coefficient (c : Constants) (I : Band) (Y : Profile) := 8*Real.pi*c.G*focus I Y

def resolved (c : Constants) (A : Window I Y) (δ : ℝ) (line : Finset ModeIndex) : ℝ :=
  8*Real.pi*c.G*∑ j ∈ line, ∫ t in A.lo..A.hi, weight I t * (A.slope δ j t)^2

theorem resolvedLimit (c : Constants) (A : Window I Y) (lines : ℕ → Finset ModeIndex)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀)
    (error : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ J,
      |resolved c A δ (lines J) - coefficient c I Y| ≤ C*(δ^2 + (1+(J:ℝ))⁻¹)) :
    Tendsto (fun p : ℝ × ℕ => resolved c A p.1 (lines p.2))
      ((𝓝[>] (0:ℝ)) ×ˢ atTop) (𝓝 (coefficient c I Y)) := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioo 0 δ₀ := by
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ₀] with δ hpos hlt
    exact ⟨hpos, hlt⟩
  have radial : Tendsto (fun δ : ℝ => δ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have degree : Tendsto (fun J : ℕ => 1+(J:ℝ)) atTop atTop := by
    simpa only [add_comm] using tendsto_atTop_add_const_right atTop (1:ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have angular := tendsto_inv_atTop_zero.comp degree
  have bound : Tendsto (fun p : ℝ × ℕ => C*(p.1^2 + (1+(p.2:ℝ))⁻¹))
      ((𝓝[>] (0:ℝ)) ×ˢ atTop) (𝓝 0) := by
    simpa using ((radial.comp tendsto_fst).add (angular.comp tendsto_snd)).const_mul C
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [tendsto_fst.eventually hsmall, bound.eventually_lt_const hε] with p hp hbound
  rw [Real.dist_eq]
  exact (error p.1 hp p.2).trans_lt hbound

variable {c : Constants} {x : Realized c}

def fieldLaw (D : Spectrum x.H) (v : x.H.E) : Measure ℝ :=
  Measure.map (fun t => c.hbar*t) (D.law v)

def centredSquare (D : Spectrum x.H) (mean cap : ℝ) : Op x.H :=
  D.bounded fun t => ↑(min cap ((c.hbar*t-mean)^2))

def blankMean (D : Spectrum x.H) := ∫ t, t ∂fieldLaw D x.o

/-- At each setting the ordinary and Wick parts of the blank contribute
to this same physical law. Only the scalar shift changes on a used copy. -/
def Shift (D : Spectrum x.H) (used : x.H.E) (shift : ℝ) : Prop :=
  Integrable (fun t => |t|^4) (fieldLaw D x.o) ∧
  Integrable (fun t => |t|^4) (fieldLaw D used) ∧
  fieldLaw D used = Measure.map (fun t => t+shift) (fieldLaw D x.o)

def prepare (w : Field x) (test : Profile → Amp) (L : ℝ) (p : ℝ) (ρ : State x.H) :=
  ∀ U, ρ.read U = (1-p:ℝ)*ev x.o U + p*ev (w.W (dilate L (test Y)) x.o) U

def quadrature (w : Field x) (test : Profile → Amp) (A : Window I Y) (L δ : ℝ)
    (line : Finset ModeIndex) (ρ : State x.H) (N : ℕ) (cap : ℝ) : ℝ :=
  let mesh := (A.hi-A.lo)/N
  8*Real.pi*c.G * ∑ k : Fin N, ∑ j ∈ line,
    let t := A.lo + (k.val + (1/2:ℝ))*mesh
    let D := w.Φ (dilate L (test (A.probe δ t j)))
    let Q := centredSquare D (blankMean D) cap
    mesh * weight I t * ((ρ.read Q).re - (ev x.o Q).re)

/-- A different copy can be used for each generator. Clipping is removed
for each mesh at fixed setting. The remaining accuracy is per use. -/
def Sourced (w : Field x) (I : Band) (S : Set Species) (Y : Profile) (test : Profile → Amp) : Prop :=
  ∃ A : Window I Y, ∃ δ₀ > (0:ℝ), δ₀ < min A.margin (min (A.lo-I.A) (I.B-A.hi)) ∧
    ∃ lines : ℕ → Finset ModeIndex,
      (∀ J j, j ∈ lines J ↔ j.type ∈ S ∧ j.degree ≤ J) ∧
      (∀ j : ℕ, ∃ C > (0:ℝ), ∀ δ ∈ Set.Ioo 0 δ₀, ∀ J,
        |resolved c A δ (lines J) - coefficient c I Y| ≤ C*(δ^2 + (1+(J:ℝ))^(-(j:ℤ)))) ∧
      ∀ L > (0:ℝ), ∀ δ ∈ Set.Ioo 0 δ₀,
        (∀ j, j.type ∈ S → ∀ t ∈ Set.Icc A.lo A.hi,
          let f := dilate L (test (A.probe δ t j))
          smoothList (A.probe δ t j) I.range ∧ Amplitude f ∧
          Shift (w.Φ f) (w.W (dilate L (test Y)) x.o) (A.slope δ j t)) ∧
        ∀ J p, p ∈ Set.Icc (0:ℝ) 1 → ∀ ρ : State x.H, prepare (Y := Y) w test L p ρ →
          ∃ read : ℕ → ℝ,
            (∀ N, Tendsto (quadrature w test A L δ (lines J) ρ N) atTop (𝓝 (read N))) ∧
            Tendsto read atTop (𝓝 (p * resolved c A δ (lines J)))

end QG.Canonical.AreaSource
