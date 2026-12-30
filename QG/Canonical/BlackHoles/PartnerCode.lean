import QG.Canonical.BlackHoles.PartnerWalk

/-! The emitted scalar packets carry the setting code. The ordinary frequencies are
separated throughout the reached walk. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Canonical.PartnerCode
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {g : Gates F d} {μ : Measure Mat3}
variable {D : PartnerFrame.Data s μ}

def cutoff (s : ScalarModel.BH.IdleLaw.Setting) : ℝ := (r s.1) ^ (1/3 : ℝ)

/-- Include the starting level and every destination of a positive transition. -/
def Reached (g : Gates F d) (initial : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen
    (fun m n => ∃ ν : ScalarModel.BH.IdleLaw.Word, 0 < transition g m ν ∧ n = m - index ν) initial

/-- A physical packet has one leg for each prescribed band in arbitrary
symmetric-sector order. -/
def Profile (d : Mesh s) (lines : List ℕ) {n : ℕ} (ω : Fin n → ℝ) : Prop :=
  ∃ assign : Fin lines.length ≃ Fin n,
    ∀ j, ω (assign j) ∈ PartnerPorts.portBand d (lines.get j)

def packetProfiles (P : PartnerPorts.Data x H F d D) (n : ℕ) : Set (Fin n → ℝ) :=
  {ω | ∃ a : PartnerFrame.Signs, Profile d (P.layout.lineList a) ω}

variable {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}

structure Valid (W : PartnerWalk.Data Y P) (initial : ℕ) : Prop where
  initialHigh : threshold s < mass s initial
  reached : ∀ m, Reached g initial m → m ∈ W.used
  ordinary : ∀ m, Reached g initial m → ∀ ν, 0 < transition g m ν →
    ∀ i ∈ ν.support, 0 < i.2 ∧ i.2 ∉ P.lines ∧
      PartnerPorts.portBand d i.2 ⊆ Set.Iio (cutoff s)
  partnerBands : ∀ l ∈ P.lines, PartnerPorts.portBand d l ⊆ Set.Ioi (cutoff s)
  packetProfile : ∀ slot j n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (P.packet slot j) k σ ≠ 0 →
    (∀ l, σ l = sc) ∧
      Profile d (P.layout.lineList j.2) (fun l => frequency c (k l))

variable {s' : ScalarModel.BH.IdleLaw.Setting} {d' : Mesh s'} {μ' : Measure Mat3}
variable {D' : PartnerFrame.Data s' μ'}

/-- Cross-setting separation uses the highest band across dyads and the
full scalar frequency profile within a dyad. -/
structure Distinct (P : PartnerPorts.Data x H F d D) (P' : PartnerPorts.Data x H F d' D') : Prop where
  topBand : s.1 ≠ s'.1 → Disjoint P.topBand P'.topBand
  code : s.1 = s'.1 → P.layout.code ≠ P'.layout.code
  profiles : s.1 = s'.1 → ∀ n, Disjoint (packetProfiles P n) (packetProfiles P' n)

end QG.Canonical.PartnerCode
