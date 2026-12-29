import SynchronousBinary.Tsirelson.BandReindex
import SynchronousBinary.Tsirelson.BandGeneric

noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix

abbrev Bases := ∀ a : ℕ, Family (dim a)
abbrev Energies := ∀ a : ℕ, Fin (dim a) → ℝ
abbrev LabelSeq := ∀ a : ℕ, Fin (dim a)
abbrev VecSeq := ∀ a : ℕ, Fin (dim a) → ℝ

def Chosen (v : Bases) (i : LabelSeq) (x : VecSeq) : Prop :=
  ∀ a, vecMulVec (x a) (x a) = vecMulVec (v a (i a)) (v a (i a))

structure Selector (L : ℝ) (v : Bases) (e : Energies) : Prop where
  central (ω : ℝ) (u : ℤ → ℝ) : SimpleMode ω u →
    ∃ (i : LabelSeq) (x : VecSeq), Chosen v i x ∧ Localized x (fun a => 2*a) u ∧
      Tendsto (fun a => e a (i a)) atTop (𝓝 ω)
  distant (k : ℕ → ℕ) (t : ℝ) : 3/5 < t → t < 17/20 →
    Tendsto (fun a => (k a : ℝ)/(dim a : ℝ)) atTop (𝓝 t) →
    (∃ p : ℕ, ∀ᶠ a in atTop, k a % 2 = p) →
    ∃ (i : LabelSeq) (x : VecSeq) (u : ℤ → ℝ), Chosen v i x ∧ Localized x k u ∧
      ∀ j : ℤ, j % 2 = 1 → u j = 0

def Selection : Prop :=
  ∀ (L : ℝ), 20 < L → ∀ (v : Bases) (e : Energies),
    (∀ a, OrthoRows (v a)) → (∀ a i, Eig (op L a) (e a i) (v a i)) → Selector L v e

end SynchronousBinary.Tsirelson.Band

