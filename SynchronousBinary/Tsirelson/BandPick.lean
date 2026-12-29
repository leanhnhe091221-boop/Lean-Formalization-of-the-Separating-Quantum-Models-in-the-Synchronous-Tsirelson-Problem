import SynchronousBinary.Tsirelson.BandEquation

noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

def Pick : Prop :=
  ∀ {L : ℝ} {v : Bases} {e : Energies},
    (∀ a, OrthoRows (v a)) → (∀ a i, Eig (op L a) (e a i) (v a i)) →
    ∀ {g : ℕ → ℤ} {r α ω : ℝ} {u : ℤ → ℝ},
    Focus L g r → |1/L-r| < 1/2 → 1/L-r ≠ 0 → Target L r α ω u →
    ∃ (i : LabelSeq) (x : VecSeq), Chosen v i x ∧
      (∀ a, ∑ j, x a j ^ 2 = 1) ∧
      WindowLimit atTop x g u ∧ Tight atTop x g (partner L g) ∧
      Tendsto (fun a => e a (i a) - level L g α ω a) atTop (𝓝 0)

end SynchronousBinary.Tsirelson.Band

