import SynchronousBinary.Tsirelson.BandModes
import SynchronousBinary.Tsirelson.DistancesPick
import SynchronousBinary.Tsirelson.DistancesMixed

/-! §§14–15. Combine the physical spectral selection, the polarized Hessian
limits and the common scalar shift. No spectral assumptions are made about
the finite chain. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band

theorem selection : Selection := selection_of_pick pick

theorem lemma_15_1 {F : Predicate} (hf : FaceRules F) (hc : ChainResponse F)
    {ω : Fin 4 → ℝ} {u : Fin 4 → ℤ → ℝ}
    (hω : StrictMono ω) (hu : ∀ i, SimpleMode (ω i) (u i)) :
    MixedLimits F (fun i j => AppendixB.centralForm (u i) (u j)) :=
  mixed_limits hf hc selection hω hu

theorem proposition_15_2 (hc : ChainResponse (fun _ => Response.FaceTransfers))
    {ω : Fin 4 → ℝ} {u : Fin 4 → ℤ → ℝ}
    (hω : StrictMono ω) (hu : ∀ i, SimpleMode (ω i) (u i))
    (b : Fin 4 → ℝ) (t : System) :
    ∃ w ∈ matrixLimits, law w = law t ∧
      (∀ k : ℕ, (w.2.trace (sumOp w ^ k)).re = (t.2.trace (sumOp t ^ k)).re) ∧
      cost (fun i j => AppendixB.centralForm (u i) (u j)) b w ≤
        cost (fun i j => AppendixB.centralForm (u i) (u j)) b t :=
  four_of_block_transfers (block_transfers_of_limits (lemma_15_1 universalRules hc hω hu)) b t

end SynchronousBinary.Tsirelson.Band

