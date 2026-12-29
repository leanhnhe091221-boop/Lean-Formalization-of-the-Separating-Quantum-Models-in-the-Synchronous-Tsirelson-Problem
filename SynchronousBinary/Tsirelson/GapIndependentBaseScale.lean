import SynchronousBinary.Tsirelson.GapIndependentFixedScale
import SynchronousBinary.Tsirelson.AppendixALabels
import SynchronousBinary.Tsirelson.PermuteBase
import SynchronousBinary.Tsirelson.WordGeneratorBaseScale

/-! Appendix A.2. Scale every labeled root and all five field
coefficients, fixing the weights and both sets of edge amplitudes. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
set_option maxHeartbeats 500000
variable {n : ℕ}

theorem normalized_amplitudes (q : Rigid.Weights n) (x : Fin 8 → ℝ)
    (h : Matches q (pad8 x)) (i : Rigid.Site n) :
    q.first.g i ∈ algebraicClosure (normalizedField x) ℝ ∧
    q.second.g i ∈ algebraicClosure (normalizedField x) ℝ := by
  let K := normalizedField x
  let p := pad8 x
  have h0 : p 0 ∈ K := normalized_mem x 0
  have h1 : p 1 ∈ K := normalized_mem x 1
  have h2 : p 2 ∈ K := normalized_mem x 2
  have hb : realB (dim n) p ∈ K := K.mul_mem (K.sub_mem (K.add_mem
    (K.add_mem K.one_mem h0) h1) h2) (K.inv_mem (K.natCast_mem (2*n+1)))
  have hx' (l) : realX (dim n) p l ∈ K := by
    unfold realX
    split
    · exact K.sub_mem (K.add_mem K.one_mem h0) (K.mul_mem (K.natCast_mem l) hb)
    · exact K.sub_mem (K.sub_mem (K.mul_mem (K.add_mem (K.natCast_mem l) K.one_mem)
        hb) K.one_mem) h0
  constructor
  · apply g_algebraic K q.first
    · change q.u ∈ K
      rw [h.u]; exact K.one_mem
    · change q.v ∈ K
      rw [h.v]; exact h0
    intro j
    rw [← h.x]; exact hx' _
  · apply g_algebraic K q.second
    · change q.w ∈ K
      rw [h.w]; exact h1
    · change q.z ∈ K
      rw [h.z]; exact h2
    intro j
    rw [← h.y]
    exact K.sub_mem hb (hx' _)

theorem base_scale (q : Rigid.Weights n) (x : Fin 8 → ℝ) (h : Matches q (pad8 x))
    (hx : AlgebraicIndependent ℚ x) (r : Rigid.Site n → ℝ) (hr : RootList n x r) :
    Permute.BaseScale r x q := by
  intro t ht
  obtain ⟨L,σ,hfix,hscale⟩ := fixed_scale x hx t ht
  have hs (i) : ∃ y : L, (y : ℝ) = r i ∧ σ y = (t:L) * y := by
    apply hscale
    exact mem_algebraicClosure_iff.mpr (normalized_root (hx.ne_zero 3)
      (Fin.val : Rigid.Site n → ℕ) (2*n+1) (r i) (hr i))
  choose s he hσ using hs
  refine ⟨L,s,he,σ,hσ,?_,?_,?_⟩
  · intro i
    have hi := scale_coordinates x hx i
    have hm : (if i.val < 3 then x i else (x 3)⁻¹ * x i) ∈
        algebraicClosure (normalizedField x) ℝ :=
      (algebraicClosure (normalizedField x) ℝ).algebraMap_mem (⟨_,hi⟩ : normalizedField x)
    by_cases hp : i.val < 3
    · simp only [if_pos hp] at hm ⊢
      exact hfix _ hm
    · simp only [if_neg hp] at hm ⊢
      exact hscale _ hm
  · exact fun i => hfix _ (normalized_amplitudes q x h i).1
  · exact fun i => hfix _ (normalized_amplitudes q x h i).2

end SynchronousBinary.Tsirelson.AppendixA
