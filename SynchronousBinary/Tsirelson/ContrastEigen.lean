import SynchronousBinary.Tsirelson.ContrastJoint
import SynchronousBinary.Tsirelson.BandSpectral

/-! Eigenprojectors along the analytic anchor sequence (§13). The anchor
equation recovers a simple spectrum after rescaling by its small parameter.
A scalar translation at the limit does not change any eigenspace. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {d n : ℕ}

theorem Eig_commute {K : Mat d} (hs : Kᵀ = K) {x : Fin d → ℝ} {e : ℝ}
    (hx : Eig K e x) : K * vecMulVec x x = vecMulVec x x * K := by
  have h : K *ᵥ x = e • x := funext hx
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hs, h]
  ext i j
  simp only [vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem trace_rank_diff {v : Family d} (hv : OrthoRows v) (i j : Fin d) :
    let D := vecMulVec (v i) (v i) - vecMulVec (v j) (v j)
    trace (D * D) = 2 - 2 * (if i = j then 1 else 0) := by
  have h (p q : Fin d) : v p ⬝ᵥ v q = if p = q then 1 else 0 := hv p q
  dsimp only
  simp only [sub_mul,mul_sub,vecMulVec_mul_vecMulVec,trace_sub,trace_vecMulVec,
    dotProduct_smul,smul_eq_mul,h]
  by_cases hij : i = j
  · simp [hij]
  · norm_num [hij,Ne.symm hij]

theorem anchor_subseq (K : Mat d) (v : Family d) (e : Fin d → ℝ)
    (hi : Function.Injective e) (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i))
    (ε : ℕ → ℝ) (hp : ∀ k, 0 < ε k) (a G : ℕ → V d)
    (ha : ∀ k, a k = -(ε k • G k)) (r : ℝ)
    (hg : Tendsto (fun k => (G k).val) atTop (𝓝 (K - r • (1 : Mat d)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (w : ℕ → Family d) (s : ℕ → Fin d → ℝ),
      Tendsto w atTop (𝓝 v) ∧ (∀ k, Function.Injective (s k)) ∧
      (∀ k, OrthoRows (w k)) ∧ (∀ k i, Eig (a (φ k)).val (s k i) (w k i)) := by
  let S : ℕ → Mat d := fun k => (G k).val + r • (1 : Mat d)
  have hs (k) : (S k).IsSymm := by
    show (S k)ᵀ = S k
    simp only [S,transpose_add,transpose_smul,transpose_one,symm]
  have hl : Tendsto S atTop (𝓝 K) := by
    simpa only [sub_add_cancel] using hg.add
      (tendsto_const_nhds (x := r • (1 : Mat d)))
  obtain ⟨φ,hφ,w,b,hw,_,hb,ho',he'⟩ := simple_subseq K v e hi ho he S hs hl
  refine ⟨φ,hφ,w,fun k i => -(ε (φ k)) * (b k i - r),hw,?_,ho',?_⟩
  · intro k i j hij
    exact hb k (sub_left_inj.mp (mul_left_cancel₀ (neg_ne_zero.mpr (hp (φ k)).ne') hij))
  · intro k i
    have h : S (φ k) *ᵥ w k i = b k i • w k i := funext (he' k i)
    have h₀ : (a (φ k)).val = (- ε (φ k)) • (S (φ k) - r • (1 : Mat d)) := by
      rw [ha]
      simp only [S, add_sub_cancel_right,neg_smul]
      rfl
    have hw' : (a (φ k)).val *ᵥ w k i =
        ((-ε (φ k)) * (b k i - r)) • w k i := by
      rw [h₀,smul_mulVec,sub_mulVec,h,smul_mulVec,one_mulVec,mul_smul,sub_smul]
    exact congrFun hw'

end SynchronousBinary.Tsirelson.Response.Phys

