import SynchronousBinary.Tsirelson.RigidStability

/-! Uniformity when the physical parameters tend to an admissible limit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter
open scoped Topology
universe u
variable {n : ℕ}

structure Converges (q : ℕ → Weights n) (p : Weights n) : Prop where
  u : Tendsto (fun k => (q k).u) atTop (𝓝 p.u)
  v : Tendsto (fun k => (q k).v) atTop (𝓝 p.v)
  w : Tendsto (fun k => (q k).w) atTop (𝓝 p.w)
  z : Tendsto (fun k => (q k).z) atTop (𝓝 p.z)
  b : Tendsto (fun k => (q k).b) atTop (𝓝 p.b)

def MatConverges (N : ℕ → Mat n) (M : Mat n) : Prop :=
  ∀ i j, Tendsto (fun k => N k i j) atTop (𝓝 (M i j))

lemma pair_converges {q : ℕ → Pair (Site n)} {p : Pair (Site n)}
    (hu : Tendsto (fun k => (q k).u) atTop (𝓝 p.u))
    (hv : Tendsto (fun k => (q k).v) atTop (𝓝 p.v))
    (hx : ∀ i, Tendsto (fun k => (q k).x i) atTop (𝓝 (p.x i)))
    (he : ∀ k, (q k).endpt = p.endpt) (hf : ∀ k, (q k).flip = p.flip) :
    MatConverges (fun k => (q k).S) p.S ∧ MatConverges (fun k => (q k).T) p.T := by
  have hdiag (i : Site n) : Tendsto (fun k => (q k).f i) atTop (𝓝 (p.f i)) := by
    simp only [Pair.f,he]
    by_cases hi : i = p.endpt
    · simpa only [if_pos hi] using! (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
    simp only [if_neg hi]
    exact ((((hx i).pow 2).add (hu.pow 2)).sub (hv.pow 2)).div
      ((hu.const_mul 2).mul (hx i)) (mul_ne_zero (mul_ne_zero (by norm_num) p.hu.ne')
        (p.interior_ne_zero hi))
  have hamp (i : Site n) : Tendsto (fun k => (q k).g i) atTop (𝓝 (p.g i)) :=
    ((hdiag i).pow 2 |>.const_sub 1).sqrt
  have hS : MatConverges (fun k => (q k).S) p.S := by
    intro i j
    simp only [Pair.S_apply,hf]
    apply Tendsto.add
    · by_cases hi : i = j
      · simp only [if_pos hi]; exact hdiag _
      · simp only [if_neg hi]; exact tendsto_const_nhds
    · by_cases hi : p.flip i = j
      · simp only [if_pos hi]; exact hamp _
      · simp only [if_neg hi]; exact tendsto_const_nhds
  refine ⟨hS,?_⟩
  intro i j
  simp only [Pair.T,Pair.D,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    Matrix.diagonal_apply]
  apply (hv.inv₀ p.hv.ne').mul
  apply Tendsto.sub _ (hu.mul (hS i j))
  by_cases h : i=j
  · simp only [if_pos h]; exact hx i
  · simp only [if_neg h]; exact tendsto_const_nhds

lemma Converges.coords {q : ℕ → Weights n} {p : Weights n} (h : Converges q p)
    (i : Site n) : Tendsto (fun k => (q k).x i) atTop (𝓝 (p.x i)) := by
  simp only [Weights.x,coord]
  by_cases e : i.val % 2 = 0
  · simp only [if_pos e]
    exact (h.u.add h.v).sub (h.b.const_mul _)
  · simp only [if_neg e]
    exact (h.b.const_mul _).sub (h.u.add h.v)

def matDist (M N : Mat n) := ∑ i, ∑ j, |M i j - N i j|

lemma MatConverges.dist {N : ℕ → Mat n} {M : Mat n} (h : MatConverges N M) :
    Tendsto (fun k => matDist M (N k)) atTop (𝓝 0) := by
  have hz : (∑ _i : Site n, ∑ _j : Site n, (0 : ℝ)) = 0 := by simp
  rw [← hz]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  simpa only [sub_self,abs_zero] using ((h i j).const_sub (M i j)).abs

variable {B : Type*} [CStarAlgebra B]

lemma amplify_dist {E : Site n → Site n → B} (he : MatrixUnits E)
    (M N : Mat n) : ‖amplify E M - amplify E N‖ ≤ matDist M N := by
  simp only [amplify,matDist,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (he.norm_le i j)

lemma near_shift {p q : Weights n} {ε : ℝ} {S T U V : B}
    (h : Near p (ε/2) S T U V)
    (hs : matDist p.first.S q.first.S < ε/2) (ht : matDist p.first.T q.first.T < ε/2)
    (hu : matDist p.second.S q.second.S < ε/2) (hv : matDist p.second.T q.second.T < ε/2) :
    Near q ε S T U V := by
  obtain ⟨E,he,h₁,h₂,h₃,h₄⟩ := h
  have haux {X : B} {M N : Mat n} (ha : ‖X-amplify E M‖ < ε/2) (hb : matDist M N < ε/2) :
      ‖X-amplify E N‖ < ε := by
    linarith [norm_sub_le_norm_sub_add_norm_sub X (amplify E M) (amplify E N),amplify_dist he M N]
  exact ⟨E,he,haux h₁ hs,haux h₂ ht,haux h₃ hu,haux h₄ hv⟩

def weightDist (p q : Weights n) := (|p.u-q.u|+|p.v-q.v|)+(|p.w-q.w|+|p.z-q.z|)+|p.b-q.b|

lemma Converges.dist {q : ℕ → Weights n} {p : Weights n} (h : Converges q p) :
    Tendsto (fun k => weightDist p (q k)) atTop (𝓝 0) := by
  simpa only [weightDist,sub_self,abs_zero,add_zero] using!
    ((((h.u.const_sub p.u).abs.add (h.v.const_sub p.v).abs).add
     ((h.w.const_sub p.w).abs.add (h.z.const_sub p.z).abs)).add (h.b.const_sub p.b).abs)

lemma sym_norm {S : B} (hs : IsSelfAdjoint S) (hS : S*S=1) : ‖S‖ ≤ 1 := by
  have he : ‖star S * S‖ = ‖S‖ * ‖S‖ := CStarRing.norm_star_mul_self
  rw [hs.star_eq,hS] at he
  nlinarith [(IsStarProjection.one (R := B)).norm_le _]

lemma defect_dist (p q : Weights n) {S T U V : B}
    (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    ‖Defect p S T U V‖ ≤ ‖Defect q S T U V‖ + weightDist p q := by
  have ha (X : B) (h : ‖X‖ ≤ 1) (a : ℝ) : ‖a • X‖ ≤ |a| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have he : Defect p S T U V = Defect q S T U V +
      (((p.u-q.u) • S + (p.v-q.v) • T) + ((p.w-q.w) • U + (p.z-q.z) • V) -
        (p.b-q.b) • (1 : B)) := by unfold Defect; module
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (ha _ hs _) (ha _ ht _)))
      ((norm_add_le _ _).trans (add_le_add (ha _ hu _) (ha _ hv _)))))
      (ha _ ((IsStarProjection.one (R := B)).norm_le _) _))))

theorem moving_stability {q : ℕ → Weights n} {p : Weights n}
    (hex : Exact.{u} p) (h : Converges q p) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
    ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] (S T U V : B),
      IsSelfAdjoint S → IsSelfAdjoint T → IsSelfAdjoint U → IsSelfAdjoint V →
      S*S = 1 → T*T = 1 → U*U = 1 → V*V = 1 → ‖Defect (q k) S T U V‖ < δ →
      Near (q k) ε S T U V := by
  obtain ⟨δ,hd,hδ⟩ := stable_of_exact p hex (ε/2) (half_pos he)
  obtain ⟨hc₁,hc₂⟩ := pair_converges (q := fun k => (q k).first) (p := p.first)
    h.u h.v h.coords (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hc₃,hc₄⟩ := pair_converges (q := fun k => (q k).second) (p := p.second)
    h.w h.z (fun i => h.b.sub (h.coords i)) (fun _ => rfl) (fun _ => rfl)
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [h.dist.eventually (gt_mem_nhds (half_pos hd)),
    hc₁.dist.eventually (gt_mem_nhds (half_pos he)),hc₂.dist.eventually (gt_mem_nhds (half_pos he)),
    hc₃.dist.eventually (gt_mem_nhds (half_pos he)),hc₄.dist.eventually (gt_mem_nhds (half_pos he))]
    with k hk h₁ h₂ h₃ h₄
  intro B _ _ S T U V hs ht hu hv hS hT hU hV hsmall
  have hp : ‖Defect p S T U V‖ < δ := by
    change weightDist p (q k) < δ/2 at hk
    linarith [defect_dist p (q k) (sym_norm hs hS) (sym_norm ht hT) (sym_norm hu hU) (sym_norm hv hV)]
  exact near_shift (hδ B S T U V hs ht hu hv hS hT hU hV hp) h₁ h₂ h₃ h₄

end SynchronousBinary.Tsirelson.Rigid
