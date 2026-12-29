import SynchronousBinary.Tsirelson.BandSpectral
import SynchronousBinary.Tsirelson.BandLattice
import SynchronousBinary.Tsirelson.DistancesDefs

/-! Quasimode argument in dual form. A uniform spectral gap gives a bounded
solution to the inhomogeneous equation with a point source. A limit solution
cannot exist when the source pairs nontrivially with the target mode. -/
noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix
variable {d : ℕ}

theorem spectral_inverse (K : Mat d) (v : Family d) (e : Fin d → ℝ)
    (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i))
    (t δ : ℝ) (hδ : 0 < δ) (hgap : ∀ i, δ ≤ |e i-t|) (j : Fin d) :
    ∃ x : Fin d → ℝ, (∑ i, x i ^ 2) ≤ (1/δ)^2 ∧
      ∀ k, residual K t x k = if j = k then 1 else 0 := by
  let r (i : Fin d) := v i j / (e i - t)
  let x (k : Fin d) := ∑ i, v i k * r i
  refine ⟨x,?_,?_⟩
  · have h : ∑ k, x k ^ 2 = ∑ i, r i ^ 2 := ho.cols.parseval r
    rw [h]
    calc
      _ ≤ ∑ i, (v i j)^2 / δ^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsq : δ^2 ≤ (e i-t)^2 := by nlinarith [hgap i,sq_abs (e i-t)]
        unfold r
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq
      _ = (1/δ)^2 := by rw [← Finset.sum_div,ho.cols.unit j,div_pow,one_pow]

  · intro k
    simp only [residual,x,Finset.mul_sum]
    rw [Finset.sum_comm,← Finset.sum_sub_distrib,← ho.cols j k]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hF : (∑ l, K k l * (v i l * r i)) = e i * v i k * r i := by
      rw [← he i k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hF]
    have hne := abs_pos.mp (hδ.trans_le (hgap i))
    unfold r
    field_simp

theorem shift_square (x : Fin d → ℝ) (k : ℕ) :
    HasSum (fun i => shifted x k i ^ 2) (∑ j, x j ^ 2) := by
  let f (i : Fin d) : ℤ := i.val-k
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  have hz (i) (hi : i ∉ Set.range f) : shifted x k i ^ 2 = 0 := by
    unfold shifted
    split
    · next h =>
        exact (hi ⟨⟨((k:ℤ)+i).toNat,by omega⟩,by simp only [f]; omega⟩).elim
    · norm_num
  apply (hf.hasSum_iff hz).mp
  apply (hasSum_fintype (fun i => x i ^ 2)).congr_fun
  intro j
  rw [Function.comp_apply,shifted_eq x k (f j) j (by unfold f; omega)]

theorem shift_bound (x : Fin d → ℝ) (k : ℕ) (i : ℤ) {B : ℝ}
    (hb : ∑ j, x j ^ 2 ≤ B ^ 2) : |shifted x k i| ≤ |B| := by
  have h := (shift_square x k).summable.le_tsum i (fun _ _ => sq_nonneg _)
  rw [(shift_square x k).tsum_eq] at h
  exact sq_le_sq.mp (h.trans hb)


theorem compact_window {D k : ℕ → ℕ} {x : ∀ a, Fin (D a) → ℝ} {B : ℝ}
    (hb : ∀ a, (∑ i, x a i ^ 2) ≤ B ^ 2) :
    ∃ (u : ℤ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i, Tendsto (fun a => shifted (x (φ a)) (k (φ a)) i) atTop (𝓝 (u i))) ∧
      Summable (fun i => u i ^ 2) := by
  let y a := shifted (x a) (k a)
  have hmem a : y a ∈ Set.Icc (fun _ => -|B|) (fun _ => |B|) :=
    ⟨fun i => (abs_le.mp (shift_bound _ _ i (hb a))).1,
     fun i => (abs_le.mp (shift_bound _ _ i (hb a))).2⟩
  obtain ⟨u,_,φ,hφ,hu⟩ := isCompact_Icc.tendsto_subseq (x := y) hmem
  refine ⟨u,φ,hφ,tendsto_pi_nhds.mp hu,?_⟩
  apply summable_of_sum_le (fun _ => sq_nonneg _) (c := B ^ 2)
  intro s
  refine le_of_tendsto' (tendsto_finsetSum s fun i _ => (tendsto_pi_nhds.mp hu i).pow 2)
    fun a => ?_
  have h := shift_square (x (φ a)) (k (φ a))
  exact (h.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans (h.tsum_eq.le.trans (hb _))

namespace Lattice

theorem blocked {a b c : ℝ} {x y : ℤ → ℝ} {j : ℤ} (hx : Summable (fun i => x i ^ 2))
    (hy : Summable (fun i => y i ^ 2)) (he : Eqn a b c x)
    (hf : ∀ i : ℤ, (a * i + b) * y i + c * (y (i-1) + y (i+1)) =
      if j = i then 1 else 0) : x j = 0 := by
  let u : Vec := ⟨x,(square_iff _).mpr hx⟩
  let v : Vec := ⟨y,(square_iff _).mpr hy⟩
  have h := (((lp.hasSum_inner (𝕜 := ℝ) u (move v (-1))).add
    (lp.hasSum_inner (𝕜 := ℝ) u (move v 1))).sub
    ((lp.hasSum_inner (𝕜 := ℝ) (move u (-1)) v).add
     (lp.hasSum_inner (𝕜 := ℝ) (move u 1) v))).mul_left c
  rw [motion,motion,neg_neg,add_comm (inner ℝ u (move v 1)),sub_self,mul_zero] at h
  have h' : HasSum (fun i : ℤ => if j=i then x j else 0) 0 := by
    apply h.congr_fun
    intro i
    simp only [Real.inner_apply,move_apply,← sub_eq_add_neg]
    change _ = c * (x i * y (i-1) + x i * y (i+1) - (x (i-1) * y i + x (i+1) * y i))
    have hi := hf i
    split_ifs at hi ⊢
    · subst i
      linear_combination y j * he j - x j * hi
    · linear_combination y i * he i - x i * hi
  simpa using h'.tsum_eq

end Lattice


private theorem finite_flux {x y : ℤ → ℝ} (hx : Summable (fun i => x i ^ 2))
    (hy : Summable (fun i => y i ^ 2)) (m : ℤ) (w : ℤ → ℝ)
    (hw : ∀ i, |w i| ≤ 3) :
    HasSum (fun i : ℤ =>
      w i * (x i*y (i+m)-y i*x (i+m)) -
      w (i-m) * (x (i-m)*y i-y (i-m)*x i)) 0 := by
  let u : Lattice.Vec := ⟨x,(Lattice.square_iff _).mpr hx⟩
  let v : Lattice.Vec := ⟨y,(Lattice.square_iff _).mpr hy⟩
  have h : Summable (fun i => x i*y (i+m)-y i*x (i+m)) := by
    have h1 := lp.summable_inner (𝕜 := ℝ) u (Lattice.move v m)
    have h2 := lp.summable_inner (𝕜 := ℝ) v (Lattice.move u m)
    simp only [Real.inner_apply] at h1 h2
    exact h1.sub h2
  have h' : Summable (fun i => w i * (x i*y (i+m)-y i*x (i+m))) := by
    apply Summable.of_norm_bounded (h.norm.mul_left 3)
    intro i
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
  have h0 := h'.hasSum.sub ((Equiv.addRight (-m)).hasSum_iff.mpr h'.hasSum)
  rw [sub_self] at h0
  apply h0.congr_fun
  intro i
  simp [sub_eq_add_neg]


theorem SimpleMode.blocked {x y : ℤ → ℝ} {ω : ℝ} {j : ℤ} (h : SimpleMode ω x)
    (hy : Summable (fun i => y i ^ 2))
    (he : ∀ i, infinite y i - ω*y i = if j=i then 1 else 0) : x j = 0 := by
  have hf := finite_flux h.unit.summable hy 1 edge (fun i => by unfold edge; split <;> norm_num)
  have hg := finite_flux h.unit.summable hy 2 (fun _ => -5/8) (fun _ => by norm_num)
  have hs : HasSum (fun i : ℤ => if j=i then x j else 0) (0+0) := by
    apply (hf.add hg).congr_fun
    intro i
    have ha := h.eigen i
    have hb := he i
    unfold infinite at ha hb
    split_ifs at hb ⊢
    · subst i
      linear_combination y j * ha - x j * hb
    · linear_combination y i * ha - x i * hb
  simpa using hs.tsum_eq

end SynchronousBinary.Tsirelson.Band

