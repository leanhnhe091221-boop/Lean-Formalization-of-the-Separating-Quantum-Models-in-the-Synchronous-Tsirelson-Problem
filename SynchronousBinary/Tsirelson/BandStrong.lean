import SynchronousBinary.Tsirelson.BandTransfer

/-! Strong convergence and simplicity in Lemma 14.1. The finite-dimensional
basis is arbitrary, so uniqueness of a label means spectral multiplicity one. -/
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix

theorem Localized.strong {d : ℕ → ℕ} {x : ∀ m, Fin (d m) → ℝ}
    {k : ℕ → ℕ} {u : ℤ → ℝ} (h : Localized x k u) :
    Tendsto (fun m => ∑' i, (shifted (x m) (k m) i - u i)^2) atTop (𝓝 0) := by
  have hq (m) := shift_square (x m) (k m)
  have hB (m) : HasSum (fun i => 2 * shifted (x m) (k m) i ^ 2 + 2 * u i ^ 2) (2*1+2*1) := by
    simpa only [h.unit m] using ((hq m).mul_left 2).add (h.norm.mul_left 2)
  have hu : HasSum (fun i => 2*u i^2 + 2*u i^2) (2*1+2*1) :=
    (h.norm.mul_left 2).add (h.norm.mul_left 2)
  have hn (m i) : |(shifted (x m) (k m) i-u i)^2| ≤
      2 * shifted (x m) (k m) i ^ 2 + 2 * u i ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (shifted (x m) (k m) i + u i)]
  have hs m : Summable (fun i => (shifted (x m) (k m) i - u i)^2) :=
    Summable.of_norm_bounded (hB m).summable (by simpa only [Real.norm_eq_abs] using hn m)
  refine moving_sum (fun m => (hs m).hasSum) hB (hasSum_zero (β:=ℤ)) hu (.of_forall hn) ?_ ?_
  · intro i
    simpa using ((h.lim i).sub_const (u i)).pow 2
  · intro i
    exact (((h.lim i).pow 2).const_mul 2).add_const _


theorem read_inner {m : ℕ} (x y : Fin (dim m) → ℝ) (j : ℤ) :
    HasSum (fun i => read x (j+i) * read y (j+i)) (∑ k, x k * y k) := by
  have h : HasSum (fun i => read x i * read y i) (∑ k, x k * y k) := by
    apply (idx_inj (m:=m) |>.hasSum_iff ?_).mp
    · simpa only [Function.comp_def,read_idx] using hasSum_fintype (fun k => x k * y k)
    · intro i hi
      rw [read_off hi,zero_mul]
  simpa only [Function.comp_def,Equiv.coe_addLeft] using (Equiv.addLeft j).hasSum_iff.mpr h

variable {L r α ω : ℝ} {g : ℕ → ℤ} {u : ℤ → ℝ} {v : Bases} {e : Energies}

theorem overlap_limit {x y : VecSeq} (hx : ∀ a, ∑ i, x a i ^ 2 = 1)
    (hy : ∀ a, ∑ i, y a i ^ 2 = 1) (hx' : WindowLimit atTop x g u)
    (hy' : WindowLimit atTop y g u) (hu : HasSum (fun i => u i ^ 2) 1) :
    Tendsto (fun a => ∑ i, x a i * y a i) atTop (𝓝 1) := by
  have hB (a) : HasSum (fun i => read (x a) (g a+i)^2 + read (y a) (g a+i)^2) (1+1) := by
    simpa only [hx,hy] using (read_sq (x a) (g a)).add (read_sq (y a) (g a))
  refine moving_sum (fun a => read_inner (x a) (y a) (g a)) hB hu (hu.add hu) ?_ ?_ ?_
  · filter_upwards with a i
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (read (x a) (g a+i)+read (y a) (g a+i))]
    · nlinarith [sq_nonneg (read (x a) (g a+i)-read (y a) (g a+i))]
  · intro i
    rw [sq]
    exact (hx' i).mul (hy' i)
  · intro i
    exact ((hx' i).pow 2).add ((hy' i).pow 2)


def IsolatedRow (e : Energies) (i : LabelSeq) :=
  ∀ᶠ m in atTop, ∀ j, e m j = e m (i m) → j = i m

theorem Target.isolated_row (ht : Target L r α ω u) (hg : Focus L g r)
    (hr : |1/L-r| < 1/2) (hs : 1/L-r ≠ 0)
    (hv : ∀ a, OrthoRows (v a)) (he : ∀ a i, Eig (op L a) (e a i) (v a i))
    (i : LabelSeq) (hl : Tendsto (fun a => e a (i a) - level L g α ω a) atTop (𝓝 0)) :
    IsolatedRow e i := by
  have step (a : ℕ) : ∃ j, e a j = e a (i a) ∧
      (j=i a → ∀ k, e a k=e a (i a) → k=i a) := by
    by_cases eq : ∀ k, e a k=e a (i a) → k=i a
    · exact ⟨i a,rfl,fun _ => eq⟩
    · push Not at eq
      obtain ⟨j,hj,hn⟩ := eq
      exact ⟨j,hj,fun h => (hn h).elim⟩
  choose j hj hsimp using step
  obtain ⟨x,hx,hx',hw,_⟩ := ht.sign_choice hg hr hs hv he i hl
  obtain ⟨y,hy,hy',hz,_⟩ := ht.sign_choice hg hr hs hv he j
    (by simp only [hj]; exact hl)
  have h := overlap_limit hx' hy' hw hz ht.unit
  filter_upwards [h.eventually_ne one_ne_zero] with a ha
  apply hsimp
  by_contra hne
  apply ha
  have h0 : (∑ k, v a (i a) k * v a (j a) k) = 0 := by
    rw [hv a,if_neg (Ne.symm hne)]
  rcases hx a with hu|hu <;> rcases hy a with hw'|hw' <;>
    simp [hu,hw',Finset.sum_neg_distrib,h0]

theorem Target.simple_pick (ht : Target L r α ω u) (hg : Focus L g r)
    (hr : |1/L-r| < 1/2) (hs : 1/L-r ≠ 0)
    (hv : ∀ a, OrthoRows (v a)) (he : ∀ a i, Eig (op L a) (e a i) (v a i)) :
    ∃ (i : LabelSeq) (x : VecSeq), Chosen v i x ∧
      (∀ a, ∑ j, x a j ^ 2 = 1) ∧
      WindowLimit atTop x g u ∧ Tight atTop x g (partner L g) ∧
      Tendsto (fun a => e a (i a) - level L g α ω a) atTop (𝓝 0) ∧ IsolatedRow e i := by
  obtain ⟨i,x,hi,hx,hw,hd,hl⟩ := pick hv he hg hr hs ht
  exact ⟨i,x,hi,hx,hw,hd,hl,ht.isolated_row hg hr hs hv he i hl⟩


open Recurrence
open AppendixB (zig)

/-- Lemma 14.1(i), including multiplicity one and convergence in the
squared norm after translating the physical sites. -/
theorem central_simple (hl : 20 < L) (hv : ∀ a, OrthoRows (v a))
    (he : ∀ a i, Eig (op L a) (e a i) (v a i)) (hu : SimpleMode ω u) :
    ∃ (i : LabelSeq) (x : VecSeq), Chosen v i x ∧ IsolatedRow e i ∧
      Tendsto (fun a => e a (i a)) atTop (𝓝 ω) ∧
      Localized x (fun a => 2*a) u ∧
      Tendsto (fun a => ∑' j, (shifted (x a) (2*a) j - u j)^2) atTop (𝓝 0) := by
  have hp : 0 < L := by linarith
  have ha : 0 < 1/L := by positivity
  have hb : 1/L < 1/20 := by rw [div_lt_iff₀ hp]; linarith
  have hf : Focus L (fun _ => 0) 0 :=
    ⟨hp,by simp [Speed],by norm_num,by linarith,fun _ _ => rfl⟩
  obtain ⟨i,x,hi,hx,hw,_,hE,hS⟩ := (central_target hl hu).simple_pick hf
    (by rw [sub_zero,abs_of_pos ha]; linarith) (by linarith) hv he
  have hc : Localized x (fun a => 2*a) u :=
    ⟨hx,fun j => by simpa only [zero_add,read,zig_inv] using hw (zig j),hu.unit⟩
  exact ⟨i,x,hi,hS,by simpa [level,profile] using hE.add_const ω,hc,hc.strong⟩

/-- Lemma 14.1(ii), with the reference energy expressed in the integer
coordinate ξ − 1/2. -/
theorem distant_simple (hl : 20 < L) (hv : ∀ a, OrthoRows (v a))
    (he : ∀ a i, Eig (op L a) (e a i) (v a i)) {k : ℕ → ℕ} {t : ℝ} {p : ℕ}
    (ht : 3/5 < t) (ht' : t < 17/20)
    (hk : Tendsto (fun a => (k a:ℝ)/(dim a:ℝ)) atTop (𝓝 t))
    (hp : ∀ᶠ a in atTop, k a % 2 = p) :
    ∃ (i : LabelSeq) (x : VecSeq) (w : ℤ → ℝ), Chosen v i x ∧ IsolatedRow e i ∧
      Tendsto (fun a => e a (i a) - profile (scale L a) ((center k a:ℝ)+1/2)) atTop (𝓝 0) ∧
      Localized x k w ∧ (∀ j, j % 2 = 1 → w j = 0) ∧
      Tendsto (fun a => ∑' j, (shifted (x a) (k a) j - w j)^2) atTop (𝓝 0) := by
  have hl' : 0 < L := by linarith
  have ha : 0 < 1/L := by positivity
  have hb : 1/L < 1/20 := by rw [div_lt_iff₀ hl']; linarith
  obtain ⟨r,hg,hr,hr'⟩ := center_speed ht ht' hk hp
  obtain ⟨h₀,h₁,h₂⟩ := far_parameters hl hr
  have hf : Focus L (center k) r := by
    refine ⟨hl',hg,by linarith,?_,fun h => (h₀ h).elim⟩
    intro h
    have hh : 2*r*L=1 := by
      have ht : 2*r = 1/L := by linarith
      rw [ht,div_mul_cancel₀ _ hl'.ne']
    apply h₂
    unfold gradient
    linarith
  have hbd : |1/L-r| < 1/2 := by
    rw [abs_lt]
    obtain ⟨h,h'⟩ := abs_lt.mp hr'
    constructor <;> linarith
  obtain ⟨u,hu,ho⟩ := distant_target hl hr
  obtain ⟨i,x,hi,hx,hw,hT,hE,hS⟩ := hu.simple_pick hf hbd h₁ hv he
  have hc := localize_far hl' hp h₀ hg hx hw hT hu.unit ho
  exact ⟨i,x,_,hi,hS,by simpa only [level,add_zero] using hE,hc,
    fun j hj => ho _ (by rwa [localPerm_mod]),hc.strong⟩

end SynchronousBinary.Tsirelson.Band

