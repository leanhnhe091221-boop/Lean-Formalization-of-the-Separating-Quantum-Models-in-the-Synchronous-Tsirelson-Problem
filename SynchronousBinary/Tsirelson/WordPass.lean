import SynchronousBinary.Tsirelson.WordChoose
import SynchronousBinary.Tsirelson.WordShiftBlocks

/-! Taking the matrix limit of the coercive finite scores. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Filter ScalarTrace MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped ComplexOrder Topology
open Threshold.Physical

lemma pass_penalty {x b y : ℕ → ℝ} {x₀ b₀ y₀ : ℝ}
    (hx : Tendsto x (U : Filter ℕ) (𝓝 x₀))
    (hb : Tendsto b (U : Filter ℕ) (𝓝 b₀))
    (hy : Tendsto y (U : Filter ℕ) (𝓝 y₀))
    (hn : ∀ n, 0 ≤ b n) (he : ∀ n, x n + n*b n ≤ y n) :
    b₀ = 0 ∧ x₀ ≤ y₀ := by
  have h (a : ℝ) : x₀ + a*b₀ ≤ y₀ := by
    apply le_of_tendsto_of_tendsto (hx.add (hb.const_mul a)) hy
    have ha : ∀ᶠ n : ℕ in atTop, a ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop a)
    filter_upwards [ha.filter_mono Nat.hyperfilter_le_atTop] with n hs
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hs (hn n)) _).trans (he n)
  refine ⟨?_,by simpa using h 0⟩
  have hb₀ := ge_of_tendsto hb (Eventually.of_forall hn)
  by_contra hne
  have hpos := lt_of_le_of_ne hb₀ (Ne.symm hne)
  have hh := h ((y₀-x₀)/b₀ + 1)
  rw [add_mul,div_mul_cancel₀ _ hne] at hh
  linarith


lemma close_tendsto {x : ℕ → ℝ} {x₀ : ℝ}
    (hx : ∀ n : ℕ, |x n - x₀| ≤ 1/((n:ℝ)+1)) :
    Tendsto x (U : Filter ℕ) (𝓝 x₀) := by
  apply Tendsto.mono_left _ Nat.hyperfilter_le_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hx n).trans_lt hn

lemma physical_tendsto {R : Phys} {R' : ℕ → Phys}
    (h : ∀ i j, Tendsto (fun n => R' n i j) (U : Filter ℕ) (𝓝 (R i j))) :
    (∀ i j, Tendsto (fun n => C (R' n) i j) (U : Filter ℕ) (𝓝 (C R i j))) ∧
    ∀ i, Tendsto (fun n => t (R' n) i) (U : Filter ℕ) (𝓝 (t R i)) := by
  have hz (i : Fin 5) :
      Tendsto (fun n => z (R' n) i) (U : Filter ℕ) (𝓝 (z R i)) := by
    simp only [z_expand]
    exact (((h _ _).sub (h _ _)).sub (h _ _)).add ((h _ _).add (h _ _))
  refine ⟨fun i j => ?_,fun i => (hz 4).sub (hz i)⟩
  unfold C
  apply Tendsto.add _ (hz 4)
  apply Tendsto.sub _ (hz j)
  apply Tendsto.sub _ (hz i)
  simp only [d_expand]
  exact (((h _ _).sub (h _ _)).sub (h _ _)).add ((h _ _).add (h _ _))


variable {m : Fin 5 → ℕ} {η : ℝ} {A : Model} {P : Matrix (Pos m) (Pos m) A.A}
variable {R : Phys}

theorem transfer_regular_affine (hR : Lines R) (ha : FaceModel A) (hp : Solution A η P)
    (hz : bad 1 (lin A.real P) (dual A.real P) = 0) (hη : 0 < η)
    (hη' : η < Fintype.card (Pos m)) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (w : Five) (f : Pos m → ℝ) :
    ∃ (B : MatrixState flatU) (Q : Matrix (Pos m) (Pos m) B.A),
      Solution (ofMatrix B) η Q ∧ bad 1 (lin B.real Q) (dual B.real Q) = 0 ∧
      regular (C R) (t R) w 0 f (lin B.real Q) (mat B.real Q) (dual B.real Q) ≤
      regular (C R) (t R) w 0 f (lin A.real P) (mat A.real P) (dual A.real P) := by
  choose R' w' b B Q h₁ h₂' h₃' hQ he using fun n : ℕ =>
    choose_competitor_affine hR ha hp hz hη hη' h₂ h₃ w f n
      (show 0 < 1/((n:ℝ)+1) by positivity)
  obtain ⟨hc,ht⟩ := physical_tendsto (R := R) (R' := R')
    (fun i j => close_tendsto fun n => h₁ n i j)
  have hw (i : Fin 5) : Tendsto (fun n => w' n i) (U : Filter ℕ) (𝓝 (w i)) :=
    close_tendsto fun n => h₂' n i
  have hb : Tendsto b (U : Filter ℕ) (𝓝 0) :=
    close_tendsto fun n => by simpa using h₃' n
  obtain ⟨Q₀,hp₀,hs₀,hx,hxx⟩ := Shift.projection_limit B Q (fun n => (hQ n).1)
    (κ := η) (fun n => (hQ n).2)
  refine ⟨Shift.limit B,Q₀,⟨hp₀,hs₀⟩,?_⟩
  let X := fun n => lin (B n).real (Q n)
  let Y := fun n => mat (B n).real (Q n)
  let Z := fun n => dual (B n).real (Q n)
  let B₀ := Shift.limit B
  have hm := regular_tendsto (f := f) (x' := X) (M' := Y) (R' := Z)
    (x := lin B₀.real Q₀) (M := mat B₀.real Q₀) (R := dual B₀.real Q₀)
    hc ht hw hb (fun i => hx i i) (fun i j => hxx i i j j) (fun i j => hxx i j j i)
  have hbad := bad_tendsto (x' := X) (R' := Z)
    (x := lin B₀.real Q₀) (R := dual B₀.real Q₀) 1
    (fun i => hx i i) (fun i j => hxx i j j i)
  have htrial := regular_tendsto (f := f)
    (x' := fun _ => lin A.real P) (M' := fun _ => mat A.real P) (R' := fun _ => dual A.real P)
    (x := lin A.real P) (M := mat A.real P) (R := dual A.real P)
    hc ht hw hb (fun _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
      (fun _ _ => tendsto_const_nhds)
  exact pass_penalty hm hbad htrial (fun n => (valid (hQ n)).bad_nonneg 1) he

theorem transfer_regular (hR : Lines R) (ha : Tested 5 A) (hp : Solution A η P)
    (hz : bad 1 (lin A.real P) (dual A.real P) = 0) (hη : 0 < η)
    (hη' : η < Fintype.card (Pos m)) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (w : Five) (f : Pos m → ℝ) :
    ∃ (B : MatrixState flatU) (Q : Matrix (Pos m) (Pos m) B.A),
      Solution (ofMatrix B) η Q ∧ bad 1 (lin B.real Q) (dual B.real Q) = 0 ∧
      regular (C R) (t R) w 0 f (lin B.real Q) (mat B.real Q) (dual B.real Q) ≤
      regular (C R) (t R) w 0 f (lin A.real P) (mat A.real P) (dual A.real P) :=
  transfer_regular_affine hR (.inl ha) hp hz hη hη' h₂ h₃ w f

end SynchronousBinary.Tsirelson.Word.Force
