import SynchronousBinary.Tsirelson.WordLine
import SynchronousBinary.Tsirelson.WordBoundary

/-! The simultaneous finite choice of an accurate line, a sufficiently
large penalty, and a matrix competitor. -/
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
open Level Threshold.Physical

abbrev Phys := Threshold.Physical.Table
abbrev Letters := Option (Fin 5)
abbrev EdgeTable := Letters → Letters → ℝ
abbrev Five := Fin 5 → ℝ
abbrev Seven := Fin 7 → ℝ

lemma symm_d {R : Phys} (hs : ∀ i j, R i j = R j i) (i j : Fin 5) : d R i j = d R j i := by
  rw [d_expand,d_expand,hs (tag j) (tag i),hs 6 (tag i),hs 6 (tag j)]
  ring

lemma symm_C {R : Phys} (hs : ∀ i j, R i j = R j i) (i j : Fin 5) : C R i j = C R j i := by
  unfold C
  rw [symm_d hs i j]
  ring

lemma formula_coeff {R : Phys} (hs : ∀ i j, R i j = R j i) (c a : Seven) (L : Fin 7 → ℕ) :
    Coeff (Dformula c a (d R) (z R) L) (-(L 6 * c 6)) (z R) 4 (C R) (t R) := by
  constructor
  · intro i j
    by_cases he : i = j
    · rw [he]
    unfold Dformula
    rw [if_neg he,if_neg (Ne.symm he)]
    cases i <;> cases j <;> first | rfl | exact congrArg (· + L 6 * c 6) (symm_d hs _ _)
  · intro i; simp [Dformula]
  · intro i j h
    simp [Dformula,h,C]
  · intro i; rfl


lemma choose_bound (c a : Seven) (z w : Five) (hc : ∀ i, i ≠ 0 → c i < 0)
    (m : Fin 5 → ℕ) (n K : ℝ) :
    ∃ J : ℕ, 2 ≤ J ∧ (∀ i, 2*m i ≤ J) ∧ n ≤ 2*((J:ℝ)-w 1) ∧
      ∀ (L : Fin 7 → ℕ), (∀ i, J < L i) →
      ∀ (s : Fin 5 → Fin 5 → ℝ) (i : Fin 5),
        n + K ≤ -square (Dformula c a s z L) (-(L 6*c 6)) z 4 i := by
  have he (i : Fin 5) : c (digit (some i)) < 0 := hc _ (by
    change (⟨i.val+1,_⟩ : Fin 7) ≠ (0 : Fin 7)
    intro h; exact Nat.succ_ne_zero i.val (congrArg Fin.val h))
  let b (i : Fin 5) := (n+K+a (digit (some i))-2*z i+z 4)/(-c (digit (some i)))
  obtain ⟨J,hJ⟩ := exists_nat_gt (|n|+|w 1|+∑ i, |b i|)
  let H := J + 2 + ∑ i, 2*m i
  have h' : (J:ℝ) ≤ H := by exact_mod_cast (show J ≤ H by unfold H; omega)
  have hs : 0 ≤ ∑ i, |b i| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨H,by unfold H; omega,fun i => ?_,?_,?_⟩
  · exact (single_le_sum (f := fun i => 2*m i) (fun j _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
  · linarith [le_abs_self n,le_abs_self (w 1),abs_nonneg n]
  · intro L hL s i
    have hl : (J:ℝ) ≤ L (digit (some i)) :=
      h'.trans (by exact_mod_cast (hL _).le)
    have hu : b i < J := lt_of_le_of_lt ((le_abs_self _).trans
      (show |b i| ≤ |n|+|w 1|+∑ i, |b i| from
        (single_le_sum (f := fun i => |b i|) (fun j _ => abs_nonneg _) (mem_univ i)).trans
          (le_add_of_nonneg_left (by positivity)))) hJ
    have hf := (div_le_iff₀ (neg_pos.mpr (he i))).mp (hu.le.trans hl)
    rw [square,adj,Dformula,if_pos rfl,secondDiag]
    linarith only [hf]


def fit (D : EdgeTable) (N : ℕ) (w : Five) (i : Fin 5) :=
  if i = 0 ∨ i = 4 then D none none * N - D (some i) (some i) else w i

def gap (D : EdgeTable) (N : ℕ) (w : Five) :=
  D none none * N - D (some 1) (some 1) - w 1

lemma fitted (D : EdgeTable) (N : ℕ) (w : Five)
    (m : Fin 5 → ℕ) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (i : Fin 5) (hi : 0 < m i) :
    D none none*N - D (some i) (some i) =
      fit D N w i + (if i = 1 then gap D N w else 0) := by
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> decide
  rcases he with rfl|rfl|rfl|rfl|rfl
  · rw [fit,if_pos (by decide),if_neg (by decide),add_zero]
  · rw [fit,if_neg (by decide),if_pos rfl,gap]; ring
  · rw [h₂] at hi; omega
  · rw [h₃] at hi; omega
  · rw [fit,if_pos (by decide),if_neg (by decide),add_zero]

lemma fitted_close (D : EdgeTable) (N : ℕ) (w : Five) {ε : ℝ}
    (he : |D none none| + |D none none*N - D (some 4) (some 4) - w 4| +
      |D none none*N - D (some 0) (some 0) - w 0| ≤ ε) :
    |D none none| ≤ ε ∧ ∀ i, |fit D N w i - w i| ≤ ε := by
  have h₀ := abs_nonneg (D none none)
  have h₁ := abs_nonneg (D none none*N - D (some 4) (some 4) - w 4)
  have h₂ := abs_nonneg (D none none*N - D (some 0) (some 0) - w 0)
  refine ⟨by linarith,fun i => ?_⟩
  rw [fit]
  split
  · rename_i hi
    rcases hi with rfl|rfl <;> linarith
  · rw [sub_self,abs_zero]; linarith

def edgeBound (m : Fin 5 → ℕ) (E : EdgeTable) :=
  ∑ u : Pos m, ∑ v : Pos m, |Cstar 0 E u v|

lemma edge_bound (E : EdgeTable) (m : Fin 5 → ℕ) (u v : Pos m) :
    -edgeBound m E ≤ Cstar 0 E u v := by
  have hu : (∑ w : Pos m, |Cstar 0 E u w|) ≤ edgeBound m E :=
    single_le_sum (f := fun i => ∑ j : Pos m, |Cstar 0 E i j|)
      (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ u)
  have hv : |Cstar 0 E u v| ≤ ∑ w : Pos m, |Cstar 0 E u w| :=
    single_le_sum (f := fun j => |Cstar 0 E u j|) (fun j _ => abs_nonneg _) (mem_univ v)
  exact (abs_le.mp (hv.trans hu)).1


variable {m : Fin 5 → ℕ} {η : ℝ} {A : Model} {P : Matrix (Pos m) (Pos m) A.A}

/-- Use the transfer on a single face and dominate all second-order
off-diagonal terms by the penalties at that same first parameter. -/
theorem penalized_of {D₀ : Model → Prop} (amp : HasAmplifications D₀)
    (ha : D₀ A) (hp : Solution A η P)
    (hz : bad 1 (lin A.real P) (dual A.real P) = 0) (hη : 0 < η)
    (h₂ : m 2 = 0) (h₃ : m 3 = 0) (w : Five) (f : Pos m → ℝ)
    (n K : ℝ) {N : ℕ} (hN : ∀ i, 2*m i < N)
    [Fintype (low m N)] [Fintype (high m N)] {r : ℝ}
    (hr : r * (Fintype.card (low m N) + η) = 1) (rp : 0 < r)
    {D E : EdgeTable} (hE : ∀ i, E i i = 0)
    {T : ℝ} {z : Five} {S : Fin 5 → Fin 5 → ℝ} {t : Five}
    (hc : Coeff D T z 4 S t)
    (face : FaceTransfer D₀ (labelCost m N) 1 η r D E Set.univ)
    (hg : n ≤ 2*gap D N w)
    (hk : ∀ u v : Pos m, -K ≤ Cstar 0 E u v)
    (hq : ∀ i, n + K ≤ -square D T z 4 i) :
    let H := regular S t (fit D N w) (D none none) f
    ∃ (B : MatrixState U) (Q : Matrix (Pos m) (Pos m) B.A), Solution (ofMatrix B) η Q ∧
      H (lin B.real Q) (mat B.real Q) (dual B.real Q) +
        n * bad 1 (lin B.real Q) (dual B.real Q) ≤
      H (lin A.real P) (mat A.real P) (dual A.real P) := by
  intro H
  obtain ⟨B,Q,hQ,hl⟩ := boundary_to_position D E (free D T z 4 η N f) hN
    amp hη hc.symm hE rfl hr rp face A ha P hp
  refine ⟨B,Q,hQ,?_⟩
  have hj {x : Pos m → ℝ} {M R : Moments (Pos m)} (v : Valid η x M R) :=
    separate hc (fit D N w) (fun i => if i = 1 then gap D N w else 0) N
    (fitted D N w m h₂ h₃) E f v
  have hv : Valid η (lin B.real Q) (mat B.real Q) (dual B.real Q) := valid hQ
  rw [hj hv,hj (valid hp),(valid hp).penalty_zero E hE _ 1 _ hz,add_zero] at hl
  exact (add_le_add_right (hv.coercive E hE _ 1 n K _ hg hk hq) _).trans hl


theorem choose_competitor_affine {R : Phys} (hR : Lines R) (ha : FaceModel A) (hp : Solution A η P)
    (hz : bad 1 (lin A.real P) (dual A.real P) = 0) (hη : 0 < η)
    (hη' : η < Fintype.card (Pos m)) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (w : Five) (f : Pos m → ℝ) (n : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R' : Phys) (w' : Five) (b : ℝ) (B : MatrixState U)
      (Q : Matrix (Pos m) (Pos m) B.A),
      (∀ i j, |R' i j - R i j| ≤ ε) ∧ (∀ i, |w' i - w i| ≤ ε) ∧ |b| ≤ ε ∧
      Solution (ofMatrix B) η Q ∧
      regular (C R') (t R') w' b f (lin B.real Q) (mat B.real Q) (dual B.real Q) +
        n * bad 1 (lin B.real Q) (dual B.real Q) ≤
      regular (C R') (t R') w' b f (lin A.real P) (mat A.real P) (dual A.real P) := by
  obtain ⟨k,K,hk⟩ := hR.2 ε hε
  obtain ⟨p,⟨R',hR',c,a,E,hs,h₀,hc,hpg,h₀₆,hE,hface⟩,hp'⟩ :=
    (hk.and_eventually (second_lengths k K hε)).exists
  obtain ⟨J,hJ,hJ',hg,hq⟩ := choose_bound c a (z R') w hc m n (edgeBound m E)
  obtain ⟨L,N,hN,hL,hcop,hinj,hneg,herr,hlarge⟩ :=
    hp' c a h₀ (hc 6 (by decide)) (hc 1 (by decide)) (hc 5 (by decide))
      (hc 2 (by decide)) hpg h₀₆ (w 0) (w 4) J
  have hn (i : Fin 5) : 2*m i < N := (hJ' i).trans_lt hN
  let _ : Fintype (low m N) := Fintype.ofEquiv _ (lowEquiv hn)
  let _ : Fintype (high m N) := Fintype.ofEquiv _ (highEquiv hn)
  let r := ((Fintype.card (low m N):ℝ) + η)⁻¹
  have rp : 0 < r := by unfold r; positivity
  have hr : r * (Fintype.card (low m N) + η) = 1 := inv_mul_cancel₀ (by positivity)
  have face := hface L (fun i => by have := hL i; omega) hcop hinj m N (by omega) hn
    η r hη hη' rp hr

  let D := Dformula c a (d R') (z R') L
  have hd (i : Letters) : D i i = secondDiag c a L (digit i) := if_pos rfl
  have hw : |D none none| + |D none none*N - D (some 4) (some 4) - w 4| +
      |D none none*N - D (some 0) (some 0) - w 0| ≤ ε := by
    simp only [hd]
    exact herr
  obtain ⟨hb,hw'⟩ := fitted_close D N w hw
  have hγ : n ≤ 2*gap D N w := by
    rw [gap,hd,hd]
    change n ≤ 2 * (secondDiag c a L 0*N - secondDiag c a L 2 - w 1)
    linarith only [hlarge,hg]
  obtain ⟨B,Q,hQ,hvalue⟩ := penalized_of face_amplifications ha hp hz hη h₂ h₃ w f n (edgeBound m E)
    hn hr rp hE (formula_coeff hs c a L) face hγ (edge_bound E m) (hq L hL _)
  exact ⟨R',fit D N w,D none none,B,Q,hR',hw',hb,hQ,hvalue⟩

theorem penalized (ha : Tested 5 A) (hp : Solution A η P)
    (hz : bad 1 (lin A.real P) (dual A.real P) = 0) (hη : 0 < η)
    (h₂ : m 2 = 0) (h₃ : m 3 = 0) (w : Five) (f : Pos m → ℝ)
    (n K : ℝ) {N : ℕ} (hN : ∀ i, 2*m i < N)
    [Fintype (low m N)] [Fintype (high m N)] {r : ℝ}
    (hr : r * (Fintype.card (low m N) + η) = 1) (rp : 0 < r)
    {D E : EdgeTable} (hE : ∀ i, E i i = 0)
    {T : ℝ} {z : Five} {S : Fin 5 → Fin 5 → ℝ} {t : Five}
    (hc : Coeff D T z 4 S t)
    (face : FaceTransfer (Tested 5) (labelCost m N) 1 η r D E Set.univ)
    (hg : n ≤ 2*gap D N w)
    (hk : ∀ u v : Pos m, -K ≤ Cstar 0 E u v)
    (hq : ∀ i, n + K ≤ -square D T z 4 i) :
    let H := regular S t (fit D N w) (D none none) f
    ∃ (B : MatrixState U) (Q : Matrix (Pos m) (Pos m) B.A), Solution (ofMatrix B) η Q ∧
      H (lin B.real Q) (mat B.real Q) (dual B.real Q) +
        n * bad 1 (lin B.real Q) (dual B.real Q) ≤
      H (lin A.real P) (mat A.real P) (dual A.real P) :=
  penalized_of (tested_amplifications 5) ha hp hz hη h₂ h₃ w f n K hN hr rp hE hc face hg hk hq

theorem choose_competitor {R : Phys} (hR : Lines R) (ha : Tested 5 A) (hp : Solution A η P)
    (hz : bad 1 (lin A.real P) (dual A.real P) = 0) (hη : 0 < η)
    (hη' : η < Fintype.card (Pos m)) (h₂ : m 2 = 0) (h₃ : m 3 = 0)
    (w : Five) (f : Pos m → ℝ) (n : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R' : Phys) (w' : Five) (b : ℝ) (B : MatrixState U)
      (Q : Matrix (Pos m) (Pos m) B.A),
      (∀ i j, |R' i j - R i j| ≤ ε) ∧ (∀ i, |w' i - w i| ≤ ε) ∧ |b| ≤ ε ∧
      Solution (ofMatrix B) η Q ∧
      regular (C R') (t R') w' b f (lin B.real Q) (mat B.real Q) (dual B.real Q) +
        n * bad 1 (lin B.real Q) (dual B.real Q) ≤
      regular (C R') (t R') w' b f (lin A.real P) (mat A.real P) (dual A.real P) :=
  choose_competitor_affine hR (.inl ha) hp hz hη hη' h₂ h₃ w f n hε

end SynchronousBinary.Tsirelson.Word.Force
