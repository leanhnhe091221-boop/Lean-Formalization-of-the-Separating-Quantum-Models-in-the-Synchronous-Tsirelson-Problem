import SynchronousBinary.Tsirelson.WordTwoPairs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! The two-scale choice of second lengths in Lemma 10.2. Indices
0,1,2,5,6 stand for the cheap letter, p, h, g, and the diamond. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter

/-- Formula (10.3) on the diagonal, with a common diamond term. -/
def secondDiag (c d : Fin 7 → ℝ) (L : Fin 7 → ℕ) (i : Fin 7) : ℝ :=
  L i * c i + L 6 * c 6 + d i

namespace Lengths

private lemma large_coprime (R K : ℕ) (hK : 0 < K) :
    ∃ v : ℕ, R < v ∧ Nat.Coprime v K := by
  refine ⟨R*K+1,Nat.lt_succ_of_le (Nat.le_mul_of_pos_right R hK),?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hd hk
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right
    (dvd_mul_of_dvd_right hk R)).mp hd))


set_option maxHeartbeats 1200000 in
private lemma complete {x y z w R : ℕ} (hx : R < x) (hy : R < y) (hz : R < z) (hw : R < w)
    (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w) (hc : Nat.Coprime (z*w) (x*y))
    (B : ℕ) :
    ∃ L : Fin 7 → ℕ, (∀ i, R < L i) ∧ (Pairwise fun i j => (L i).Coprime (L j)) ∧
      L 0 = z ∧ L 1 = x ∧ B < L 2 ∧ L 5 = y ∧ L 6 = w := by
  have h₁ := Nat.zero_lt_of_lt hx
  have h₂ := Nat.zero_lt_of_lt hy
  have h₃ := Nat.zero_lt_of_lt hz
  have h₄ := Nat.zero_lt_of_lt hw
  obtain ⟨h,hh,hhc⟩ := large_coprime (R+B) (x*y*z*w) (by positivity)
  have h₅ := Nat.zero_lt_of_lt hh
  obtain ⟨a,ha,hac⟩ := large_coprime R (x*y*z*w*h) (by positivity)
  have h₆ := Nat.zero_lt_of_lt ha
  obtain ⟨b,hb,hbc⟩ := large_coprime R (x*y*z*w*h*a) (by positivity)
  refine ⟨![z,x,h,a,b,y,w],?_,?_,rfl,rfl,by change B < h; omega,rfl,rfl⟩
  · have hr : R < h := by omega
    intro i
    fin_cases i <;> assumption
  · simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hc hhc hac hbc
    rcases hc with ⟨⟨_,_⟩,_,_⟩
    rcases hhc with ⟨⟨⟨_,_⟩,_⟩,_⟩
    rcases hac with ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩
    rcases hbc with ⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption |
      (apply Nat.Coprime.symm; assumption)


private lemma rounding {b D : ℝ} {R : ℕ} (hb : b < 0) (hD : D < (R+1)*b) :
    ∃ N : ℕ, R < N ∧ |b*N - D| ≤ |b| := by
  let q := D/b
  have hq : (R:ℝ)+1 < q := (lt_div_iff_of_neg hb).mpr hD
  have hq' : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have hn : ↑(R+1 : ℕ) ≤ q := by push_cast; exact hq.le
  refine ⟨⌊q⌋₊,(Nat.le_floor hn),?_⟩
  have hh : b*q = D := mul_div_cancel₀ _ hb.ne
  have h₁ := mul_le_mul_of_nonpos_left (Nat.floor_le hq') hb.le
  have h₂ := mul_le_mul_of_nonpos_left (Nat.lt_floor_add_one q).le hb.le
  rw [abs_of_neg hb,abs_le]
  constructor <;> linarith

private lemma negative_large {c : ℝ} (hc : c < 0) (d : ℝ) :
    ∃ B : ℕ, ∀ x : ℕ, B < x → x*c < d := by
  obtain ⟨B,hB⟩ := exists_nat_gt (d/c)
  exact ⟨B, fun x hx => (div_lt_iff_of_neg hc).mp (hB.trans (by exact_mod_cast hx))⟩

end Lengths


/-- Lemma 10.2 in the nested quantifier order. For each desired error, all
sufficiently large first parameters admit arbitrarily long second choices
with a correspondingly large positive penalty at h. -/
theorem second_lengths (k : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c d : Fin 7 → ℝ, 0 < c 0 → c 6 < 0 → c 1 < 0 → c 5 < 0 →
      c 2 < 0 → GoodRatio k n C |c 1| |c 5| → GoodRatio k n C |c 0| |c 6| →
      ∀ (up ug : ℝ) (R : ℕ), ∃ (L : Fin 7 → ℕ) (N : ℕ),
        R < N ∧ (∀ i, R < L i) ∧ (Pairwise fun i j => (L i).Coprime (L j)) ∧
        Function.Injective L ∧
        let D := secondDiag c d L
        D 0 < 0 ∧ |D 0| + |D 0*N-D 5-ug| + |D 0*N-D 1-up| ≤ ε ∧ R < D 0*N-D 2 := by
  let e := ε/10
  have he : 0 < e := by unfold e; positivity
  filter_upwards [PairApprox.simultaneous k C he] with n h
  intro c d h₀ h₆ h₁ h₅ h₂ hp hg up ug R
  rw [abs_of_neg h₁,abs_of_neg h₅] at hp
  rw [abs_of_pos h₀,abs_of_neg h₆] at hg
  obtain ⟨B,hB⟩ := Lengths.negative_large h₅ (-3*e*(R+1)-d 5-ug)
  obtain ⟨x,y,hx,hy,hxy,h₁₅,hsecond⟩ :=
    h (-c 1) (-c 5) (c 0) (-c 6) (by linarith) (by linarith) h₀ (by linarith)
      hp hg (up-ug-d 5+d 1) (-2*e-d 0) (R+B+2)
  obtain ⟨z,w,hz,hw,hzw,hc,h₀₆⟩ := hsecond (R+2)
  let b := z*c 0 + w*c 6 + d 0
  let Dg := y*c 5 + w*c 6 + d 5
  let Dp := x*c 1 + w*c 6 + d 1
  have hb : b < 0 := by unfold b; linarith [(abs_le.mp h₀₆).2]
  have hab : |b| ≤ 3*e := by rw [abs_of_neg hb]; unfold b; linarith [(abs_le.mp h₀₆).1]
  have hd : Dg + ug < (R+1)*b := by
    have hbw : w*c 6 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h₆.le
    have hlow := (abs_le.mp hab).1
    unfold Dg
    nlinarith [hB y (by omega),Nat.cast_nonneg (α := ℝ) R]
  obtain ⟨N,hN,hN'⟩ := Lengths.rounding hb hd
  obtain ⟨B',hB'⟩ := Lengths.negative_large h₂ (b*N - R - w*c 6 - d 2)
  obtain ⟨L,hL,hc',hz',hx',hh,hy',hw'⟩ := Lengths.complete (R := R+2)
    (by omega) (by omega) hz hw hxy hzw hc B'
  have hinj : Function.Injective L := by
    intro i j heq
    by_contra hne
    have hh' : Nat.Coprime (L i) (L j) := hc' hne
    rw [heq] at hh'
    exact Nat.not_coprime_of_dvd_of_dvd (show 1 < L j by have := hL j; omega)
      (dvd_refl _) (dvd_refl _) hh'
  refine ⟨L,N,hN,fun i => by have := hL i; omega,hc',hinj,?_⟩
  dsimp only [secondDiag]
  rw [hz',hw',hx',hy']
  change b < 0 ∧ |b| + |b*N-Dg-ug| + |b*N-Dp-up| ≤ ε ∧ R < b*N-(L 2*c 2+w*c 6+d 2)
  refine ⟨hb,?_,by linarith [hB' _ hh]⟩
  have hG : |b*N-Dg-ug| ≤ 3*e := by rw [sub_sub]; exact hN'.trans hab
  have hp' : |b*N-Dp-up| ≤ 4*e := by
    unfold Dp
    unfold Dg at hG
    obtain ⟨hga,hgb⟩ := abs_le.mp hG
    obtain ⟨hpa,hpb⟩ := abs_le.mp h₁₅
    rw [abs_le]
    constructor <;> linarith only [hga,hgb,hpa,hpb]
  linarith only [hG,hp',hab,show 10*e = ε by unfold e; ring]

end SynchronousBinary.Tsirelson.Word
