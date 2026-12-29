import SynchronousBinary.Tsirelson.BandModel

/-! The limiting recurrence at each of the two windows in Lemma 14.1.
The change of coordinates by zig puts the central recurrence in the
form (14.2). At every other window the two parities decouple. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open AppendixB (zig)
set_option maxHeartbeats 1000000

namespace Recurrence
variable {L r α ω : ℝ} {x y : ℤ → ℝ}

def gradient (L r : ℝ) := 1 - 2*r*L
def weight (r : ℝ) := -(5/16 / 2) * (amplitude r)^2
def part (q : ℤ) (y : ℤ → ℝ) (i : ℤ) := y (2*i+q)

theorem part_sum (hy : Summable (fun i => y i ^ 2)) (q : ℤ) :
    Summable (fun i => part q y i ^ 2) :=
  hy.comp_injective (i:=fun i : ℤ => 2*i+q) (fun i j h => by change 2*i+q = 2*j+q at h; omega)

theorem part_formula (hr : r ≠ 0) (y : ℤ → ℝ) (q i : ℤ) :
    model L r α ω y (2*i+q) =
      (2 * gradient L r * (i:ℝ) + (gradient L r * ((q:ℝ)+1/2-α) - ω)) * part q y i +
      weight r * (part q y (i-1) + part q y (i+1)) := by
  unfold model gradient weight part
  rw [if_neg hr, show 2*(i-1)+q = 2*i+q-2 by omega,
    show 2*(i+1)+q = 2*i+q+2 by omega]
  push_cast
  ring

theorem part_eqn (hr : r ≠ 0) (he : ∀ i, model L r α ω y i = 0) (q : ℤ) :
    Lattice.Eqn (2 * gradient L r) (gradient L r * ((q:ℝ)+1/2-α) - ω) (weight r)
      (part q y) := by
  intro i
  rw [← part_formula hr, he]

theorem no_mode (hr : r ≠ 0) (hg : gradient L r ≠ 0) (hy : Summable (fun i => y i ^ 2))
    (he : ∀ i, model L r α ω y i = 0) (q : ℤ)
    (hne : ∀ k : ℤ, 2*gradient L r*k ≠ gradient L r*((q:ℝ)+1/2-α)-ω) : y q = 0 := by
  simpa only [part, mul_zero, zero_add] using Lattice.displaced_zero
    (mul_ne_zero (by norm_num) hg) hne (part_sum hy q) (part_eqn hr he q) 0

theorem reflected (hl : 0 < L) (r : ℝ) :
    gradient L (1/L-r) = -gradient L r := by
  unfold gradient
  field_simp
  ring

theorem central_formula (L ω : ℝ) (y : ℤ → ℝ) (i : ℤ) :
    model L 0 0 ω y (zig i) = infinite (fun j => y (zig j)) i - ω * y (zig i) := by
  rw [infinite_formula]
  have ha : amplitude 0 = 2 := by norm_num [amplitude]
  rw [model,ha]
  by_cases h : i%2=0
  · simp only [zig, h, show (i-1)%2 ≠ 0 by omega,show (i+1)%2 ≠ 0 by omega,
      show (i-2)%2 = 0 by omega,show (i+2)%2 = 0 by omega,if_true,if_false,
      show -1 - -i = i-1 by omega,show 1 - -i = i+1 by omega,
      show -i+2 = -(i-2) by omega,show -i-2 = -(i+2) by omega, Int.cast_neg]
    ring
  · simp only [zig,h,show (i-1)%2 = 0 by omega,show (i+1)%2 = 0 by omega,
      show (i-2)%2 ≠ 0 by omega,show (i+2)%2 ≠ 0 by omega,if_true,if_false,
      show -1 - i = -(i+1) by omega, show 1-i = -(i-1) by omega]
    ring

end Recurrence
open Recurrence

theorem central_target {L ω : ℝ} {u : ℤ → ℝ} (hl : 20 < L) (hu : SimpleMode ω u) :
    Target L 0 0 ω (fun i => u (zig i)) := by
  have hl' : 0 < L := by linarith
  refine ⟨perm.hasSum_iff.mpr hu.unit,?_,?_,?_⟩
  · intro y hy he
    obtain ⟨s,hs⟩ := hu.simple (fun i => y (zig i)) (perm.summable_iff.mpr hy) (by
      intro i
      exact sub_eq_zero.mp ((central_formula L ω y i).symm.trans (he _)))
    refine ⟨s,fun i => ?_⟩
    simpa only [zig_inv] using hs (zig i)
  · intro y j hy he
    apply hu.blocked (y:=fun i => y (zig i)) (perm.summable_iff.mpr hy)
    intro i
    rw [← central_formula L,he]
    have h : j = zig i ↔ zig j = i := by
      constructor
      · rintro rfl
        exact zig_inv i
      · intro h
        rw [← h,zig_inv]
    simp only [h]
  · intro y hy he q
    have hg : gradient L (1/L-0) = -1 := by rw [reflected hl']; simp [gradient]
    refine no_mode (by rw [sub_zero]; positivity) (by rw [hg]; norm_num) hy he q ?_
    intro k hk
    rw [hg] at hk
    apply hu.isolated (2*k-q)
    push_cast
    linarith

namespace Recurrence

def evenExt (x : ℤ → ℝ) (i : ℤ) := if i%2=0 then x (i/2) else 0

theorem evenExt_even (x : ℤ → ℝ) (i : ℤ) : evenExt x (2*i) = x i := by
  rw [evenExt, if_pos (by omega),show 2*i/2=i by omega]

theorem evenExt_norm (x : Lattice.Vec) (hx : ‖x‖ = 1) :
    HasSum (fun i => evenExt x i ^ 2) 1 := by
  have hin : Function.Injective (fun i : ℤ => 2*i) := by intro i j h; dsimp at h; omega
  refine (hin.hasSum_iff ?_).mp ?_
  · intro i hi
    have he : i%2 ≠ 0 := fun h => hi ⟨i/2,by change 2*(i/2)=i; omega⟩
    simp [evenExt,he]
  · have h := Lattice.square_sum x
    rw [hx,one_pow] at h
    exact h.congr_fun (fun i => by simp only [Function.comp_apply,evenExt_even])

theorem even_eqn {L r : ℝ} (hr : r ≠ 0) {y : ℤ → ℝ}
    (he : ∀ i, model L r (1/2) 0 y i = 0) :
    Lattice.Eqn (2 * gradient L r) 0 (weight r) (part 0 y) := by
  simpa only [Int.cast_zero,zero_add,sub_self,mul_zero,sub_zero] using part_eqn hr he 0

theorem odd_exclude {L r : ℝ} (hr : r ≠ 0) (hg : gradient L r ≠ 0) {y : ℤ → ℝ}
    (hy : Summable (fun i => y i ^ 2)) (he : ∀ i, model L r (1/2) 0 y i = 0)
    (q : ℤ) (hq : q%2 ≠ 0) : y q = 0 := by
  refine no_mode hr hg hy he q ?_
  intro k hk
  have heq : (2:ℝ)*k = q := mul_left_cancel₀ hg (by linarith)
  have heq' : 2*k = q := by exact_mod_cast heq
  omega

theorem far_parameters {L r : ℝ} (hl : 20 < L) (hr : 1/10 < |r|) :
    r ≠ 0 ∧ 1/L-r ≠ 0 ∧ gradient L r ≠ 0 := by
  have h : 0 < L := by linarith
  have hp : 1/L < (1:ℝ)/10 := by rw [div_lt_iff₀ h]; linarith
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩
  · simp only [he,abs_zero] at hr
    linarith
  · rw [← sub_eq_zero.mp he, abs_of_pos (by positivity : 0 < 1/L)] at hr
    linarith
  · unfold gradient at he
    have he' : r = 1/(2*L) := (eq_div_iff (by positivity : 2*L ≠ 0)).mpr (by linarith)
    rw [he',abs_of_pos (by positivity : 0 < 1/(2*L)),lt_div_iff₀ (by positivity : 0 < 2*L)] at hr
    linarith

theorem reflected_exclude {L r : ℝ} (hl : 0 < L) (hr : 1/L-r ≠ 0)
    (hg : gradient L r ≠ 0) {y : ℤ → ℝ}
    (hy : Summable (fun i => y i ^ 2)) (he : ∀ i, model L (1/L-r) (1/4-1/2) 0 y i = 0)
    (q : ℤ) : y q = 0 := by
  have hg' : gradient L (1/L-r) ≠ 0 := by rw [reflected hl]; exact neg_ne_zero.mpr hg
  refine no_mode hr hg' hy he q ?_
  intro k hk
  have heq : (8:ℝ)*k = 4*q+3 := mul_left_cancel₀ hg' (by linarith)
  have heq' : 8*k = 4*q+3 := by exact_mod_cast heq
  omega

end Recurrence

theorem distant_target {L r : ℝ} (hl : 20 < L) (hr : 1/10 < |r|) :
    ∃ u : ℤ → ℝ, Target L r (1/2) 0 u ∧ ∀ i, i%2=1 → u i=0 := by
  obtain ⟨hr',hr'',hg⟩ := far_parameters hl hr
  have hne : 2 * gradient L r ≠ 0 := mul_ne_zero (by norm_num) hg
  obtain ⟨x,hx,he⟩ := Lattice.zero_mode _ (weight r) hne
  refine ⟨evenExt x,⟨evenExt_norm x hx,?_,?_,?_⟩,fun i hi => by simp [evenExt,hi]⟩
  · intro y hy hf
    let z : Lattice.Vec := ⟨part 0 y, (Lattice.square_iff _).mpr (part_sum hy 0)⟩
    obtain ⟨s,hs⟩ := he.unique hne hx (y:=z) (even_eqn hr' hf)
    refine ⟨s,fun i => ?_⟩
    by_cases h : i%2=0
    · have hh := hs (i/2)
      change y (2*(i/2)+0) = s*x (i/2) at hh
      rw [show 2*(i/2)+0=i by omega] at hh
      rwa [evenExt,if_pos h]
    · rw [evenExt,if_neg h,mul_zero]
      exact odd_exclude hr' hg hy hf i h
  · intro y j hy hf
    unfold evenExt
    split
    · next h =>
      refine Lattice.blocked (Lattice.square_sum x).summable (part_sum hy 0) he ?_
      intro i
      have hh := hf (2*i+0)
      rw [part_formula hr'] at hh
      have heq : j=2*i+0 ↔ j/2=i := by omega
      simpa only [Int.cast_zero, zero_add, sub_self, mul_zero, sub_zero, heq] using hh
    · rfl
  · exact fun y hy hf => reflected_exclude (by linarith) hr'' hg hy hf

end SynchronousBinary.Tsirelson.Band
