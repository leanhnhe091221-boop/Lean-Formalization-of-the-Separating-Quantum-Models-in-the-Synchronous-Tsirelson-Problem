import SynchronousBinary.Tsirelson.DistancesModel
import SynchronousBinary.Tsirelson.Distances
import SynchronousBinary.Tsirelson.BandPick

/-! Translate the spectral selection in half-integer order back to
the physical sites. Odd displacements from a distant center reflect
the macroscopic speed and escape both limiting windows. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology
open AppendixB (zig)
set_option maxHeartbeats 1000000

namespace Recurrence
variable {L t r : ℝ} {k : ℕ → ℕ} {p : ℕ} {x : VecSeq} {u : ℤ → ℝ}

def center (k : ℕ → ℕ) (a : ℕ) := zig ((k a:ℤ)-2*a)

def localPerm (p : ℕ) : ℤ ≃ ℤ := if p = 0 then Equiv.neg ℤ else Equiv.refl ℤ

theorem localPerm_mod (p : ℕ) (i : ℤ) : localPerm p i % 2 = i%2 := by
  unfold localPerm
  split <;> simp

theorem center_speed (ht : 3/5 < t) (ht' : t < 17/20)
    (hk : Tendsto (fun a => (k a:ℝ)/(dim a:ℝ)) atTop (𝓝 t))
    (hp : ∀ᶠ a in atTop, k a % 2 = p) :
    ∃ r : ℝ, Speed (center k) r ∧ 1/10 < |r| ∧ |r| < 7/20 := by
  have hc : Tendsto (fun a : ℕ => ((2*a:ℕ):ℝ)/(dim a:ℝ)) atTop (𝓝 (1/2)) :=
    Distances.central_density
  have hs : Speed (fun a => (k a:ℤ)-2*a) (t-1/2) := by
    simpa only [Speed, Int.cast_sub,Int.cast_mul,Int.cast_ofNat, Int.cast_natCast,
      sub_div, Nat.cast_mul,Nat.cast_ofNat] using hk.sub hc
  have ha : |t-1/2| = t-1/2 := abs_of_pos (by linarith)
  by_cases he : p = 0
  · refine ⟨-(t-1/2),?_,by rw [abs_neg,ha]; linarith,by rw [abs_neg,ha]; linarith⟩
    apply (show Tendsto _ _ _ from hs.neg).congr'
    filter_upwards [hp] with a h
    rw [center,zig,if_pos (by omega)]
  · refine ⟨t-1/2,?_,by linarith,by linarith⟩
    unfold Speed at *
    apply hs.congr'
    filter_upwards [hp] with a h
    rw [center,zig,if_neg (by omega)]

theorem shifted_read (x : VecSeq) (k : ℕ → ℕ) (a : ℕ) (i : ℤ) :
    shifted (x a) (k a) i = read (x a) (zig ((k a:ℤ)-2*a+i)) := by
  rw [read,zig_inv]
  unfold shifted
  simp only [show ((2*a:ℕ):ℤ)+((k a:ℤ)-2*a+i) = k a+i by omega]

theorem reflected_index (hp : ∀ᶠ a in atTop, k a%2 = p) (i : ℤ) :
    ∀ᶠ a in atTop, zig ((k a:ℤ)-2*a+i) =
      if i%2=0 then center k a + localPerm p i else -(center k a + localPerm p i) := by
  filter_upwards [hp] with a ha
  unfold center zig localPerm
  split_ifs <;> simp only [Equiv.neg_apply, Equiv.refl_apply] <;> omega

theorem localize_far (hl : 0 < L) (hp : ∀ᶠ a in atTop, k a % 2 = p)
    (hr : r ≠ 0) (hs : Speed (center k) r)
    (hx : ∀ a, ∑ i, (x a i)^2 = 1)
    (hw : WindowLimit atTop x (center k) u)
    (ht : Tight atTop x (center k) (partner L (center k)))
    (hu : HasSum (fun i => u i ^ 2) 1) (ho : ∀ i, i%2=1 → u i = 0) :
    Localized x k (fun i => u (localPerm p i)) := by
  refine ⟨hx,?_,(localPerm p).hasSum_iff.mpr hu⟩
  intro i
  by_cases he : i%2 = 0
  · apply (hw (localPerm p i)).congr'
    filter_upwards [reflected_index hp i] with a ha
    rw [shifted_read,ha,if_pos he]
  · rw [ho _ (by rw [localPerm_mod]; omega)]
    have hh := ht.decay le_rfl hs (hs.other hl) (hs.translated (localPerm p i)).neg
      (by intro h; apply hr; linarith) (by linarith [one_div_pos.mpr hl])
    apply hh.congr'
    filter_upwards [reflected_index hp i] with a ha
    rw [shifted_read,ha,if_neg he]

end Recurrence
open Recurrence

theorem selection_of_pick (hs : Pick) : Selection := by
  intro L hl v e hv he
  have hl' : 0 < L := by linarith
  have ha : 0 < 1/L := by positivity
  have hb : 1/L < 1/20 := by rw [div_lt_iff₀ hl']; linarith
  constructor
  · intro ω u hu
    have hf : Focus L (fun _ => 0) 0 :=
      ⟨hl', by simp [Speed], by norm_num, by linarith,fun _ _ => rfl⟩
    obtain ⟨i,x,hi,hx,hw,_,hE⟩ := hs hv he hf
      (by rw [sub_zero,abs_of_pos ha]; linarith) (by linarith) (central_target hl hu)
    refine ⟨i,x,hi,⟨hx,?_,hu.unit⟩,?_⟩
    · intro j
      simpa only [zero_add, read,zig_inv] using hw (zig j)
    · simpa [level,profile] using hE.add_const ω
  · intro k t ht ht' hk hp
    obtain ⟨p,hp⟩ := hp
    obtain ⟨r,hg,hr,hr'⟩ := center_speed ht ht' hk hp
    obtain ⟨h₀,h₁,h₂⟩ := far_parameters hl hr
    have hf : Focus L (center k) r := by
      refine ⟨hl',hg,by linarith,?_,fun h => (h₀ h).elim⟩
      unfold gradient at h₂
      intro h
      have hh : 2*r*L=1 := by
        have ht : 2*r = 1/L := by linarith
        rw [ht,div_mul_cancel₀ _ hl'.ne']
      exact h₂ (by linarith)
    have hbd : |1/L-r| < 1/2 := by
      rw [abs_lt]
      obtain ⟨h,h'⟩ := abs_lt.mp hr'
      constructor <;> linarith
    obtain ⟨u,hu,ho⟩ := distant_target hl hr
    obtain ⟨i,x,hi,hx,hw,hT,_⟩ := hs hv he hf hbd h₁ hu
    exact ⟨i,x,fun i => u (localPerm p i),hi,localize_far hl' hp h₀ hg hx hw hT hu.unit ho,
      fun j hj => ho _ (by rwa [localPerm_mod])⟩

end SynchronousBinary.Tsirelson.Band
