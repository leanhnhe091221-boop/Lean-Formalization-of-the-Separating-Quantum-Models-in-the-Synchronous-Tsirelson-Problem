import SynchronousBinary.Tsirelson.BandCommPhysical

/-! Central translates of the physical edge matrices and divided differences.
The central site is even. T starts on odd sites and R on even sites. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.CommWindow
open Matrix Filter Topology
open Rigid (Site)
open AppendixB (rankOne halfComm skewJ tracePair mate zig)
set_option maxHeartbeats 1200000

theorem central_level {n : ℕ} (hn : n%2=0) (i : ℤ) :
    level n (n+i) = zig i := by
  unfold level zig
  split_ifs <;> omega

theorem central_jump {n : ℕ} (hn : n%2=0) (b i : ℤ) : jump n b i = mate b i := by
  unfold jump mate
  split_ifs <;> omega

theorem central_jet {n : ℕ} (hn : n%2=0) (x : Seq) (i j : ℤ) :
    jet n n x i j = skewJ x i j := by
  simp only [jet,gap,central_level hn,skewJ,rankOne,div_eq_mul_inv]

theorem central_weight {r : ℕ} (hr : r%2=0) (b i : ℤ)
    (hi : 0 ≤ (r:ℤ)+i ∧ (r:ℤ)+i < 2*r+1) :
    shifted (weight r b) r i = Real.sqrt (4 -
      (if b = 1 then bPhys r * (1/2+(zig i:ℝ)) else
        bPhys r - bPhys r * (1/2+(zig i:ℝ)))^2) := by
  rw [shifted,dif_pos (by omega),weight,node_formula]
  simp only [Int.toNat_of_nonneg hi.1,central_level hr]

variable {n k l : ℕ → ℕ} {x y : ∀ a, Site (n a) → ℝ} {u v : Seq}

theorem b_limit (hn : Tendsto n atTop atTop) : Tendsto (fun a => bPhys (n a)) atTop (𝓝 0) := by
  have hd : Tendsto (fun a => 2*n a+1) atTop atTop :=
    tendsto_atTop_mono (fun a => by omega : ∀ a, n a ≤ 2*n a+1) hn
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)

theorem weight_limit (hn : Tendsto n atTop atTop) (hp : ∀ᶠ a in atTop, n a % 2 = 0)
    (b i : ℤ) :
    Tendsto (fun a => shifted (weight (n a) b) (n a) i) atTop (𝓝 2) := by
  have hb := b_limit hn
  have he := hb.mul_const (1/2 + (zig i:ℝ))
  have hw : Tendsto (fun a => if b = 1 then bPhys (n a)*(1/2 + (zig i:ℝ)) else
       bPhys (n a) - bPhys (n a)*(1/2 + (zig i:ℝ))) atTop (𝓝 0) := by
    by_cases h : b=1
    · simpa [h] using he
    · simpa [h] using hb.sub he
  have ht := (tendsto_const_nhds (x := (4:ℝ)) |>.sub (hw.pow 2)).sqrt
  norm_num at ht
  apply ht.congr'
  filter_upwards [hp,hn.eventually (eventually_ge_atTop i.natAbs)] with a ha hi
  simpa using (central_weight ha b i (by omega)).symm

theorem rank_limit (hx : Localized x k u) (i j : ℤ) :
    Tendsto (fun a => rankOne (shifted (x a) (k a)) i j) atTop (𝓝 (rankOne u i j)) :=
  (hx.lim i).mul (hx.lim j)

def twist (b : ℤ) (u : Seq) (i j : ℤ) := 2 * halfComm b u i j

theorem turn_limit (hn : Tendsto n atTop atTop) (hp : ∀ᶠ a in atTop, n a % 2 = 0)
    (hx : Localized x n u) (b i j : ℤ) :
    Tendsto (fun a => turn (n a) (n a) b (shifted (x a) (n a)) i j) atTop (𝓝 (twist b u i j)) := by
  have hs (p q : ℤ) :
      Tendsto (fun a => skewJ (shifted (x a) (n a)) p q) atTop (𝓝 (skewJ u p q)) :=
    (rank_limit hx p q).div_const _
  have ht := ((hs i (mate b j)).mul (weight_limit hn hp b j)).sub
    ((weight_limit hn hp b i).mul (hs (mate b i) j))
  rw [twist,halfComm,mul_sub,mul_comm 2 (skewJ _ i _)]
  apply ht.congr'
  filter_upwards [hp] with a ha
  simp only [turn,central_jump ha,central_jet ha]

def single {r : ℕ} (b : ℤ) (x y : Site r → ℝ) := bPhys r * trace (proj x * vel b y)
def double {r : ℕ} (x y : Site r → ℝ) := (bPhys r)^2 * trace (vel 1 x * vel 0 y)

theorem single_sum {r : ℕ} {b : ℤ} (hb : b=0 ∨ b=1) (x y : Site r → ℝ) (k : ℕ) :
    HasSum (pairing (rankOne (shifted x k)) (turn r k b (shifted y k))) (single b x y) := by
  simpa only [single,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] using
    paired_trace (rank_zero x k) (rank_aligned x k) (turn_aligned y k hb)

theorem double_sum {r : ℕ} (x y : Site r → ℝ) (k : ℕ) :
    HasSum (pairing (turn r k 1 (shifted x k)) (turn r k 0 (shifted y k))) (double x y) := by
  simpa only [double,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    sq,mul_assoc] using paired_trace (turn_zero x k 1)
      (turn_aligned x k (.inr rfl)) (turn_aligned y k (.inl rfl))

theorem single_limit (hn : Tendsto n atTop atTop) (hp : ∀ᶠ a in atTop, n a % 2 = 0)
    (hx : Localized x n u) (hy : Localized y n v)
    {b : ℤ} (hb : b=0 ∨ b=1) :
    Tendsto (fun a => single b (x a) (y a)) atTop
      (𝓝 (2 * tracePair (rankOne u) (halfComm b v))) := by
  have ht := matching_limit
    (fun a => shifted_square (x a) (hx.unit a) (n a))
    (fun a => shifted_square (y a) (hy.unit a) (n a))
    hx.norm hy.norm hx.lim hy.lim
    (fun a => rank_control _) (fun a => turn_control (n a) (n a) b _)
    (rank_limit hx) (turn_limit hn hp hy b)
    (fun a => single_sum hb (x a) (y a) (n a))
  have h : tracePair (rankOne u) (twist b v) = 2 * tracePair (rankOne u) (halfComm b v) := by
    unfold tracePair twist
    rw [←tsum_mul_left]
    apply tsum_congr
    intro p;ring
  rw [h] at ht
  exact ht

theorem double_limit (hn : Tendsto n atTop atTop) (hp : ∀ᶠ a in atTop, n a % 2 = 0)
    (hx : Localized x n u) (hy : Localized y n v) :
    Tendsto (fun a => double (x a) (y a)) atTop
      (𝓝 (4 * tracePair (halfComm 1 u) (halfComm 0 v))) := by
  have ht := matching_limit
    (fun a => shifted_square (x a) (hx.unit a) (n a))
    (fun a => shifted_square (y a) (hy.unit a) (n a))
    hx.norm hy.norm hx.lim hy.lim
    (fun a => turn_control (n a) (n a) 1 _) (fun a => turn_control (n a) (n a) 0 _)
    (turn_limit hn hp hx 1) (turn_limit hn hp hy 0)
    (fun a => double_sum (x a) (y a) (n a))
  have h : tracePair (twist 1 u) (twist 0 v) = 4 * tracePair (halfComm 1 u) (halfComm 0 v) := by
    unfold tracePair twist
    rw [←tsum_mul_left]
    apply tsum_congr
    intro p;ring
  rw [h] at ht
  exact ht

theorem single_zero (hx : Localized x k u) (hy : Localized y l v)
    (hkl : Apart k l)
    {b : ℤ} (hb : b=0 ∨ b=1) :
    Tendsto (fun a => single b (x a) (y a)) atTop (𝓝 0) :=
  separating_limit (fun a => shifted_square (x a) (hx.unit a) (k a))
    (fun a => shifted_square (y a) (hy.unit a) (k a))
    hx.norm hx.lim (shifted_vanish hy hkl)
    (fun _ => rank_control _) (fun a => turn_control (n a) (k a) b _)
    (fun a => single_sum hb (x a) (y a) (k a))

theorem double_zero (hx : Localized x k u) (hy : Localized y l v)
    (hkl : Apart k l) :
    Tendsto (fun a => double (x a) (y a)) atTop (𝓝 0) :=
  separating_limit (fun a => shifted_square (x a) (hx.unit a) (k a))
    (fun a => shifted_square (y a) (hy.unit a) (k a))
    hx.norm hx.lim (shifted_vanish hy hkl)
    (fun a => turn_control (n a) (k a) 1 _) (fun a => turn_control (n a) (k a) 0 _)
    (fun a => double_sum (x a) (y a) (k a))

end SynchronousBinary.Tsirelson.Band.CommWindow
