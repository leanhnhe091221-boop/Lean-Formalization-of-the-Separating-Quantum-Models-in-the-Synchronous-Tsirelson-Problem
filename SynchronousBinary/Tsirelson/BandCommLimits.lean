import SynchronousBinary.Tsirelson.BandCommCentral

/-! The three ordinary commutator traces in §15.1. The order of the two
rank-one inputs is retained for subsequent polarization. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.CommWindow
open Matrix Response Filter Topology
open Rigid (Site)
open AppendixB (rankOne halfComm tracePair)
set_option maxHeartbeats 900000

def comm (z : Param) (n : ℕ) (X Y : Mat (2*n+1)) :=
  let JX := chainJ (DPhys n) X
  let JY := chainJ (DPhys n) Y
  z.p * trace (X * bracket JY (TPhys n)) - z.q * trace (X * bracket JY (RPhys n)) -
    z.h * trace (bracket JX (TPhys n) * bracket JY (RPhys n))

def centralTerm (u v : Seq) :=
  (1/2) * tracePair (rankOne u) (halfComm 1 v) -
  (5/4) * tracePair (rankOne u) (halfComm 0 v) -
  (5/8) * tracePair (halfComm 1 u) (halfComm 0 v)

theorem rawForm_eq (u v : Seq) :
    AppendixB.rawForm u v = (∑' z : Pair, AppendixB.pathTerm u v z.1 z.2) +
      (5/8) * (∑' i : ℤ, AppendixB.skewTerm u v i) + centralTerm u v := by
  unfold AppendixB.rawForm centralTerm
  ring

theorem comm_eq (z : Param) {n : ℕ} (x y : Site n → ℝ) (hl : 0 < z.lam) :
    comm z n (vecMulVec x x) (vecMulVec y y) / (2*z.lam) =
      (z.p/(bPhys n*z.lam) * single 1 x y - z.q/(bPhys n*z.lam) * single 0 x y -
       z.h/((bPhys n)^2*z.lam) * double x y) / 2 := by
  simp only [comm,single,double,proj,vel,skew,matchM,if_true,if_neg (by norm_num : (0:ℤ)≠1)]
  field_simp [(bPhys_pos n).ne']

variable {n k l : ℕ → ℕ} {x y : ∀ a, Site (n a) → ℝ} {u v : Seq}
    {Z : ℕ → Param} {η : ℕ → ℝ}

theorem comm_limit (hz : ParameterLimit (fun a => bPhys (n a)) η Z)
    {r s t : ℝ} (h1 : Tendsto (fun a => single 1 (x a) (y a)) atTop (𝓝 r))
    (h2 : Tendsto (fun a => single 0 (x a) (y a)) atTop (𝓝 s))
    (h3 : Tendsto (fun a => double (x a) (y a)) atTop (𝓝 t)) :
    Tendsto (fun a => comm (Z a) (n a) (vecMulVec (x a) (x a)) (vecMulVec (y a) (y a)) /
      (2*(Z a).lam)) atTop (𝓝 ((1/2*r - 5/4*s - 5/16*t)/2)) := by
  have h := (((hz.p.mul h1).sub (hz.q.mul h2)).sub (hz.h.mul h3)).div_const 2
  apply h.congr'
  filter_upwards [hz.exact_eq] with a ha
  exact (comm_eq _ _ _ ha.1).symm

theorem central (hn : Tendsto n atTop atTop) (hp : ∀ᶠ a in atTop, n a%2 = 0)
    (hz : ParameterLimit (fun a => bPhys (n a)) η Z)
    (hx : Localized x n u) (hy : Localized y n v) :
    Tendsto (fun a => comm (Z a) (n a) (vecMulVec (x a) (x a)) (vecMulVec (y a) (y a)) /
      (2*(Z a).lam)) atTop (𝓝 (centralTerm u v)) := by
  have h := comm_limit hz (single_limit hn hp hx hy (.inr rfl)) (single_limit hn hp hx hy (.inl rfl))
    (double_limit hn hp hx hy)
  convert h using 2
  unfold centralTerm
  ring

theorem separating (hz : ParameterLimit (fun a => bPhys (n a)) η Z)
    (hx : Localized x k u) (hy : Localized y l v)
    (hkl : Apart k l) :
    Tendsto (fun a => comm (Z a) (n a) (vecMulVec (x a) (x a)) (vecMulVec (y a) (y a)) /
      (2*(Z a).lam)) atTop (𝓝 0) := by
  simpa only [mul_zero,sub_zero,zero_div] using comm_limit hz
    (single_zero hx hy hkl (.inr rfl)) (single_zero hx hy hkl (.inl rfl))
    (double_zero hx hy hkl)
end SynchronousBinary.Tsirelson.Band.CommWindow
