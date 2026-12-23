import SynchronousBinary.Six.Geometry.SixActualWeights

/-! Error in the *actual* edge multiplier and diagonal potential after
normalizing by the common central reference. The perturbation in the bias is
quadratic. A larger fixed numerical constant keeps all estimates independent
of the spectrum multiplicities and model. -/
noncomputable section
namespace SynchronousBinary.Six.Path.Coefficient
open Real

def mass (x : ℝ) := (1-x^2)/x
def edge (x d : ℝ) := mass x*Real.sqrt (1-(d/x)^2)
lemma mass_eq {x : ℝ} (nx : x≠0) : mass x=x⁻¹-x := by dsimp [mass]; field_simp
lemma mass_range {x : ℝ} (lo : 1/20≤x) (hi : x≤1/2) : 1≤mass x ∧ mass x≤20 := by
  have xp : 0<x := (by norm_num : (0:ℝ)<1/20).trans_le lo; rw [mass_eq xp.ne']; have a : x⁻¹≤20 := (inv_le_comm₀ xp (by norm_num)).mpr (by norm_num at lo ⊢; exact lo)
  have b : 2≤x⁻¹ := (le_inv_comm₀ (by norm_num) xp).mpr (by norm_num at hi ⊢; exact hi)
  constructor <;> linarith only [a,b,hi,xp]

lemma mass_diff {x s : ℝ} (x0 : 1/20≤x) (s0 : 1/20≤s) : |mass x-mass s|≤401*|x-s| := by
  have xp : 0<x := (by norm_num : (0:ℝ)<1/20).trans_le x0; have sp : 0<s := (by norm_num : (0:ℝ)<1/20).trans_le s0
  have xl := (inv_le_comm₀ xp (by norm_num : 0<(20:ℝ))).mpr (show (20:ℝ)⁻¹≤x by norm_num; exact x0)
  have sl := (inv_le_comm₀ sp (by norm_num : 0<(20:ℝ))).mpr (show (20:ℝ)⁻¹≤s by norm_num; exact s0)
  have id : mass x-mass s=(s-x)*(1+x⁻¹*s⁻¹) := by rw [mass_eq xp.ne',mass_eq sp.ne']; field_simp; ring
  rw [id,abs_mul,abs_sub_comm s x,abs_of_nonneg (show 0≤1+x⁻¹*s⁻¹ by positivity)]
  have b := mul_le_mul xl sl (inv_nonneg.mpr sp.le) (by norm_num)
  calc _ ≤ |x-s| *401 := mul_le_mul_of_nonneg_left (by linarith only [b]) (abs_nonneg _)
       _ = _ := mul_comm ..

/-- The square-root distortion costs at most `8000*d²`. In particular no
spurious term linear in `d` enters the trace bound on a growing interval. -/
theorem normalized {x s d : ℝ} (x0 : 1/20≤x) (x1 : x≤1/2) (s0 : 1/20≤s) (s1 : s≤1/2) (d0 : 0≤d) (dx : d≤x) :
    |mass x/mass s-1|≤401*|x-s| ∧ |edge x d/mass s-1|≤401*|x-s|+8000*d^2 := by
  obtain ⟨m0,m1⟩ := mass_range x0 x1; obtain ⟨spos,sup⟩ := mass_range s0 s1; have sp : 0<mass s := zero_lt_one.trans_le spos
  have xp : 0<x := (by norm_num : (0:ℝ)<1/20).trans_le x0
  have div (z : ℝ) : |z/mass s-1|≤|z-mass s| := by rw [show z/mass s-1=(z-mass s)/mass s by field_simp,abs_div,abs_of_pos sp]; exact div_le_self (abs_nonneg _) spos
  refine ⟨(div _).trans (mass_diff x0 s0), (div _).trans ((abs_sub_le _ (mass x) _).trans ?_)⟩
  let t := d/x; let r := Real.sqrt (1-t^2)
  have tp : 0≤t := div_nonneg d0 xp.le; have t1 : t≤1 := (div_le_one xp).mpr dx
  have rp : 0≤r := Real.sqrt_nonneg _; have r1 : r≤1 := Real.sqrt_le_one.mpr (by linarith only [sq_nonneg t]); have sq : r^2=1-t^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ tp t1))
  have one : 1-r≤t^2 := by nlinarith only [sq,mul_nonneg rp (sub_nonneg.mpr r1)]
  have inv : x⁻¹≤20 := (inv_le_comm₀ xp (by norm_num)).mpr (by norm_num; exact x0)
  have small : t^2≤400*d^2 := by dsimp [t]; rw [div_eq_mul_inv,mul_pow]; have a := pow_le_pow_left₀ (inv_nonneg.mpr xp.le) inv 2; nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg d)]
  have e : |edge x d-mass x|≤8000*d^2 := by
    change |mass x*r-mass x|≤_; rw [show mass x*r-mass x= -(mass x*(1-r)) by ring,abs_neg,abs_mul,abs_of_nonneg (zero_le_one.trans m0),abs_of_nonneg (sub_nonneg.mpr r1)]
    linarith only [mul_le_mul m1 one (sub_nonneg.mpr r1) (by norm_num),small]
  linarith only [e,mass_diff x0 s0]
/-- Total real square root also covers `d>x`: in this case the edge is zero
and the quadratic upper bound on its loss is at least the whole unit. -/
theorem normalized_any {x s d : ℝ} (x0 : 1/20≤x) (x1 : x≤1/2) (s0 : 1/20≤s) (s1 : s≤1/2) (d0 : 0≤d) :
    |mass x/mass s-1|≤401*|x-s| ∧ |edge x d/mass s-1|≤401*|x-s|+8000*d^2 := by
  by_cases dx : d≤x; · exact normalized x0 x1 s0 s1 d0 dx
  have ge := lt_of_not_ge dx; have xp : 0<x := (by norm_num : (0:ℝ)<1/20).trans_le x0
  have gt : 1<d/x := (one_lt_div xp).mpr ge
  have ez : edge x d=0 := by rw [edge,Real.sqrt_eq_zero_of_nonpos (by nlinarith only [gt,sq_nonneg (d/x-1)]),mul_zero]
  refine ⟨(normalized x0 x1 s0 s1 (d:=0) le_rfl xp.le).1,?_⟩; rw [ez,zero_div,zero_sub,abs_neg,abs_one]
  have d2 := pow_le_pow_left₀ (by norm_num : 0≤(1/20:ℝ)) (x0.trans ge.le) 2
  linarith only [d2,abs_nonneg (x-s)]

end SynchronousBinary.Six.Path.Coefficient

namespace SynchronousBinary.Six.Word.Atlas
open Path.Coefficient
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)

/-- Choose `D=dSites` only from the site coordinates, independently of
which label projections are nonzero. The central trace error uses the
second, sharper bound when the interval grows. -/
theorem chart_weight_bounds {w : ℕ} (b : A.Bands w) {a : ℕ} (ak : a≤A.K) {M : ℝ} (root : A.Y i₀ j₀ i₀ j₀ a=M) (bounds : A.Bounds i₀ j₀ M) (sc : 9/2≤(W.α-1)*M)
    (small : levelError m w W.α≤1/2) {i : S} {j : T} {g : Fin 3} {n : ℕ} (inside : A.nearBand g w n) (nk : n≤A.K) {d : ℝ} (d0 : 0≤d) :
    let x := A.Y i₀ j₀ i j n/M; let s := A.Y i₀ j₀ i₀ j₀ (8*A.c)/M
    (|mass x/mass s-1|≤401*levelError m w W.α ∧ |edge x d/mass s-1|≤401*levelError m w W.α+8000*d^2) ∧
    ∀ δ : ℕ,n≤8*A.c+δ → 8*A.c≤n+δ → |mass x/mass s-1|≤802*δ*(W.α-1) ∧ |edge x d/mass s-1|≤802*δ*(W.α-1)+8000*d^2 := by
  obtain ⟨xl,xh,sl,sh,dist⟩ := A.levels_in_bands i₀ j₀ b ak root bounds sc small inside nk
  obtain ⟨p,q⟩ := normalized_any xl xh sl sh d0
  have mp := (bounds i₀ j₀ a ak).1; change 0<A.Y i₀ j₀ i₀ j₀ a at mp; rw [root] at mp
  have u := mul_le_mul_of_nonneg_left dist (by norm_num : 0≤(401:ℝ))
  dsimp only; refine ⟨⟨p.trans u,q.trans (add_le_add_left u _)⟩,?_⟩; intro δ ls rs
  have d' := A.central_scale i₀ j₀ mp sc bounds (i:=i) (j:=j) nk ls rs
  have v := (mul_le_mul_of_nonneg_left d' (by norm_num : 0≤(401:ℝ))).trans_eq (show 401*(2*(δ:ℝ)*(W.α-1))=802*δ*(W.α-1) by ring)
  exact ⟨p.trans v,q.trans (add_le_add_left v _)⟩

end SynchronousBinary.Six.Word.Atlas
