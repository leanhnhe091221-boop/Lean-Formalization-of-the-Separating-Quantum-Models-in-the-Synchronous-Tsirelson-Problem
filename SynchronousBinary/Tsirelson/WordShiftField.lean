import SynchronousBinary.Tsirelson.WordShiftScale

/-! Uniform Taylor estimate for the visible noncommutative field (9.1).
All constants below only use bounds on the scalar coefficients, the
base symmetries, the section velocity, and its quadratic remainder. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

structure Taylor (t C : ℝ) (x d y : A) : Prop where
  val : ‖x‖ ≤ C
  vel : ‖d‖ ≤ C
  rem : ‖y - x - t • d‖ ≤ C * t^2

namespace Taylor
variable {t M N : ℝ} {x d y u v z : A}

lemma add (h : Taylor t M x d y) (g : Taylor t N u v z) :
    Taylor t (M+N) (x+u) (d+v) (y+z) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.val g.val),
    (norm_add_le _ _).trans (add_le_add h.vel g.vel),?_⟩
  rw [show y+z-(x+u)-t • (d+v) = (y-x-t • d)+(z-u-t • v) by module,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.rem g.rem)

lemma sub (h : Taylor t M x d y) (g : Taylor t N u v z) :
    Taylor t (M+N) (x-u) (d-v) (y-z) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add h.val g.val),
    (norm_sub_le _ _).trans (add_le_add h.vel g.vel),?_⟩
  rw [show y-z-(x-u)-t • (d-v) = (y-x-t • d)-(z-u-t • v) by module,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h.rem g.rem)

lemma scale (h : Taylor t M x d y) {a : ℝ} (ha : |a| ≤ N) :
    Taylor t (N*M) (a • x) (a • d) (a • y) := by
  have hn : 0 ≤ N := (abs_nonneg _).trans ha
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha h.val (norm_nonneg _) hn
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha h.vel (norm_nonneg _) hn
  · rw [show a • y - a • x - t • (a • d) = a • (y-x-t • d) by module,
      norm_smul, Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul ha h.rem (norm_nonneg _) hn

lemma diff (h : Taylor t M x d y) (ht : 0 ≤ t) (hu : t ≤ 1) : ‖y-x‖ ≤ 2 * M * t := by
  have hn := (norm_nonneg _).trans h.val
  have hq : t^2 ≤ t := by nlinarith
  calc
    ‖y-x‖ = ‖y-x-t • d+t • d‖ := by rw [sub_add_cancel]
    _ ≤ M * t^2 + t * M := (norm_add_le _ _).trans (add_le_add h.rem (by
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left h.vel ht))
    _ ≤ 2 * M * t := by nlinarith [mul_le_mul_of_nonneg_left hq hn]

lemma mul (h : Taylor t M x d y) (g : Taylor t N u v z) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Taylor t (6*M*N) (x*u) (d*u + x*v) (y*z) := by
  have hm := (norm_nonneg _).trans h.val
  have hn := (norm_nonneg _).trans g.val
  have p := mul_nonneg hm hn
  have aux {a b : A} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ N) : ‖a*b‖ ≤ M*N :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hm)
  refine ⟨(aux h.val g.val).trans (by nlinarith), (norm_add_le _ _).trans
    ((add_le_add (aux h.vel g.val) (aux h.val g.vel)).trans (by nlinarith)),?_⟩
  have he : y*z-x*u-t • (d*u+x*v) =
      (y-x)*(z-u) + (y-x-t • d)*u + x*(z-u-t • v) := by
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (h.diff ht hu) (g.diff ht hu)
      (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans
        (mul_le_mul h.rem g.val (norm_nonneg _) (by positivity)))))
    ((norm_mul_le _ _).trans (mul_le_mul h.val g.rem (norm_nonneg _) hm))).trans ?_)
  exact le_of_eq (by ring)

end Taylor

def Parameters.sumPair (a : Parameters) (s : Fin 4 → A) :=
  a.w 0 • s 0 + a.w 1 • s 1

def Parameters.diffPair (a : Parameters) (s : Fin 4 → A) (i j : Fin 4) :=
  a.w i • s i - a.w j • s j

def Parameters.eval (a : Parameters) (s : Fin 4 → A) :=
  let p := a.sumPair s
  let h := a.diffPair s 0 1
  let g := a.diffPair s 2 3
  a.a₂ • (p*p) + a.a₁ • p + a.u • h + a.v • g + a.z • (h*g+g*h)

def Parameters.derivative (a : Parameters) (s d : Fin 4 → A) :=
  let p := a.sumPair s
  let h := a.diffPair s 0 1
  let g := a.diffPair s 2 3
  let dp := a.sumPair d
  let dh := a.diffPair d 0 1
  let dg := a.diffPair d 2 3
  a.a₂ • (dp*p+p*dp) + a.a₁ • dp + a.u • dh + a.v • dg +
    a.z • ((dh*g+h*dg)+(dg*h+g*dh))

structure Parameters.Bounded (a : Parameters) (M : ℝ) : Prop where
  w : ∀ i, |a.w i| ≤ M
  a₂ : |a.a₂| ≤ M
  a₁ : |a.a₁| ≤ M
  u : |a.u| ≤ M
  v : |a.v| ≤ M
  z : |a.z| ≤ M

def fieldCost (M : ℝ) :=
  let B := M*M + M*M
  let C := 6*B*B
  M*C + M*B + M*B + M*B + M*(C+C)

theorem field_taylor {a : Parameters} {M t : ℝ} (ha : a.Bounded M)
    (ht : 0 ≤ t) (hu : t ≤ 1) {s d S : Fin 4 → A}
    (h : ∀ i, Taylor t M (s i) (d i) (S i)) :
    Taylor t (fieldCost M) (a.eval s) (a.derivative s d) (a.eval S) := by
  have w (i) := (h i).scale (ha.w i)
  have p := (w 0).add (w 1)
  have h' := (w 0).sub (w 1)
  have g := (w 2).sub (w 3)
  exact (((((p.mul p ht hu).scale ha.a₂).add (p.scale ha.a₁)).add
    (h'.scale ha.u)).add (g.scale ha.v)).add
    (((h'.mul g ht hu).add (g.mul h' ht hu)).scale ha.z)

theorem Parameters.eval_sym (a : Parameters) (P : Fin 5 → A) :
    a.eval (fun i : Fin 4 => sym (P i.castSucc)) =
      field P a.w a.a₂ a.a₁ a.u a.v a.z := by
  simp only [eval,sumPair,diffPair,field,plus,minus,sq]

end SynchronousBinary.Tsirelson.Word.Shift

