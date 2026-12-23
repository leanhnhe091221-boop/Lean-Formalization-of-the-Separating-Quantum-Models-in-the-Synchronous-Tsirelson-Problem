import SynchronousBinary.Six.Analysis.SixEndpointPackets

/-! Comparison of the two endpoint phase unitaries with the single phase of
X+Y. The estimate is uniform on an operator-norm ball; the first-order terms
cancel without interchanging X and Y. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open scoped ComplexOrder CStarAlgebra
open Complex
variable {I J : Type} [Fintype I] [Fintype J] {A : Type*} [CStarAlgebra A]

def endPhase (F : Resolution I A) (x : I → ℝ) (h : ℝ) := diagonalField F (fun i => cis (h*x i))
def phase (H : A) (h : ℝ) := cfc (fun z : ℂ => cis (h*z.re)) H

def linPhase (h : ℝ) : ℂ := (h:ℂ)*Complex.I

private lemma cis_re (s : ℝ) : (cis s).re = Real.cos s := by simp [cis,Complex.exp_mul_I,Complex.cos_ofReal_re]
private lemma scalar_bound {s : ℝ} (hs : |s| ≤ 1) : ‖cis s - 1 - linPhase s‖ ≤ |s|^2 := by
  simpa only [cis,linPhase,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using
    Complex.norm_exp_sub_one_sub_id_le (x := linPhase s) (by simpa [linPhase,Real.norm_eq_abs] using hs)
private lemma field_ofReal (F : Resolution I A) (x : I → ℝ) :
    diagonalField F (fun i => (x i:ℂ)) = pvmField F x := by
  change (∑ i, (x i:ℂ) • F.proj i) = ∑ i, x i • F.proj i; simp only [Complex.coe_smul]

lemma pvmField_norm (F : Resolution I A) (x : I → ℝ) : ‖pvmField F x‖ ≤ arrayBound x := by
  rw [← field_ofReal]; apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg (arrayBound_nonneg _)).mpr ?_)
  intro i; simpa only [Complex.norm_real,Real.norm_eq_abs] using le_arrayBound x i

lemma endPhase_norm (F : Resolution I A) (x : I → ℝ) (h : ℝ) : ‖endPhase F x h‖ ≤ 1 := by
  apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
  intro i; exact (cis_norm _).le
lemma endPhase_sub_one (F : Resolution I A) (x : I → ℝ) (h : ℝ) : ‖endPhase F x h-1‖ ≤ |h| * arrayBound x := by
  unfold endPhase; rw [← (show diagonalField F 1 = (1:A) from map_one _),← map_sub]
  apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (arrayBound_nonneg _))).mpr ?_)
  intro i; apply (cis_near_one _).trans; rw [abs_mul]; gcongr; exact le_arrayBound x i
lemma endPhase_linear (F : Resolution I A) (x : I → ℝ) (h : ℝ) (hs : |h| * arrayBound x ≤ 1) :
    ‖endPhase F x h-1-linPhase h • pvmField F x‖ ≤ (|h| * arrayBound x)^2 := by
  unfold endPhase; rw [← (show diagonalField F 1 = (1:A) from map_one _),← field_ofReal,← map_smul,← map_sub,← map_sub]
  apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr ?_)
  intro i
  have v : |h*x i| ≤ |h| *arrayBound x := by rw [abs_mul]; gcongr; exact le_arrayBound x i
  change ‖cis (h*x i)-1-linPhase h * (x i:ℂ)‖ ≤ _
  rw [show linPhase h*(x i:ℂ)=linPhase (h*x i) by unfold linPhase; push_cast; ring]
  exact (scalar_bound (v.trans hs)).trans (pow_le_pow_left₀ (abs_nonneg _) v 2)

lemma phase_norm (H : A) (h : ℝ) : ‖phase H h‖ ≤ 1 :=
  norm_cfc_le zero_le_one (fun _ _ => (cis_norm _).le)

lemma phase_linear [Nontrivial A] (H : A) (hH : IsSelfAdjoint H) (h : ℝ) (hs : |h| * ‖H‖ ≤ 1) :
    ‖phase H h-1-linPhase h • H‖ ≤ (|h| * ‖H‖)^2 := by
  have idr : cfc (fun z : ℂ => (z.re : ℂ)) H = H := (cfc_real_eq_complex (fun t : ℝ => t) hH).symm.trans (cfc_id' ℝ H hH)
  have lin : cfc (fun z : ℂ => linPhase (h*z.re)) H = linPhase h • H := by
    rw [show (fun z : ℂ => linPhase (h*z.re)) = fun z : ℂ => linPhase h*(z.re:ℂ) by funext z; simp [linPhase]; ring,
      cfc_const_mul (linPhase h) (fun z : ℂ => (z.re:ℂ)), idr]
  have fc : Continuous (fun z : ℂ => cis (h*z.re)) := by unfold cis; fun_prop
  have fl : Continuous (fun z : ℂ => linPhase (h*z.re)) := by unfold linPhase; fun_prop
  have he : cfc (fun z : ℂ => cis (h*z.re)-1-linPhase (h*z.re)) H = phase H h-1-linPhase h • H := by
    rw [cfc_sub (fun z : ℂ => cis (h*z.re)-1) _ H ((fc.sub continuous_const).continuousOn) fl.continuousOn,
      cfc_sub (fun z : ℂ => cis (h*z.re)) (fun _ => 1) H fc.continuousOn continuous_const.continuousOn,
      cfc_const_one ℂ H hH.isStarNormal,lin]; rfl
  rw [← he]; apply norm_cfc_le (sq_nonneg _); intro z hz
  have v : |h*z.re| ≤ |h| * ‖H‖ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans (spectrum.norm_le_norm_of_mem hz)) (abs_nonneg _)
  exact (scalar_bound (v.trans hs)).trans (pow_le_pow_left₀ (abs_nonneg _) v 2)

lemma trace_phase_pow (τ : A →ₗ[ℝ] ℝ) (hs : ∀ a,τ (star a)=τ a) (H : A) (hH : IsSelfAdjoint H) (h : ℝ) (n : ℕ) :
    τ ((phase H h)^n) = τ (cfc (fun t : ℝ => Real.cos ((n:ℝ)*(h*t))) H) := by
  let g (z : ℂ) := cis ((n:ℝ)*(h*z.re))
  have cont : Continuous g := by unfold g cis; fun_prop
  have pow : (phase H h)^n = cfc g H := by
    rw [phase,← cfc_pow (fun z : ℂ => cis (h*z.re)) n H (by unfold cis; fun_prop) hH.isStarNormal]
    apply cfc_congr; intro z _; dsimp [g,cis]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have pos (z : ℂ) : g z + star (g z) = 2*(Real.cos ((n:ℝ)*(h*z.re)):ℂ) := by
    rw [Complex.star_def, Complex.add_conj]; dsimp only [g]; rw [cis_re]; push_cast; rfl
  have he : cfc g H+star (cfc g H) = (2:ℝ) • cfc (fun t : ℝ => Real.cos ((n:ℝ)*(h*t))) H := by
    rw [← cfc_star g H, ← cfc_add (a:=H) g (fun z => star (g z)) cont.continuousOn cont.star.continuousOn,
      cfc_real_eq_complex _ hH, ← Complex.coe_smul, Complex.ofReal_ofNat, ← cfc_const_mul (2:ℂ) (fun z : ℂ => (Real.cos ((n:ℝ)*(h*z.re)):ℂ)) H (by fun_prop)]
    apply cfc_congr; intro z _; exact pos z
  rw [pow]; have hh := congrArg τ he; simp only [map_add,hs,map_smul,smul_eq_mul] at hh; linarith

theorem product_phase_error [Nontrivial A] (F : Resolution I A) (E : Resolution J A) (x : I → ℝ) (y : J → ℝ)
    (h : ℝ) (small : |h| * lengthBound x y ≤ 1) :
    ‖endPhase F x h*endPhase E y h-phase (pvmField F x+pvmField E y) h‖ ≤ 4*(|h| * lengthBound x y)^2 := by
  let X := pvmField F x; let Y := pvmField E y
  let U := endPhase F x h; let V := endPhase E y h; let W := phase (X+Y) h
  let k := linPhase h
  let b := |h| * lengthBound x y
  have bx := arrayBound_nonneg x; have by' := arrayBound_nonneg y
  have u : |h| *arrayBound x ≤ b := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right by') (abs_nonneg _)
  have v : |h| *arrayBound y ≤ b := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left bx) (abs_nonneg _)
  have z : |h| *‖X+Y‖ ≤ b := mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (pvmField_norm F x) (pvmField_norm E y))) (abs_nonneg _)
  have dU := (endPhase_linear F x h (u.trans small)).trans (pow_le_pow_left₀ (by positivity) u 2)
  have dV := (endPhase_linear E y h (v.trans small)).trans (pow_le_pow_left₀ (by positivity) v 2)
  have dW := (phase_linear (X+Y) ((pvmField_selfAdjoint _ _).add (pvmField_selfAdjoint _ _)) h (z.trans small)).trans (pow_le_pow_left₀ (by positivity) z 2)
  have cross : ‖(k • X)*(V-1)‖ ≤ b^2 := by
    have nk : ‖k • X‖ ≤ b := by rw [norm_smul]; dsimp [k,linPhase]; simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (pvmField_norm F x) (abs_nonneg _)).trans u
    exact (norm_mul_le ..).trans (by rw [sq]; exact mul_le_mul nk ((endPhase_sub_one E y h).trans v) (norm_nonneg _) (le_trans (norm_nonneg _) nk))
  have id : U*V-W = (U-1-k • X)*V + (V-1-k • Y)+(k • X)*(V-1)-(W-1-k • (X+Y)) := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,smul_add]; abel
  change ‖U*V-W‖ ≤ _; rw [id]
  have first : ‖(U-1-k • X)*V‖ ≤ b^2 := (norm_mul_le ..).trans (by simpa only [mul_one] using mul_le_mul dU (endPhase_norm E y h) (norm_nonneg _) (sq_nonneg b))
  calc _ ≤ ((‖(U-1-k • X)*V‖+‖V-1-k • Y‖)+‖(k • X)*(V-1)‖)+‖W-1-k • (X+Y)‖ := (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl)
       _ ≤ _ := by change _ ≤ 4*b^2; linarith only [first,dV,cross,dW]

end SynchronousBinary.Six.ClockIntegral
