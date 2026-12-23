import SynchronousBinary.Six.Clocks.SixClockBands

/-! Uniform coefficient estimates on the chart selected by six-question
equality. The comparison level is the common inter-word seam of the
*given* atlas, not a limit that might depend on a PVM. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas
open Real Finset
open scoped Real Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)
def levelError (m w : ℕ) (α : ℝ) := 9/(m:ℝ)^2+(32*(w:ℝ)+8)*11*(α-1)
def nearBand (g : Fin 3) (w n : ℕ) : Prop := 8*(A.center g-2*w)≤n ∧ n≤8*(A.center g+2*w)+8

theorem band_estimate {w : ℕ} (b : A.Bands w) {a : ℕ} (ak : a≤A.K) {M : ℝ} (root : A.Y i₀ j₀ i₀ j₀ a=M) (bounds : A.Bounds i₀ j₀ M)
    {i : S} {j : T} {g : Fin 3} {n : ℕ} (inside : A.nearBand g w n) (nk : n≤A.K) :
    |(W.α-1)*A.Y i₀ j₀ i j n-1|≤levelError m w W.α := by
  let h := m^120; let v := A.center g-2*w; let η := W.α-1
  have ep : 0<η := sub_pos.mpr W.gt_one; have mp := (bounds i₀ j₀ 0 (Nat.zero_le _)).1.trans_le (bounds i₀ j₀ 0 (Nat.zero_le _)).2
  have frame := A.band_frames b g
  have vh : v-h+h=v := by dsimp [v,h]; omega
  have ok : v-h+m^120≤A.k := by change v-h+h≤A.k; rw [vh]; dsimp [v]; omega
  have relaxed := A.relaxed_window i₀ j₀ (i:=i) (j:=j) (a:=v-h) ok (A.quiet_run b g i j)
  change |A.scaledRound i₀ j₀ i j (v-h+h)-1|≤_ at relaxed
  rw [vh] at relaxed; change |(W.gamma^8-1)*A.Y i₀ j₀ i j (8*v)-1|≤_ at relaxed; rw [W.gamma_spec.2.1] at relaxed
  obtain ⟨lo,hi⟩ := inside; change 8*v≤n at lo; change n≤8*(A.center g+2*w)+8 at hi
  have dv : 8*v≤A.K := lo.trans nk; have dn : n≤8*v+(32*w+8) := by dsimp [v]; omega
  have delta := A.drift i₀ j₀ (i:=i) (j:=j) bounds nk dv dn (show 8*v≤n+(32*w+8) by omega) ep.le
  have mx := A.maximum_scale i₀ j₀ ak root; have shrink := (W.step_rate A.hm).2
  have slope : (W.gamma-1)*M+1≤11 := by linarith only [mx,mul_le_mul_of_nonneg_right shrink mp.le]
  have eq : η*A.Y i₀ j₀ i j n-1=η*(A.Y i₀ j₀ i j n-A.Y i₀ j₀ i j (8*v))+(η*A.Y i₀ j₀ i j (8*v)-1) := by ring
  change |η*A.Y i₀ j₀ i j n-1|≤_; rw [eq]; calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add delta relaxed
    _ ≤ _ := by dsimp only [levelError,η]; push_cast; have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left slope ep.le) (show 0≤32*(w:ℝ)+8 by positivity); linarith only [e]

lemma seam_near {w : ℕ} (b : A.Bands w) : A.nearBand 1 w (8*A.c) ∧ 8*A.c≤A.K := by
  have ru := A.rightBound; have al := A.leftBound; have su := A.clear; have ss := b.span; have k : A.u+A.H≤A.k := A.period; have e : A.D=2*W.n := rfl
  change (8*(A.D-2*w)≤8*A.c ∧ 8*A.c≤8*(A.D+2*w)+8) ∧ 8*A.c≤8*A.k; omega

/-- Actual normalized levels are bounded away from zero and one, throughout
all three bands, with no hypothesis on the support of the model's labels. -/
theorem levels_in_bands {w : ℕ} (b : A.Bands w) {a : ℕ} (ak : a≤A.K) {M : ℝ} (root : A.Y i₀ j₀ i₀ j₀ a=M) (bounds : A.Bounds i₀ j₀ M) (scale : 9/2≤(W.α-1)*M)
    (small : levelError m w W.α≤1/2) {i : S} {j : T} {g : Fin 3} {n : ℕ} (inside : A.nearBand g w n) (nk : n≤A.K) :
    let x := A.Y i₀ j₀ i j n/M; let s := A.Y i₀ j₀ i₀ j₀ (8*A.c)/M
    1/20≤x ∧ x≤1/2 ∧ 1/20≤s ∧ s≤1/2 ∧ |x-s|≤levelError m w W.α := by
  let η := W.α-1; let v := A.Y i₀ j₀ i j n; let u := A.Y i₀ j₀ i₀ j₀ (8*A.c); let E := levelError m w W.α
  have ep : 0<η := sub_pos.mpr W.gt_one; have mp := (bounds i₀ j₀ 0 (Nat.zero_le _)).1.trans_le (bounds i₀ j₀ 0 (Nat.zero_le _)).2
  have lo : |η*v-1|≤E := A.band_estimate i₀ j₀ b ak root bounds inside nk
  have ls : |η*u-1|≤E := A.band_estimate i₀ j₀ b ak root bounds (A.seam_near b).1 (A.seam_near b).2
  have mx : η*M≤10 := A.maximum_scale i₀ j₀ ak root; change E≤1/2 at small; change 9/2≤η*M at scale
  have rng (t : ℝ) (h : |η*t-1|≤E) : 1/20≤t/M ∧ t/M≤1/2 := by
    obtain ⟨ll,rr⟩ := abs_le.mp h; constructor
    · rw [le_div_iff₀ mp]; apply le_of_mul_le_mul_left (a:=η) _ ep; linarith only [ll,small,mx]
    · rw [div_le_iff₀ mp]; apply le_of_mul_le_mul_left (a:=η) _ ep; linarith only [rr,small,scale]
  change 1/20≤v/M ∧ v/M≤1/2 ∧ 1/20≤u/M ∧ u/M≤1/2 ∧ |v/M-u/M|≤E
  obtain ⟨vl,vh⟩ := rng v lo; obtain ⟨ul,uh⟩ := rng u ls; refine ⟨vl,vh,ul,uh,?_⟩
  have diff := abs_sub_le (η*v) 1 (η*u); rw [abs_sub_comm 1 (η*u)] at diff
  rw [←sub_div,abs_div,abs_of_pos mp,div_le_iff₀ mp]; apply le_of_mul_le_mul_left (a:=η) _ ep
  have err0 : 0≤E := (abs_nonneg _).trans lo; have id : η*|v-u|=|η*v-η*u| := by rw [←mul_sub,abs_mul,abs_of_pos ep]
  rw [id]; linarith only [diff,lo,ls,mul_le_mul_of_nonneg_right scale err0,err0]

end SynchronousBinary.Six.Word.Atlas
