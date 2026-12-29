import SynchronousBinary.Tsirelson.SplitAssemblyMatch
import SynchronousBinary.Tsirelson.SplitAssemblyCorner
import SynchronousBinary.Tsirelson.SplitAtoms
import SynchronousBinary.Tsirelson.SplitError
import SynchronousBinary.Tsirelson.SplitPolarMQ
import SynchronousBinary.Tsirelson.SplitPauliEmbedding

/-! From aligned symmetries to alignment of the affine spectral clusters.
All variables stay in the original comparison quotient, with an auxiliary
two by two matrix factor for the Pauli coordinates. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter
open Weighted (MQ utrace Atoms)
open scoped Topology ComplexOrder
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

def FrameCorrection (M : Matrix ι ι ℝ) (s x y : ι → ℝ) : Prop :=
  ∀ R : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (T : ι → MQ d),
    (∀ i, IsSelfAdjoint (T i)) → (∀ i, T i * T i = 1) →
    (∀ i, utrace d hd (T i) = 0) →
    ∀ t : ℝ, 0 < t → score (utrace d hd) M (fun i => (s i:ℂ) • T i) ≤ R*t^2 →
    ∃ U V : MQ d, IsSelfAdjoint U ∧ IsSelfAdjoint V ∧ U*U=1 ∧ V*V=1 ∧ U*V = -(V*U) ∧
      ∀ i, gram (utrace d hd) (((x i:ℂ) • U + (y i:ℂ) • V) - T i) ≤ K*t^2

/-- Recover the two marginal variables in the common frame. -/
theorem match_vertex {d : ℕ → ℕ} {hd : ∀ k, 0 < d k}
    {U V T D Z : MQ d} {a b s t K : ℝ} (ht : 0 < t) (hn : a^2+b^2=1)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hu2 : U*U=1) (hv2 : V*V=1) (hanti : U*V = -(V*U))
    {φ : MQ d →⋆ₐ[ℂ] Half (MQ d)}
    (hφ : ∀ z, halfTrace (utrace d hd) (φ z) = utrace d hd z)
    (hf : φ ((a:ℂ) • U + (b:ℂ) • V) = carrier 1 a b)
    (hT : IsSelfAdjoint T) (hT2 : T*T=1) (hT0 : utrace d hd T = 0)
    (hD : IsSelfAdjoint D) (hc : D*T=T*D) (hz : Z = (s:ℂ) • T + (t:ℂ) • D)
    (hbound : gram (utrace d hd) (((a:ℂ) • U + (b:ℂ) • V) - T) ≤ K*t^2) :
    ∃ (p q : MQ d) (r : Half (MQ d)), IsSelfAdjoint p ∧ IsSelfAdjoint q ∧
      gram (halfTrace (utrace d hd)) r ≤ K ∧
      (1+(t:ℂ) • r)*star (1+(t:ℂ) • r) = 1 ∧
      φ Z = (1+(t:ℂ) • r) * (carrier s a b + (t:ℂ) • rotated a b p q) * star (1+(t:ℂ) • r) ∧
      ∀ k : ℕ, utrace d hd (p^k) = utrace d hd ((1+T)*D^k) ∧
        utrace d hd (q^k) = utrace d hd ((1-T)*D^k) := by
  have htr : ∀ z w, utrace d hd (z*w) = utrace d hd (w*z) :=
    matrixUltratrace_mul_comm d hd (hyperfilter ℕ)
  obtain ⟨hN,hN2,hN0⟩ := pauli_direction hu hv hu2 hv2 hanti hn hφ hf
  obtain ⟨u,h₁,h₂,h₃,hb⟩ := polar_match_symm_mq_sharp d hd _ T hN hT hN2 hT2
    (hN0.trans hT0.symm)
  obtain ⟨r,hr,he,hunit⟩ := scaled_unitary hφ h₂ ht (hb.trans hbound)
  obtain ⟨D',hD',hc',hz',hl⟩ := transport_to_carrier htr hφ hf h₁ h₂ h₃ hD hc hz
  obtain ⟨p,q,hp,hq,heq,hpq⟩ := extract_rotated (utrace d hd) htr hn D' hD' hc'
  refine ⟨p,q,r,hp,hq,hr,hunit,?_,?_⟩
  · rw [he,← heq,hz']
  intro k
  exact ⟨(hpq k).1.trans (hl k).1,(hpq k).2.trans (hl k).2⟩

theorem Frame.atomic_alignment (h : Frame M s x y)
    (hcorrect : FrameCorrection M s x y) : AtomicAlignment M s x y := by
  intro A _ _ _ τ hu ht P R
  obtain ⟨L,hL,hm⟩ := bounded_moments τ hu (fun i => (P i).eval)
  obtain ⟨H,hH,hc⟩ := hcorrect (2*R + 2*(∑ i, ∑ j, |M i j|)*L^2)
  obtain ⟨K,hK,hprod⟩ := split_products_bound L H ‖s‖ hL hH
  refine ⟨K,hK,?_⟩
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  filter_upwards [eventually_all.mpr (fun i => split_atoms_pos (s i) (h.scales i)
    τ hu ht (P (.inl i)) (P (.inr i))), self_mem_nhdsWithin,hsmall] with t hall ht' ht1
  have ht0 : 0 < t := ht'
  intro d hd Z hZ hl hz
  choose T D hT hT2 hT0 hD hcomm he hlaw using fun i =>
    hall i d hd (Z i) (hZ i) (hl i)
  have hg (i) : gram (utrace d hd) (D i) ≤ L^2 :=
    decoded_gram (hD i) (hlaw i) (hm (.inl i) 2) (hm (.inr i) 2)
  have hs := remove_perturbation (T:=fun i => (s i:ℂ) • T i)
    hd h.positive ht0 hZ hD he hg hz
  obtain ⟨U,V,hU,hV,hU2,hV2,hanti,hb⟩ := hc d hd T hT hT2 hT0 t ht0 hs
  obtain ⟨φ,hφ,hφU,hφV⟩ := pauli_embedding (utrace d hd)
    (matrixUltratrace_mul_comm d hd (hyperfilter ℕ)) U V hU hV hU2 hV2 hanti
  choose p q r hp hq hr hunit hw hpq using fun i => match_vertex ht0 (h.unit i)
    hU hV hU2 hV2 hanti hφ (map_carrier φ hφU hφV (x i) (y i))
    (hT i) (hT2 i) (hT0 i) (hD i) (hcomm i) (he i) (hb i)
  let Y := Sum.elim p q
  have hY : ∀ i, IsSelfAdjoint (Y i) := by
    rintro (i|i)
    · exact hp i
    · exact hq i
  have hlY : ∀ i k, (utrace d hd (Y i ^ k)).re = (τ ((P i).eval ^ k)).re := by
    rintro (i|i) k
    · exact (congrArg Complex.re (hpq i k).1).trans (hlaw i k).1
    · exact (congrArg Complex.re (hpq i k).2).trans (hlaw i k).2
  have hbY (i) (k : ℕ) : (utrace d hd (Y i ^ (k+k))).re ≤ L^(k+k) :=
    (hlY i _).trans_le (hm i _)
  refine ⟨d,hd,Y,φ ∘ Z,r,hY,hlY,fun i => (hZ i).map φ,score_map hφ M Z,?_⟩
  intro i
  refine ⟨hunit i,hw i,?_⟩
  intro j w hw'
  have hsi : |s i| ≤ ‖s‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm s i
  exact hprod d hd (p i) (q i) (Y j) (r i) (s i) (x i) (y i) t w hsi
    (h.unit i) ht0 ht1 hw' (hp i) (hq i) (hY j) (hbY (.inl i)) (hbY (.inr i)) (hbY j) (hr i)

theorem Frame.transfer_of_correction [DecidableEq ι] (h : Frame M s x y)
    (hc : FrameCorrection M s x y) (hm : QuadraticTransfer M) :
    QuadraticTransfer (S M s x y) :=
  h.transfer_of_atomic_alignment (h.atomic_alignment hc) hm

end SynchronousBinary.Tsirelson.Split
