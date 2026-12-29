import E11
import E14
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.MetricSpace.Closeds
open Filter Topology MeasureTheory Set TopologicalSpace
noncomputable section
namespace Morrey
abbrev Tor := Plane ⧸ lattice
def proj : Plane → Tor := fun x => x

instance latClosed : IsClosed (lattice : Set Plane) := by
  have e : (lattice : Set Plane) = ⋂ i : Fin 2, {x : Plane | x i ∈ Set.range ((↑) : ℤ → ℝ)} := by
    ext x
    rw [mem_iInter]
    constructor
    · rintro ⟨n,rfl⟩ i; exact ⟨n i,rfl⟩
    · intro h
      choose n hn using h
      exact ⟨n,PiLp.ext hn⟩
  rw [e]
  exact isClosed_iInter fun i => Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    (show Continuous fun x : Plane => x i by fun_prop)
theorem projC : Continuous proj := QuotientAddGroup.continuous_mk
theorem projO : IsOpenMap proj := QuotientAddGroup.isOpenMap_coe
theorem projShift (x : Plane) (n : Z) : proj (x + shift n) = proj x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [add_sub_cancel_left]
  exact ⟨n,rfl⟩
theorem repCell (x : Plane) : ∃ n : Z, x + shift n ∈ cell := by
  refine ⟨fun i => -⌊x i⌋,fun i => ?_⟩
  change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Set.Icc (0:ℝ) 1
  rw [Int.cast_neg,← sub_eq_add_neg]
  exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
instance torCompact : CompactSpace Tor := by
  have e : proj '' cell = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨x,rfl⟩ := (show Function.Surjective proj from QuotientAddGroup.mk_surjective) t
    obtain ⟨n,h⟩ := repCell x
    exact ⟨_,h,projShift x n⟩
  exact ⟨e ▸ compactCell.image projC⟩
def allowed (u : Plane → Plane) (c : ℝ) (K : Set Plane) :=
  IsClosed K ∧ PerSet K ∧ LipschitzOnWith c.toNNReal u K
def torSet (K : Set Plane) (hk : IsClosed K) : Compacts Tor :=
  ⟨proj '' (cell ∩ K), (compactCell.inter_right hk).image projC⟩
theorem torMem {K : Set Plane} (hc : IsClosed K) (hp : PerSet K) (x : Plane) :
    proj x ∈ torSet K hc ↔ x ∈ K := by
  constructor
  · rintro ⟨y,⟨_,h⟩,e⟩
    obtain ⟨n,hn⟩ := (show x-y ∈ Set.range shift from QuotientAddGroup.eq_iff_sub_mem.mp e.symm)
    simpa [hn] using hp y h n
  · intro h
    obtain ⟨n,hn⟩ := repCell x
    exact ⟨_,⟨hn,hp x h n⟩,projShift x n⟩

set_option maxHeartbeats 1500000 in
theorem compactAllowed {u : Plane → Plane} (hu : Continuous u) {c : ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 c)) (K : ℕ → Set Plane) (hk : ∀ n, allowed u (b n) (K n)) :
    ∃ S, allowed u c S ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ x ∉ S, ∀ᶠ n in atTop, x ∉ K (σ n) := by
  let T := fun n => torSet (K n) (hk n).1
  obtain ⟨L,_,σ,hσ,ht⟩ := isCompact_univ.tendsto_subseq
    (x := T) (fun n => mem_univ _)
  let S := proj ⁻¹' (L : Set Tor)
  have hits (x : Plane) (hx : x ∈ S) (V : Set Plane) (hv : V ∈ 𝓝 x) :
      ∀ᶠ n in atTop, ∃ y ∈ K (σ n), y ∈ V := by
    obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp hv
    have nh := (Compacts.isOpen_inter_nonempty_of_isOpen (projO W op)).mem_nhds
      (show ((L : Set Tor) ∩ proj '' W).Nonempty from ⟨_,hx,x,mem,rfl⟩)
    filter_upwards [ht nh] with n hn
    obtain ⟨_,h,y,hy,rfl⟩ := hn
    exact ⟨y,(torMem (hk _).1 (hk _).2.1 y).mp h,sub hy⟩
  refine ⟨S,⟨L.isCompact.isClosed.preimage projC,?_,?_⟩,σ,hσ,?_⟩
  · intro x hx n
    exact (mem_preimage.mpr (by rw [projShift];exact hx))
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    by_contra! bad
    let D := fun z : ℝ × Plane × Plane =>
      (z.1.toNNReal : ℝ)*dist z.2.1 z.2.2 - dist (u z.2.1) (u z.2.2)
    have cd : Continuous D := by unfold D;fun_prop
    have h : {z | D z < 0} ∈ 𝓝 (c,x,y) := (isOpen_lt cd continuous_const).mem_nhds (show D (c,x,y) < 0 from sub_neg.mpr bad)
    rw [nhds_prod_eq,nhds_prod_eq] at h
    obtain ⟨U,hU,V,hV,s⟩ := mem_prod_iff.mp h
    obtain ⟨V₁,h₁,V₂,h₂,s'⟩ := mem_prod_iff.mp hV
    obtain ⟨n,hc,⟨a,ha,ha'⟩,d,hd,hd'⟩ :=
      (((hb.comp hσ.tendsto_atTop).eventually (show ∀ᶠ z in 𝓝 c, z ∈ U from hU)).and
        ((hits x hx V₁ h₁).and (hits y hy V₂ h₂))).exists
    have lt : D (b (σ n),a,d) < 0 := s ⟨hc,s' ⟨ha',hd'⟩⟩
    exact (not_lt.mpr ((hk (σ n)).2.2.dist_le_mul _ ha _ hd)) (sub_neg.mp lt)
  · intro x hx
    have nh := (Compacts.isOpen_subsets_of_isOpen (isClosed_singleton (x := proj x)).isOpen_compl).mem_nhds
      (show (L : Set Tor) ⊆ {proj x}ᶜ from fun y hy e => hx (show proj x ∈ (L : Set Tor) from (show y = proj x from e) ▸ hy))
    filter_upwards [ht nh] with n h
    intro mem
    exact h ((torMem (hk _).1 (hk _).2.1 x).mpr mem) rfl
#print axioms projC
#print axioms projO
#print axioms projShift
#print axioms repCell
#print axioms torMem
#print axioms compactAllowed


