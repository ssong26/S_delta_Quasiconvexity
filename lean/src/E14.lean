import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic.Linarith
open Filter Topology Set MeasureTheory
noncomputable section
namespace Morrey

theorem localToGlobal (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (localAnti : ∀ z ∈ Icc a b, ∃ r > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      z-r < x → x ≤ y → y < z+r → f y ≤ f x) : f b ≤ f a := by
  let S := {x ∈ Icc a b | f x ≤ f a}
  have ha : a ∈ S := ⟨⟨le_rfl,hab⟩,le_rfl⟩
  have hb : b ∈ upperBounds S := fun x hx => hx.1.2
  let z := sSup S
  have hz : z ∈ Icc a b := ⟨le_csSup ⟨b,hb⟩ ha,csSup_le ⟨a,ha⟩ hb⟩
  obtain ⟨r,hr,h⟩ := localAnti z hz
  obtain ⟨x,hx,lt⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨a,ha⟩)
    (show z-r < sSup S by change z-r < z;linarith)
  have le : x ≤ z := le_csSup ⟨b,hb⟩ hx
  have fz := (h x hx.1 z hz lt le (by linarith)).trans hx.2
  rcases hz.2.eq_or_lt with eq|less
  · rwa [← eq]
  obtain ⟨y,hzy,hy⟩ := exists_between (lt_min less (show z < z+r by linarith))
  have hym : y ∈ Icc a b := ⟨hz.1.trans hzy.le,(lt_min_iff.mp hy).1.le⟩
  have m : y ∈ S := ⟨hym,(h z hz y hym (by linarith) hzy.le (lt_min_iff.mp hy).2).trans fz⟩
  exact False.elim (hzy.not_ge (le_csSup ⟨b,hb⟩ m))

def slopeB (f : ℝ → ℝ) (x : ℝ) :=
  ∀ r : ℝ, r < 0 → ∃ᶠ ε in 𝓝[>] (0:ℝ), r < (f (x-ε)-f x)/ε
def localA (f : ℝ → ℝ) (x : ℝ) :=
  ∃ r > 0, ∃ A : ℝ, ∃ δ > 0, ∀ y ∈ Icc (x-r) (x+r), ∀ ε : ℝ,
    0 < ε → ε < δ → x-r ≤ y-ε → f y - A*ε ≤ f (y-ε)


theorem derivLower {f : ℝ → ℝ} {x A : ℝ} (h : slopeB f x)
    (hd : DifferentiableAt ℝ (fun t => A*t-f t) x) :
    A ≤ deriv (fun t => A*t-f t) x := by
  let g := fun t => A*t-f t
  have neg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_ne_zero.mpr (ne_of_gt ht)
  have t := hd.hasDerivAt.tendsto_slope_zero.comp neg
  by_contra! bad
  obtain ⟨r,hr,hr'⟩ := exists_between bad
  obtain ⟨ε,he,hε,hlt⟩ := ((h (r-A) (by linarith)).and_eventually
    ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and (t.eventually (gt_mem_nhds hr)))).exists
  have pos : 0 < ε := hε
  change (-ε)⁻¹ * (g (x + -ε)-g x) < r at hlt
  unfold g at hlt
  rw [← sub_eq_add_neg,inv_neg,neg_mul,← div_eq_inv_mul,← neg_div,div_lt_iff₀ pos] at hlt
  rw [lt_div_iff₀ pos] at he
  linarith

theorem antiInterval {f : ℝ → ℝ} {a b A δ : ℝ} (hab : a ≤ b) (hd : 0 < δ)
    (ha : ∀ y ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ε < δ → a ≤ y-ε → f y-A*ε ≤ f (y-ε))
    (hb : ∀ᵐ x ∂volume, x ∈ Ioo a b → slopeB f x) : f b ≤ f a := by
  let g := fun x => A*x-f x
  have mono : MonotoneOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    rw [← neg_le_neg_iff]
    apply localToGlobal (fun t => -g t) hxy
    intro z _
    refine ⟨δ/2,by positivity,?_⟩
    rintro u ⟨xu,_⟩ v ⟨_,vy⟩ hu uv hv
    rcases uv.eq_or_lt with rfl|lt
    · exact le_rfl
    have e := ha v ⟨by linarith [hx.1],vy.trans hy.2⟩ (v-u) (by linarith) (by linarith) (by linarith [hx.1])
    rw [sub_sub_cancel] at e
    unfold g;linarith
  have h : (fun _ : ℝ => A) ≤ᵐ[volume.restrict (Icc a b)] deriv g := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hb,
      ae_restrict_of_ae mono.ae_differentiableWithinAt_of_mem] with x hx bx dx
    have n : uIcc a b ∈ 𝓝 x := by rw [uIcc_of_le hab];exact Icc_mem_nhds hx.1 hx.2
    exact derivLower (bx hx) ((dx (mem_of_mem_nhds n)).differentiableAt n)
  have i := intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const mono.intervalIntegrable_deriv h
  have j := mono.intervalIntegral_deriv_mem_uIcc
  have le : g a ≤ g b := mono left_mem_uIcc right_mem_uIcc hab
  rw [uIcc_of_le (sub_nonneg.mpr le)] at j
  rw [intervalIntegral.integral_const,smul_eq_mul] at i
  have k := i.trans j.2
  unfold g at k
  linarith

#print axioms localToGlobal
#print axioms derivLower
#print axioms antiInterval

def rightUpper (f : ℝ → ℝ) (x : ℝ) :=
  ∀ b > f x, ∀ᶠ y in 𝓝[>] x, f y < b
def leftLower (f : ℝ → ℝ) (x : ℝ) :=
  ∀ b < f x, ∀ᶠ y in 𝓝[<] x, b < f y
def regularAnti (f : ℝ → ℝ) (x : ℝ) :=
  ∃ r > 0, AntitoneOn f (Icc (x-r) (x+r))

theorem regularOfAB {f : ℝ → ℝ} {x : ℝ} (ha : localA f x)
    (hb : ∀ᵐ y ∂volume, 1 < y → slopeB f y) (hx : 1 < x) : regularAnti f x := by
  obtain ⟨r,hr,A,δ,hd,h⟩ := ha
  let s := min r (x-1)
  have hs := lt_min hr (sub_pos.mpr hx)
  have le : s ≤ r := min_le_left _ _
  have lb : s ≤ x-1 := min_le_right _ _
  refine ⟨s,hs,?_⟩
  rintro a ⟨ha,_⟩ b ⟨_,hb'⟩ ab
  apply antiInterval (A := A) ab hd
  · rintro y ⟨i,j⟩ ε e t u
    exact h _ ⟨by linarith,by linarith⟩ _ e t (by linarith)
  · filter_upwards [hb] with y hy hmem
    exact hy (by linarith [hmem.1])

theorem antiOff {f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (ha : rightUpper f a) (hb : leftLower f b)
    (h : ∀ x ∈ Ioo a b, regularAnti f x) : f b ≤ f a := by
  by_contra! lt
  obtain ⟨m,am,mb⟩ := exists_between lt
  obtain ⟨x,xm,ax,xb⟩ := ((ha m am).and ((show ∀ᶠ x : ℝ in 𝓝[>] a, a < x from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ab) : ∀ᶠ x in 𝓝[>] a, x < b))).exists
  obtain ⟨y,my,yb,xy⟩ := ((hb m mb).and ((show ∀ᶠ y : ℝ in 𝓝[<] b, y < b from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds xb) : ∀ᶠ y in 𝓝[<] b, x < y))).exists
  apply (my.trans' xm).not_ge
  apply localToGlobal f xy.le
  intro z hz
  obtain ⟨r,hr,hz'⟩ := h z ⟨ax.trans_le hz.1,hz.2.trans_lt yb⟩
  exact ⟨r,hr,fun u _ v _ hu uv hv => hz' ⟨hu.le,uv.trans hv.le⟩ ⟨hu.le.trans uv,hv.le⟩ uv⟩

theorem antiFinite (f : ℝ → ℝ) (E : Finset ℝ)
    (right : ∀ x > 1, rightUpper f x) (left : ∀ x > 1, leftLower f x)
    {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, x ∉ E → regularAnti f x) : f b ≤ f a := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty => exact antiOff hab (right a ha) (left b (ha.trans hab)) (fun x hx => h x hx (by simp))
  | @insert z E _ ih =>
    by_cases hz : z ∈ Ioo a b
    · have l := ih ha hz.1 (fun x hx he => h x ⟨hx.1,hx.2.trans hz.2⟩
        (((not_congr Finset.mem_insert).mpr ∘ not_or.mpr) ⟨hx.2.ne,he⟩))
      have r := ih (ha.trans hz.1) hz.2 (fun x hx he => h x ⟨hz.1.trans hx.1,hx.2⟩
        (((not_congr Finset.mem_insert).mpr ∘ not_or.mpr) ⟨hx.1.ne',he⟩))
      exact r.trans l
    · exact ih ha hab (fun x hx he => h x hx (((not_congr Finset.mem_insert).mpr ∘ not_or.mpr)
        ⟨fun e => hz (e ▸ hx),he⟩))
#print axioms regularOfAB
#print axioms antiOff
#print axioms antiFinite

theorem lemma7 (f : ℝ → ℝ) (E : Finset ℝ)
    (ha : ∀ x > 1, x ∉ E → localA f x)
    (hb : ∀ᵐ x ∂volume, 1 < x → slopeB f x)
    (hr : ∀ x > 1, x ∈ E → rightUpper f x)
    (hl : ∀ x > 1, x ∈ E → leftLower f x)
    (tail : ∀ᶠ x in atTop, 0 ≤ f x) :
    AntitoneOn f (Ioi 1) ∧ ∀ x > 1, 0 ≤ f x := by
  have reg (x : ℝ) (hx : 1 < x) (he : x ∉ E) := regularOfAB (ha x hx he) hb hx
  have r (x : ℝ) (hx : 1 < x) : rightUpper f x := by
    by_cases he : x ∈ E
    · exact hr x hx he
    obtain ⟨s,hs,h⟩ := reg x hx he
    intro b hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show x < x+s by linarith))] with y hy hy'
    have u : x < y := hy
    have v : y < x+s := hy'
    exact (h ⟨by linarith,by linarith⟩ ⟨by linarith,v.le⟩ u.le).trans_lt hb
  have l (x : ℝ) (hx : 1 < x) : leftLower f x := by
    by_cases he : x ∈ E
    · exact hl x hx he
    obtain ⟨s,hs,h⟩ := reg x hx he
    intro b hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show x-s < x by linarith))] with y hy hy'
    have u : y < x := hy
    have v : x-s < y := hy'
    exact hb.trans_le (h ⟨v.le,by linarith⟩ ⟨by linarith,by linarith⟩ u.le)
  have a : AntitoneOn f (Ioi 1) := by
    intro x hx y _ hxy
    rcases hxy.eq_or_lt with rfl|h
    · exact le_rfl
    exact antiFinite f E r l hx h (fun z hz => reg z (lt_trans hx hz.1))
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := (tail.and (eventually_ge_atTop x)).exists
  exact hy.trans (a hx (hx.trans_le hxy) hxy)
#print axioms lemma7
