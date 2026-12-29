import JTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Set Metric MeasureTheory Real Filter Topology
noncomputable section
namespace Morrey

def spoke (x : ℝ) := pair (cos x) (sin x)
theorem spokeUnit (x : ℝ) : ‖spoke x‖ = 1 := by
  have h := nsq (spoke x)
  change ‖spoke x‖^2 = cos x ^ 2 + sin x ^ 2 at h
  rw [cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (spoke x),show ‖spoke x‖^2 = 1 from h]
theorem spokeAngle {p : Plane} (h : ‖p‖ = 1) (θ : ℝ) :
    ∃ a ∈ Ico (0:ℝ) (2*π), p = spoke (θ+a) := by
  let z : ℂ := ⟨p 0,p 1⟩
  have n : ‖z‖ = 1 := by
    have l := Complex.sq_norm z
    have k := nsq p
    rw [h] at k
    rw [Complex.normSq_apply] at l
    change ‖z‖^2 = p 0*p 0+p 1*p 1 at l
    nlinarith [norm_nonneg z]
  let i := ⌊(z.arg-θ)/(2*π)⌋
  have d : 0 < 2*π := by positivity
  have l := (le_div_iff₀ d).mp (Int.floor_le ((z.arg-θ)/(2*π)))
  have b := (div_lt_iff₀ d).mp (Int.lt_floor_add_one ((z.arg-θ)/(2*π)))
  refine ⟨z.arg-θ-i*(2*π),⟨by unfold i;linarith,by unfold i;linarith⟩,?_⟩
  rw [show θ+(z.arg-θ-i*(2*π)) = z.arg-i*(2*π) by ring]
  have x := Complex.norm_mul_cos_arg z
  have y := Complex.norm_mul_sin_arg z
  rw [n,one_mul] at x y
  ext j
  fin_cases j <;> simp [spoke,pair,Real.cos_sub_int_mul_two_pi,Real.sin_sub_int_mul_two_pi,x,y,z]
theorem spokeDist (a b : ℝ) : dist (spoke a) (spoke b)^2 = 2-2*cos (a-b) := by
  rw [dist_eq_norm,nsq]
  simp [spoke,pair,cos_sub]
  linear_combination cos_sq_add_sin_sq a + cos_sq_add_sin_sq b
theorem spokeRot (x θ : ℝ) : rotatedRay (spoke x) θ = spoke (θ+x) := by
  ext j
  fin_cases j <;> simp [rotatedRay,spoke,pair,cos_add,sin_add]
theorem meshSize {D r : ℝ} (hd : 0 < D) (hr : 0 < r) :
    ∃ (N : ℕ) (h : ℝ), 0 < h ∧ h < r ∧ (N:ℝ)*h = D := by
  obtain ⟨N,l⟩ := exists_nat_gt (D/r)
  have n := (div_pos hd hr).trans l
  exact ⟨N,D/N,div_pos hd n,(div_lt_iff₀ n).mpr (by linarith [(div_lt_iff₀ hr).mp l]),
    mul_div_cancel₀ _ n.ne'⟩
def band {N : ℕ} (h : ℝ) (i : Fin N) := Icc ((i.val:ℝ)*h) ((i.val+1:ℝ)*h)
theorem bandCover {N : ℕ} {h x D : ℝ} (hh : 0 < h) (size : (N:ℝ)*h = D)
    (m : x ∈ Ico 0 D) : ∃ i : Fin N, x ∈ band h i := by
  have h₁ := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg m.1 hh.le))
  have h₂ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
  have l : (⌊x/h⌋₊ : ℝ) < N := lt_of_mul_lt_mul_right (h₁.trans_lt (m.2.trans_eq size.symm)) hh.le
  exact ⟨⟨_,by exact_mod_cast l⟩,h₁,h₂.le⟩
theorem bandOverlap {N : ℕ} {h x : ℝ} (hh : 0 < h) {i j : Fin N} (ne : i ≠ j)
    (a : x ∈ band h i) (b : x ∈ band h j) : ∃ k : Fin N, x = (k.val:ℝ)*h := by
  have l {i j : Fin N} (lt : i < j) (a : x ∈ band h i) (b : x ∈ band h j) :
      x = (j.val:ℝ)*h :=
    le_antisymm (a.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show i.val+1 ≤ j.val from lt)) hh.le)) b.1
  rcases lt_or_gt_of_ne ne with k|k
  · exact ⟨j,l k a b⟩
  · exact ⟨i,l k b a⟩
#print axioms spokeUnit
#print axioms spokeAngle
#print axioms spokeDist
#print axioms spokeRot
#print axioms meshSize
#print axioms bandCover
#print axioms bandOverlap



def chordR (h : ℝ) := dist (spoke (h/2)) (spoke 0)
def arcCenter {N : ℕ} (θ h : ℝ) (i : Fin N) := spoke (θ + (i.val:ℝ)*h + h/2)
theorem chordSmall {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (h : ℝ), 0 < h ∧ h < π ∧ (N:ℝ)*h = 2*π ∧ chordR h < r := by
  have f : Continuous chordR := by unfold chordR spoke pair;fun_prop
  obtain ⟨δ,hd,s⟩ := Metric.continuousAt_iff.mp (f.continuousAt (x := 0)) r hr
  obtain ⟨N,h,a,b,c⟩ := meshSize (D := 2*π) (by positivity) (lt_min pi_pos hd)
  have l := s (x := h) (by simpa [Real.dist_eq,abs_of_pos a] using (lt_min_iff.mp b).2)
  have z : chordR 0 = 0 := by simp [chordR]
  rw [z,Real.dist_eq,sub_zero] at l
  exact ⟨N,h,a,(lt_min_iff.mp b).1,c,(le_abs_self _).trans_lt l⟩

theorem arcTest {N : ℕ} {h a θ : ℝ} (i : Fin N) :
    spoke (θ+a) ∈ closedBall (arcCenter θ h i) (chordR h) ↔
      cos (h/2) ≤ cos |a-(i.val:ℝ)*h-h/2| := by
  rw [mem_closedBall,arcCenter,chordR,← sq_le_sq₀ dist_nonneg dist_nonneg,spokeDist,spokeDist,
    sub_zero,show θ+a-(θ+(i.val:ℝ)*h+h/2) = a-(i.val:ℝ)*h-h/2 by ring]
  have k (x : ℝ) : cos |x| = cos x := by rcases le_total 0 x with m|m <;>
    first | rw [abs_of_nonneg m] | rw [abs_of_nonpos m,cos_neg]
  rw [k]
  constructor <;> intro m <;> linarith

theorem arcCover {N : ℕ} {h : ℝ} (hh : 0 < h) (hp : h < π) (size : (N:ℝ)*h = 2*π)
    (θ : ℝ) {p : Plane} (m : ‖p‖ = 1) :
    ∃ i : Fin N, p ∈ closedBall (arcCenter θ h i) (chordR h) := by
  obtain ⟨a,l,rfl⟩ := spokeAngle m θ
  obtain ⟨i,x,y⟩ := bandCover hh size l
  refine ⟨i,(arcTest i).mpr (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_)⟩
  rw [abs_le];constructor <;> linarith

theorem arcOverlap {N : ℕ} {h : ℝ} (hh : 0 < h) (size : (N:ℝ)*h = 2*π)
    (θ : ℝ) {p : Plane} (m : ‖p‖ = 1) {i j : Fin N} (ne : i ≠ j)
    (a : p ∈ closedBall (arcCenter θ h i) (chordR h))
    (b : p ∈ closedBall (arcCenter θ h j) (chordR h)) :
    ∃ k : Fin N, p = rotatedRay (spoke ((k.val:ℝ)*h)) θ := by
  obtain ⟨x,l,rfl⟩ := spokeAngle m θ
  by_cases z : x = 0
  · exact ⟨⟨0,by omega⟩,by simp [spokeRot,z]⟩
  have u (k : Fin N) (e : spoke (θ+x) ∈ closedBall (arcCenter θ h k) (chordR h)) : x ∈ band h k := by
    let y := |x-(k.val:ℝ)*h-h/2|
    have c : cos (h/2) ≤ cos y := (arcTest k).mp e
    have f : (k.val+1:ℝ)*h ≤ 2*π := size ▸ mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show k.val+1 ≤ N from k.isLt)) hh.le
    have r : y < 2*π-h/2 := by
      apply abs_lt.mpr
      constructor <;> linarith [lt_of_le_of_ne l.1 (Ne.symm z),l.2,show 0 ≤ (k.val:ℝ)*h by positivity]
    have d : y ≤ h/2 := by
      by_contra! g
      rcases le_total y π with o|o
      · exact (cos_lt_cos_of_nonneg_of_le_pi (by positivity) o g).not_ge c
      · rw [← cos_two_pi_sub y] at c
        exact (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)).not_ge c
    obtain ⟨a,b⟩ := abs_le.mp d
    constructor <;> linarith
  obtain ⟨k,rfl⟩ := bandOverlap hh ne (u i a) (u j b)
  exact ⟨k,(spokeRot _ _).symm⟩
#print axioms chordSmall
#print axioms arcTest
#print axioms arcCover
#print axioms arcOverlap



def squareSet {N : ℕ} (θ h : ℝ) (k : Fin 2 → Fin N) :=
  cell ∩ ⋂ j, {p : Plane | p j + 1 - θ ∈ band h (k j)}
def squarePatch {N : ℕ} (θ h : ℝ) (k : Fin 2 → Fin N) : TopologicalSpace.Compacts Plane :=
  ⟨squareSet θ h k,compactCell.inter_right (isClosed_iInter fun j =>
    isClosed_Icc.preimage (show Continuous (fun p : Plane => p j + 1 - θ) by fun_prop))⟩
theorem squareCover {N : ℕ} {h θ : ℝ} (hh : 0 < h) (size : (N:ℝ)*h = 2)
    (t : θ ∈ Ioo (0:ℝ) 1) {p : Plane} (m : p ∈ cell) :
    ∃ k : Fin 2 → Fin N, p ∈ squareSet θ h k := by
  have g (j : Fin 2) : p j + 1 - θ ∈ Ico (0:ℝ) 2 := by
    constructor <;> linarith [(m j).1,(m j).2,t.1,t.2]
  choose k s using fun j => bandCover hh size (g j)
  exact ⟨k,m,mem_iInter.mpr s⟩
theorem squareSmall {N : ℕ} {h θ : ℝ} {k : Fin 2 → Fin N} {p q : Plane}
    (hh : 0 < h) (a : p ∈ squareSet θ h k) (b : q ∈ squareSet θ h k) :
    dist p q ≤ 2*h := by
  have g (j : Fin 2) : ((p-q) j)^2 ≤ h^2 := by
    obtain ⟨l,r⟩ : p j+1-θ ∈ band h (k j) := mem_iInter.mp a.2 j
    obtain ⟨s,t⟩ : q j+1-θ ∈ band h (k j) := mem_iInter.mp b.2 j
    rw [PiLp.sub_apply]
    exact sq_le_sq' (by linarith) (by linarith)
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by positivity),nsq]
  nlinarith [g 0,g 1]
theorem squareOverlap {N : ℕ} {h θ : ℝ} {k l : Fin 2 → Fin N} {p : Plane}
    (hh : 0 < h) (ne : k ≠ l) (a : p ∈ squareSet θ h k) (b : p ∈ squareSet θ h l) :
    ∃ j : Fin 2, ∃ i : Fin N, p j = (i.val:ℝ)*h-1+θ := by
  obtain ⟨j,g⟩ := Function.ne_iff.mp ne
  obtain ⟨i,d⟩ := bandOverlap (x := p j+1-θ) hh g (mem_iInter.mp a.2 j) (mem_iInter.mp b.2 j)
  exact ⟨j,i,by linarith⟩
#print axioms squareCover
#print axioms squareSmall
#print axioms squareOverlap



set_option maxHeartbeats 1800000 in
theorem groupedPatches {u : Plane → Plane} {K : Set Plane} {c β δ : ℝ}
    (hu : Continuous u) (hk : IsClosed K) (hc : 0 < c) (hb : 0 < β) (hd : 0 < δ) :
    ∃ (n : ℕ) (J : Fin n → Patch),
      (∀ i, ∀ x ∈ ((J i).2 : Set Plane), ∀ y ∈ ((J i).2 : Set Plane), dist x y ≤ δ) ∧
      (∀ x ∈ cell, ∀ d : Plane, ‖d‖ = 1 → ∃ i, x ∈ ((J i).2 : Set Plane) ∧
        d ∈ closedBall ((J i).1.1 : Plane) (min (J i).1.2 (β/(4*c)))) ∧
      ∀ᵐ z ∂lineBase u K c, ∀ i, z ∈ eligible u K c β (J i) → z ∈ charge u K c β J i := by
  obtain ⟨N,h,hh,ph,size,small⟩ := chordSmall (show 0 < β/(4*c) by positivity)
  obtain ⟨M,s,hs,ds,sz⟩ := meshSize (D := 2) (by norm_num) (half_pos hd)
  let V := fun i : Fin N => spoke ((i.val:ℝ)*h)
  let E := fun i : Fin M => (i.val:ℝ)*s-1
  obtain ⟨θ,t,nv,ne⟩ := generalPosition (c := c) hu hk V (fun _ => spokeUnit _) E zero_lt_one
  let f := (Fintype.equivFin (Fin N × (Fin 2 → Fin M))).symm
  let J : Fin (Fintype.card (Fin N × (Fin 2 → Fin M))) → Patch := fun i =>
    ((⟨arcCenter θ h (f i).1,mem_sphere_zero_iff_norm.mpr (spokeUnit _)⟩,chordR h),
      squarePatch θ s (f i).2)
  refine ⟨_,J,?_,?_,chargeAE J _ _ ?_ nv ne⟩
  · intro i x a y b
    exact (squareSmall (θ := θ) (k := (f i).2) hs a b).trans (by linarith)
  · intro x m d u
    obtain ⟨i,a⟩ := arcCover hh ph size θ u
    obtain ⟨k,b⟩ := squareCover hs sz t m
    obtain ⟨j,w⟩ := f.surjective (i,k)
    refine ⟨j,?_⟩
    change x ∈ squareSet θ s (f j).2 ∧ d ∈ closedBall (arcCenter θ h (f j).1) (min (chordR h) _)
    rw [w,min_eq_left small.le]
    exact ⟨b,a⟩
  · intro i j ij p τ norm a b d g
    change τ ∈ closedBall (arcCenter θ h (f i).1) (min (chordR h) (β/(4*c))) at d
    change τ ∈ closedBall (arcCenter θ h (f j).1) (min (chordR h) (β/(4*c))) at g
    rw [min_eq_left small.le] at d g
    by_cases l : (f i).1 = (f j).1
    · have k : (f i).2 ≠ (f j).2 := fun e => ij (f.injective (Prod.ext l e))
      exact Or.inr (squareOverlap (θ := θ) hs k a b)
    · exact Or.inl (arcOverlap hh size θ norm l d g)
#print axioms groupedPatches


variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

theorem farD (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) (per : AffPer A v)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (patch : Fin n → Patch),
        (∀ i, ∀ x ∈ ((patch i).2 : Set Plane), ∀ y ∈ ((patch i).2 : Set Plane), dist x y ≤ δ) ∧
        (∀ x ∈ cell, ∀ d : Plane, ‖d‖ = 1 → ∃ i, x ∈ ((patch i).2 : Set Plane) ∧
          d ∈ Metric.closedBall ((patch i).1.1 : Plane) (min (patch i).1.2 (β/(4*c)))) ∧
        ∀ i,
      let j := patch i
      let I := liveCharge u K c β patch i
      let p := fun z => (tilePair u K c z).1
      ∃ d : EndIndex → ℝ, Measurable d ∧
        (liveMeasure u K c β j).restrict (blockPoints u v c K)ᶜ ≤
          Measure.map p (((lineBase u K c).restrict I).withDensity (fun z => ENNReal.ofReal (d z))) ∧
        ∀ᵐ z ∂(lineBase u K c).restrict I, 0 ≤ d z ∧
          ∃ F : Mat, ∃ U y J J' : ℝ,
            Gc c F = Gc c (jacobian u (p z)) ∧
            tangentCost c F = sliceD u c j.1 (p z) (tilePair u K c z).2 * U * (y+c) ∧
            U*d z = J ∧ y*J = J' ∧ edgeM u v K c z = c*J+J' ∧ 0 ≤ edgeM u v K c z := by
  obtain ⟨r,hr,g⟩ := farTransferPatch hs ha hp hc hk hb hv eq per
  obtain ⟨n,J,small,cover,once⟩ :=
    groupedPatches hs.continuous hk.1 (one_pos.trans hc) hb (lt_min hd hr)
  refine ⟨n,J,fun i x a y b => (small i x a y b).trans (min_le_left _ _),cover,?_⟩
  intro i
  exact g J i (fun x a y b => (small i x a y b).trans (min_le_right _ _))
    (once.mono fun _ h => h i)
#print axioms farD


