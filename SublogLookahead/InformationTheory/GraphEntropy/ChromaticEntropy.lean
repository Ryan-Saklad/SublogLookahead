module

public import SublogLookahead.InformationTheory.SourceCoding.ProductSelfInformation
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Chromatic entropy of a finite graph under a probability law

Defines the canonical vertex palette, pushforward color law, color entropy,
chromatic entropy, arbitrary-palette renaming, and partition entropy without
importing Huffman prefix coding. -/

namespace SublogLookahead.InformationTheory.GraphEntropy

open MeasureTheory

noncomputable section

variable {α : Type*} (G : SimpleGraph α)

variable [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Vertices themselves form a universal finite palette: a color class can be
named by any one of its representatives. -/
private instance coloringNonempty : Nonempty (G.Coloring α) := ⟨G.selfColoring⟩

private instance coloringFinite : Finite (G.Coloring α) :=
  Finite.of_injective (fun c : G.Coloring α => (c : α → α)) DFunLike.coe_injective

abbrev Palette (c : G.Coloring α) := Set.range (c : α → α)

private noncomputable instance paletteFintype (c : G.Coloring α) : Fintype (Palette G c) :=
  (Set.finite_range (c : α → α)).fintype

def colorLaw (P : Measure α) (c : G.Coloring α) : Measure (Palette G c) :=
  P.map (Set.rangeFactorization c)

private instance lawProb (P : Measure α) [IsProbabilityMeasure P] (c : G.Coloring α) :
    IsProbabilityMeasure (_root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw G P c) := by
  unfold _root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw; infer_instance

omit [Nonempty α] in
private theorem mean_law (P : Measure α) [IsProbabilityMeasure P] (c : G.Coloring α)
    (f : Palette G c → ℝ) :
    _root_.SublogLookahead.Foundations.Decision.mean (_root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw G P c) f =
      _root_.SublogLookahead.Foundations.Decision.mean P (fun a => f (Set.rangeFactorization c a)) := by
  rw [_root_.SublogLookahead.Foundations.Decision.mean_eq_integral, _root_.SublogLookahead.Foundations.Decision.mean_eq_integral,
    _root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw,
    integral_map (measurable_of_countable _).aemeasurable
      ((measurable_of_countable f).aestronglyMeasurable)]

def colorEntropy (P : Measure α) (c : G.Coloring α) :=
  _root_.SublogLookahead.InformationTheory.SourceCoding.bits (_root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw G P c)

def chromaticEntropy (P : Measure α) :=
  colorEntropy G P (Finite.exists_min (colorEntropy G P)).choose

omit [Nonempty α] [MeasurableSingletonClass α] in
theorem entropy_minimum (P : Measure α) :
    IsLeast (Set.range (colorEntropy G P)) (chromaticEntropy G P) :=
  ⟨⟨_, rfl⟩, fun _ ⟨_, h⟩ => h ▸ (Finite.exists_min _).choose_spec _⟩

/-- Rename an arbitrary proper coloring by a representative vertex of each
color class. This allows color alphabets of any cardinality or universe. -/
def rename {β : Type*} (c : G.Coloring β) : G.Coloring α :=
  SimpleGraph.Coloring.mk (fun a => Function.invFun c (c a)) fun {a b} edge e =>
    c.valid edge (by simpa only [Function.apply_invFun_apply] using congrArg c e)

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem rename_eq_iff {β : Type*} (c : G.Coloring β) (a b : α) :
    rename G c a = rename G c b ↔ c a = c b := by
  constructor
  · intro h
    change Function.invFun c (c a) = Function.invFun c (c b) at h
    simpa only [Function.apply_invFun_apply] using congrArg c h
  · exact congrArg (Function.invFun c)

/-- Entropy written in vertex coordinates, so even an external palette with
no measurable structure can be compared to the canonical palette. -/
def partitionEntropy {β : Type*} (P : Measure α) (c : G.Coloring β) : ℝ :=
  -_root_.SublogLookahead.Foundations.Decision.mean P fun a => Real.logb 2 (P.real {b | c b = c a})

omit [Nonempty α] in
theorem colorEntropy_eq_partitionEntropy (P : Measure α) [IsProbabilityMeasure P]
    (c : G.Coloring α) : colorEntropy G P c = partitionEntropy G P c := by
  change -_root_.SublogLookahead.Foundations.Decision.mean (_root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw G P c)
    (fun y => Real.logb 2 ((_root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw G P c).real {y})) = _
  rw [mean_law]
  apply congrArg Neg.neg
  apply congrArg (_root_.SublogLookahead.Foundations.Decision.mean P)
  funext a
  rw [_root_.SublogLookahead.InformationTheory.GraphEntropy.colorLaw,
    map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  apply congrArg (Real.logb 2)
  apply congrArg P.real
  ext b
  exact Subtype.ext_iff

omit [Nonempty α] in
/-- The partition entropy of a proper coloring with values in a finite palette with measurable
singletons is the bits of the image law of the coloring. -/
theorem partitionEntropy_eq_bits_map {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : Measure α) [IsProbabilityMeasure P] (c : G.Coloring β) :
    partitionEntropy G P c = _root_.SublogLookahead.InformationTheory.SourceCoding.bits
      (P.map (fun a => c a)) := by
  let f : α → β := c
  have hf : Measurable f := measurable_of_finite f
  have hprob : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have atom (a : α) : (P.map f).real {f a} = P.real {b | c b = c a} :=
    map_measureReal_apply hf (measurableSet_singleton _)
  change -_root_.SublogLookahead.Foundations.Decision.mean P
    (fun a => Real.logb 2 (P.real {b | c b = c a})) = _
  rw [_root_.SublogLookahead.InformationTheory.SourceCoding.bits_def]
  change _ = -_root_.SublogLookahead.Foundations.Decision.mean (P.map f)
    (fun b => Real.logb 2 ((P.map f).real {b}))
  rw [_root_.SublogLookahead.Foundations.Decision.mean_eq_integral,
    _root_.SublogLookahead.Foundations.Decision.mean_eq_integral,
    integral_map hf.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  simp_rw [atom]

/-- Minimizing over vertex labels also minimizes over arbitrary proper
colorings, since their partitions survive the renaming. -/
theorem chromaticEntropy_le_partition {β : Type*} (P : Measure α) [IsProbabilityMeasure P]
    (c : G.Coloring β) : chromaticEntropy G P ≤ partitionEntropy G P c := by
  have h := (entropy_minimum G P).2 (Set.mem_range_self (rename G c))
  simpa only [colorEntropy_eq_partitionEntropy, partitionEntropy, rename_eq_iff] using h

omit [Nonempty α] [MeasurableSingletonClass α] in
theorem chromaticEntropy_nonneg (P : Measure α) [IsProbabilityMeasure P] :
    0 ≤ chromaticEntropy G P := by
  unfold chromaticEntropy colorEntropy _root_.SublogLookahead.InformationTheory.SourceCoding.bits
  apply neg_nonneg.mpr
  exact Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
    (Real.logb_nonpos (by norm_num) measureReal_nonneg measureReal_le_one)

end
end SublogLookahead.InformationTheory.GraphEntropy
