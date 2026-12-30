import Linglib.Core.Data.RoseTree.Basic
import Linglib.Syntax.Tree.Basic
import Linglib.Syntax.Projection.Tree
import Linglib.Core.Order.GornAddress
import Linglib.Core.Data.RoseTree.Get
import Linglib.Core.Data.RoseTree.ReplaceAt
import Linglib.Core.Data.RoseTree.Positions

#check @RoseTree
#check @RoseTree.value
#check @RoseTree.children
#check @RoseTree.value_node
#check @RoseTree.children_node
#check @RoseTree.leaf
#check @RoseTree.decEq
#check @RoseTree.decEqList
#check @RoseTree.rec'
#check @RoseTree.fold
#check @RoseTree.foldList
#check @RoseTree.foldList_eq
#check @RoseTree.fold_node
#check @RoseTree.fold_hom
#check @RoseTree.fold_node_eq_self
#check @RoseTree.map
#check @RoseTree.map_node
#check @RoseTree.map_id
#check @RoseTree.map_map
#check @RoseTree.value_map
#check @RoseTree.map_injective
#check @RoseTree.numNodes
#check @RoseTree.numNodes_node
#check @RoseTree.numNodes_pos
#check @RoseTree.values
#check @RoseTree.values_node
#check @RoseTree.subtrees
#check @RoseTree.subtreesList
#check @RoseTree.subtreesList_eq
#check @RoseTree.subtrees_node
#check @RoseTree.head?_subtrees
#check @RoseTree.subtrees_injective
#check @RoseTree.length_subtrees
#check @RoseTree.map_value_subtrees
#check @RoseTree.length_values
#check @RoseTree.localTrees
#check @RoseTree.localTrees_node
#check @RoseTree.length_localTrees
#check @RoseTree.map_fst_localTrees
#check @RoseTree.sum_map_values
#check @RoseTree.leafList
#check @RoseTree.leafList_leaf
#check @RoseTree.leafList_node_of_ne_nil
#check @RoseTree.leafList_node_cons
#check @RoseTree.filterMap_leafList_node_of_ne_nil
#check @RoseTree.filterMap_leafList_node_of_eq_none
#check @RoseTree.leafList_ne_nil
#check @RoseTree.numLeaves
#check @RoseTree.length_leafList
#check @RoseTree.numLeaves_leaf
#check @RoseTree.numLeaves_pos
#check @RoseTree.numLeaves_node_of_ne_nil
#check @RoseTree.numLeaves_node
#check @RoseTree.height
#check @RoseTree.height_node
#check @RoseTree.height_pos
#check @RoseTree.height_lt_of_mem
#check @RoseTree.arity
#check @RoseTree.arity_node
#check @RoseTree.arity_map
#check @RoseTree.map_leaf
#check @RoseTree.numNodes_map
#check @RoseTree.height_map
#check @RoseTree.children_map
#check @RoseTree.subtrees_map
#check @RoseTree.localTrees_map
#check @RoseTree.leafList_map
#check @RoseTree.numLeaves_map
#check @PhraseStructure.Tree.PhraseKind
#check @PhraseStructure.Tree.Label
#check @PhraseStructure.Tree.Label.cat
#check @PhraseStructure.Tree.Label.terminal?
#check @PhraseStructure.Tree.Label.mapWord
#check @PhraseStructure.Tree.Label.cat_mapWord
#check @PhraseStructure.Tree.Label.mapWord_id
#check @PhraseStructure.Tree.Label.mapWord_mapWord
#check @PhraseStructure.Tree.Label.Licenses
#check @PhraseStructure.Tree.Label.IsPhrase
#check @PhraseStructure.Tree.Label.IsSegment
#check @PhraseStructure.Tree.Label.licenses_mapWord
#check @PhraseStructure.Tree
#check @PhraseStructure.Tree.terminal
#check @PhraseStructure.Tree.phrase
#check @PhraseStructure.Tree.node
#check @PhraseStructure.Tree.adjoin
#check @PhraseStructure.Tree.trace
#check @PhraseStructure.Tree.bind
#check @PhraseStructure.Tree.leaf
#check @PhraseStructure.Tree.bin
#check @PhraseStructure.Tree.tr
#check @PhraseStructure.Tree.binder
#check @PhraseStructure.Tree.cat
#check @PhraseStructure.Tree.cat_terminal
#check @PhraseStructure.Tree.cat_phrase
#check @PhraseStructure.Tree.cat_trace
#check @PhraseStructure.Tree.cat_bind
#check @PhraseStructure.Tree.IsWellFormed
#check @PhraseStructure.Tree.rec'
#check @PhraseStructure.Tree.map
#check @PhraseStructure.Tree.map_rose
#check @PhraseStructure.Tree.value_map
#check @PhraseStructure.Tree.map_terminal
#check @PhraseStructure.Tree.map_phrase
#check @PhraseStructure.Tree.map_trace
#check @PhraseStructure.Tree.map_bind
#check @PhraseStructure.Tree.map_eq_terminal_iff
#check @PhraseStructure.Tree.map_eq_phrase_iff
#check @PhraseStructure.Tree.map_eq_trace_iff
#check @PhraseStructure.Tree.map_eq_bind_iff
#check @PhraseStructure.Tree.map_id
#check @PhraseStructure.Tree.map_map
#check @PhraseStructure.Tree.cat_map
#check @PhraseStructure.Tree.terminals
#check @PhraseStructure.Tree.yield
#check @PhraseStructure.Tree.terminals_terminal
#check @PhraseStructure.Tree.terminals_phrase
#check @PhraseStructure.Tree.terminals_trace
#check @PhraseStructure.Tree.terminals_bind
#check @PhraseStructure.Tree.yield_terminal
#check @PhraseStructure.Tree.yield_phrase
#check @PhraseStructure.Tree.yield_trace
#check @PhraseStructure.Tree.yield_bind
#check @PhraseStructure.Tree.cats
#check @PhraseStructure.Tree.cats_rose
#check @PhraseStructure.Tree.mem_cats_rose
#check @PhraseStructure.Tree.cats_terminal
#check @PhraseStructure.Tree.cats_phrase
#check @PhraseStructure.Tree.cats_trace
#check @PhraseStructure.Tree.cats_bind
#check @PhraseStructure.Tree.subtrees_bind
#check @PhraseStructure.Tree.freeIndices
#check @PhraseStructure.Tree.freeIndices_terminal
#check @PhraseStructure.Tree.freeIndices_phrase
#check @PhraseStructure.Tree.freeIndices_trace
#check @PhraseStructure.Tree.freeIndices_bind
#check @PhraseStructure.Tree.mem_freeIndices_phrase
#check @PhraseStructure.Tree.Closed
#check @PhraseStructure.Tree.leafSubst
#check @PhraseStructure.Tree.leafSubst_terminal
#check @PhraseStructure.Tree.leafSubst_phrase
#check @PhraseStructure.Tree.leafSubst_trace
#check @PhraseStructure.Tree.leafSubst_bind
#check @PhraseStructure.Tree.positionedTerminals
#check @PhraseStructure.Tree.map_snd_positionedTerminals
#check @PhraseStructure.Tree.getElem?_of_mem_positionedTerminals
#check @PhraseStructure.Tree.mem_positionedTerminals_of_getElem?
#check @PhraseStructure.Tree.pairwise_precedes_positionedTerminals
#check @PhraseStructure.Tree.headIndex?
#check @PhraseStructure.Tree.headIndexAt
#check @PhraseStructure.Tree.HeadDaughterAt
#check @PhraseStructure.Tree.IsSegmentAt
#check @PhraseStructure.Tree.ProjectsAt
#check @PhraseStructure.Tree.AdjoinsAt
#check @PhraseStructure.Tree.headDaughterAt_eq_sup
#check @PhraseStructure.Tree.maximalProjectionsAt
#check @PhraseStructure.Tree.maximalProjectionsAt_eq_of_forall_not_isSegmentAt
#check @PhraseStructure.Tree.headIndex?_terminal
#check @PhraseStructure.Tree.cat_eq_of_headIndex?
#check @PhraseStructure.Tree.cat_eq_of_isProjectionOf
#check @PhraseStructure.Tree.Label.LicensesHead
#check @PhraseStructure.Tree.IsHead
#check @PhraseStructure.Tree.not_isHead_node
#check @PhraseStructure.Tree.IsHead.of_replaceAt
#check @PhraseStructure.Tree.IsHeadAt
#check @PhraseStructure.Tree.IsHeadAt.mono

open PhraseStructure
#synth DecidableEq (RoseTree Nat)
#synth Inhabited (RoseTree Nat)
#synth DecidableEq (Tree.Label Nat String)
#synth DecidableEq Tree.PhraseKind
#guard decide ((Tree.bind 7 0 (Tree.trace 7 0 : Tree Nat String)).Closed)
#guard !(decide ((Tree.trace 7 0 : Tree Nat String).Closed))
#guard decide ((Tree.terminal 0 "x" : Tree Nat String).IsWellFormed)
#guard !(decide (Tree.IsWellFormed (RoseTree.node (.terminal 0 "x") [Tree.terminal 0 "y"] : Tree Nat String)))
#guard (Tree.node 0 [Tree.terminal 0 "a", Tree.terminal 1 "b"]).positionedTerminals.map Prod.snd == [(0,"a"),(1,"b")]

#synth CancelMonoid GornAddress
#synth PartialOrder GornAddress
#synth OrderBot GornAddress
#synth DecidableEq GornAddress
#check GornAddress.toFreeMonoid
#check @GornAddress.le_iff_exists_mul
#check @RoseTree.validPaths
#check @RoseTree.getElem?_mul
#check @RoseTree.mem_positionedSubtrees
#check @RoseTree.numNodes_replaceAt
#check @RoseTree.getElem?_replaceAt_mul
#check @PhraseStructure.Tree.freeIndices
#check @PhraseStructure.Tree.positionedTerminals
example (t : RoseTree Nat) (p : GornAddress) (s : RoseTree Nat) :
    (p, s) ∈ t.positionedSubtrees ↔ t[p]? = some s := RoseTree.mem_positionedSubtrees
example (t s : RoseTree Nat) : t.replaceAt 1 s = s := RoseTree.replaceAt_one t s

example (t : RoseTree Nat) (p : GornAddress) : t[p]? = t.subtreeAt p := rfl

-- Preserve exact old mathematical theorems over the relocated runtime computations.
#check @GornAddress.take
#check @GornAddress.take_le
#check @GornAddress.take_depth_of_le
#check @GornAddress.depth_take
#check @RoseTree.height
#check @RoseTree.height_node
#check @RoseTree.height_lt_of_mem
example (n : Nat) (p : GornAddress) : p.take n ≤ p := GornAddress.take_le n p
example (p q : GornAddress) (h : q ≤ p) : p.take q.depth = q := GornAddress.take_depth_of_le h
example (t c : RoseTree Nat) (h : c ∈ t.children) : c.height < t.height := RoseTree.height_lt_of_mem h
