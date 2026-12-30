import Linglib.Syntax.Tree.Runtime
import Linglib.Syntax.Projection.Head
import Linglib.Core.Data.RoseTree.AddressRuntime

open PhraseStructure

private def actual : RoseTree Nat := .node 1 [.node 2 [], .node 3 [.node 4 []]]
private def byRecursor (t : RoseTree Nat) : Nat :=
  @RoseTree.rec Nat (fun _ => Nat) (fun _ => Nat) (fun _ _ n => n + 1) 0
    (fun _ _ n m => n + m) t
#guard byRecursor actual == 4
#eval byRecursor actual
#guard actual.fold (fun a cs => a + cs.sum) == 10
#guard actual.values == [1,2,3,4]
#guard actual.leafList == [2,4]
#guard actual.subtrees.length == 4
#guard actual == actual
#guard !(actual == .node 1 [.node 2 []])
example (t : RoseTree Nat) : t.fold RoseTree.node = t := RoseTree.fold_node_eq_self t
private def source : Tree Nat String := .node 0 [.terminal 0 "甲", .trace 7 1, .adjoin 2 [.terminal 2 "乙"]]
#guard source.yield == ["甲", "乙"]
#guard source.terminals == [(0,"甲"),(2,"乙")]
#guard source.headIndex? == some 0
#guard (Tree.node 0 [Tree.terminal 0 "甲",Tree.terminal 0 "乙"]).headIndex?.isNone
#guard (Tree.node 0 [Tree.terminal 1 "甲"]).headIndex?.isNone
#guard (Tree.adjoin 0 [Tree.terminal 0 "甲",Tree.terminal 1 "乙"]).headIndex? == some 0
example (c : Nat) (w : String) : (Tree.terminal c w).yield = [w] := Tree.yield_terminal c w
example (t : Tree Nat String) : t.map id = t := Tree.map_id t
#guard (Tree.leafSubst "甲" "丙" 0 source).yield == ["丙", "乙"]
#guard (Tree.bind 7 0 (.trace 7 0) : Tree Nat String).yield == []

#guard (actual.positionedSubtrees.map (fun pair => pair.1.toList)) == [[],[0],[1],[1,0]]
#guard (actual.subtreeAt ⟨[1,0]⟩).map RoseTree.value == some 4
#guard (actual.subtreeAt ⟨[2]⟩).isNone
#guard (actual.replaceAt ⟨[1,0]⟩ (.node 9 [])).values == [1,2,3,9]
#guard (actual.replaceAt ⟨[]⟩ (.node 8 [])).values == [8]
#guard (actual.replaceAt ⟨[2]⟩ (.node 8 [])).values == actual.values
#guard ((GornAddress.of 3 * GornAddress.of 1).depth) == 2
example (c : RoseTree Nat) (cs : List (RoseTree Nat)) :
    RoseTree.positionedSubtrees (RoseTree.node 0 (c::cs)) =
      (1, RoseTree.node 0 (c::cs)) :: RoseTree.positionedSubtreesList (c::cs) :=
  RoseTree.positionedSubtrees_node 0 (c::cs)
#check @RoseTree.mem_positionedSubtreesList

-- Actual legacy law geometry and predicate recursion fuel.
private def prefixAddress : GornAddress := ⟨[3,1,2]⟩
#guard prefixAddress.take 0 == 1
#guard (prefixAddress.take 2).toList == [3,1]
#guard prefixAddress.take 9 == prefixAddress
#guard (prefixAddress.take 2).depth == 2
#guard actual.height == 3
#guard (RoseTree.node 0 [] : RoseTree Nat).height == 1
example (n : Nat) (p : GornAddress) : (p.take n).toList = p.toList.take n := GornAddress.take_toList n p
example (n i : Nat) (p : GornAddress) : (GornAddress.of i * p).take (n + 1) = GornAddress.of i * p.take n := GornAddress.take_succ_of_mul n i p
example (n : Nat) (p : GornAddress) : (p.take n).depth = min n p.depth := GornAddress.depth_take n p
example (t : RoseTree Nat) : 0 < t.height := RoseTree.height_pos t
