module

public import Linglib.Syntax.Category.Verb.Tense
public import Linglib.Semantics.Tense.Connective.Types

/-!
# Temporal connectives

This file defines the lexical entry of a temporal connective, a subordinator or preposition
that locates the time of its host clause relative to the time of its complement: *before*,
*after*, *as soon as*, *when*, *whenever*, *while*, *as long as*, *until* and *since*. An entry
records the relation the word lexicalizes, one for each connective Heinämäki gives an account of,
and the tense its complement takes where the word fixes one, as Japanese *mae* 'before' takes a
non-past complement under a past. Whether an *until* word is a punctual rather than a durative
*until*, Karttunen's two *until*s, is contested, since Iatridou and Zeijlstra derive both uses
from one *until*, so a study that draws the line classifies the words itself.

An entry carries no truth conditions. What *before* means is contested, from the quantificational
relations of Anscombe to the reference points of Heinämäki, the branching-time analysis of Beaver
and Condoravdi and the scalar one of Rett, so a study assigns denotations to the relations it
treats; a language file says only which relation a word lexicalizes.

## Main declarations

* `Tense.Connective`: the lexical entry, with its `relation` and `tense`.
* `Tense.Connective.Relation`: the nine relations a connective can lexicalize.

## References

* [heinamaki-1974]
* [karttunen-1974]
* [iatridou-zeijlstra-2021]
* [anscombe-1964]
* [beaver-condoravdi-2003]
* [rett-2020a]
-/

@[expose] public section

namespace Tense

/-- A temporal connective is a subordinator or preposition relating the time of its host clause to
that of its complement. -/
structure Connective where
  /-- The surface form. -/
  form : String
  /-- The relation the connective lexicalizes. -/
  relation : Connective.Relation
  /-- The grammatical tense of the complement, where the connective fixes one. -/
  tense : Option Tense := none

end Tense
